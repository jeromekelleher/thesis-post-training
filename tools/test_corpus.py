"""Regression tests for the corpus validator and the derived records.

Run `python3 tools/test_corpus.py` for everything. The `Lean` class needs the built library, and
the other classes (`Structure Files Inputs Dispatch Pilot Numeric Reviews Derived`) run without Lean.
"""
import contextlib
import io
import json
import shutil
import tempfile
import unittest
import zipfile
from collections import Counter
from pathlib import Path
from unittest import mock

import corpus
import derived_library
import derived_records
import numeric_items
import review_status
import split_registry
import validate_datasets
import witness_checks
from check_counting import compositions as cut_patterns
from derived_library import header_imports, library, pin
from pilot_snapshot import sha

HEAD = derived_library.git("rev-parse", "HEAD")
PINS = dict(formal_revision=HEAD)
HELD_OUT = mock.patch.object(split_registry, "HELD_OUT", frozenset({"held-out"}))


def committed_pins(modules):
    """Pin modules as HEAD holds them, so that edits in the working tree do not affect a test."""
    sources = derived_library.project_closure(modules, lambda path: derived_library.show(HEAD, path))
    sources |= {path: derived_library.show(HEAD, path) for path in derived_library.CONFIGURATION}
    return dict(formal_revision=HEAD, inputs_revision=HEAD, modules=sorted(modules), outputs={},
                files={path: sha(text) for path, text in sources.items()})


def rows_of(path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").split("\n") if line]


def jsonl(rows):
    return "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows)


class Copy(unittest.TestCase):
    """Work on a copy of the datasets. Git history and the ledgers stay the real ones.

    Each class takes one snapshot and checks it once. Every test then damages a fresh copy."""

    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.snapshot = Path(temp.name) / "datasets"
        shutil.copytree(corpus.DATASETS, cls.snapshot)
        with cls.directory(cls.snapshot):
            cls.before = corpus.check_structure()[1]

    @staticmethod
    @contextlib.contextmanager
    def directory(data):
        with contextlib.ExitStack() as patches:
            for module in (corpus, split_registry):
                for name, value in (("ROOT", data.parent), ("DATASETS", data)):
                    patches.enter_context(mock.patch.object(module, name, value))
            yield

    def setUp(self):
        self.data = Path(self.enterContext(tempfile.TemporaryDirectory())) / "datasets"
        shutil.copytree(self.snapshot, self.data)
        self.enterContext(self.directory(self.data))

    def edit(self, name, change, line=0):
        rows = rows_of(self.data / name)
        change(rows[line])
        (self.data / name).write_text(jsonl(rows), encoding="utf-8")

    def rejects(self, message):
        """The damage must add a matching problem and may not hide any earlier one."""
        problems = corpus.check_structure()[1]
        self.assertLessEqual(set(self.before), set(problems) | {p for p in self.before if "missing dataset" in p})
        self.assertRegex("\n".join(p for p in problems if p not in self.before), message)


class Structure(Copy):
    """Each test damages one record."""

    def test_published_records_are_valid(self):
        self.assertEqual(corpus.check_structure()[0]["proof/pilot.jsonl"], 2)
        allowed = r"missing dataset file|has no published tasks\.jsonl"
        self.assertEqual([p for p in self.before if not corpus.re.search(allowed, p)], [])

    def test_family_in_two_splits(self):
        self.edit("terminal/tasks.jsonl", lambda row: row.update(split="pilot"))
        self.rejects("more than one split.*def-terminal-compositions")

    def test_unknown_split_name(self):
        self.edit("terminal/tasks.jsonl", lambda row: row.update(split="counting-developement"))
        self.rejects("unknown split 'counting-developement'")

    def test_alladi_stays_in_the_pilot(self):
        rows = rows_of(self.data / "identity-table/evaluations.jsonl")
        line, = (i for i, row in enumerate(rows) if row["family"].endswith("/alladi"))
        self.edit("identity-table/evaluations.jsonl", lambda row: row.update(split="counting-development"), line)
        self.rejects("more than one split.*alladi")

    def test_missing_field(self):
        self.edit("rulegen/tasks.jsonl", lambda row: row.pop("proof_role"))
        self.rejects("field proof_role must be str")

    def test_changed_quotation(self):
        self.edit("feasibility/tasks.jsonl", lambda row: row["source"].update(text="altered"))
        self.rejects("quoted source differs")

    def test_changed_context(self):
        self.edit("lexmin/tasks.jsonl", lambda row: row["context"].update(lines=row["context"]["lines"] - 1))
        self.rejects("context digest differs")

    def test_task_fields_follow_the_ledger(self):
        path = self.data / "lexmin/tasks.jsonl"
        published = path.read_text(encoding="utf-8")
        for field, value in (("reading", "Another reading."), ("proof_role", "guess"), ("id", "x"),
                             ("formal_revision", HEAD)):
            with self.subTest(field):
                path.write_text(published, encoding="utf-8")
                self.edit("lexmin/tasks.jsonl", lambda row: row.update({field: value}))
                self.rejects(f"{field} differs from the ledger")

    def test_source_span_follows_the_chapter_index(self):
        def narrow(row):
            row["source"]["lines"][1] -= 1
            row["source"]["text"] = row["source"]["text"].rsplit("\n", 1)[0]
        self.edit("lexmin/tasks.jsonl", narrow)
        self.rejects("source span differs from the chapter index")

    def test_truncated_statement(self):
        def truncate(row):
            cut = row["statement"].index(" :")
            row.update(completion=row["statement"][cut:] + " :=" + row["completion"], statement=row["statement"][:cut])
        self.edit("lexmin/tasks.jsonl", truncate)
        self.rejects("the statement does not end at its proof")

    def test_changed_proof(self):
        self.edit("lexmin/tasks.jsonl", lambda row: row.update(completion=row["completion"][:-1]))
        self.rejects("the proof is not the source text")

    def test_every_ledger_declaration_has_a_task(self):
        path = self.data / "lexsucc/tasks.jsonl"
        path.write_text(jsonl(rows_of(path)[1:]))
        self.rejects("no task for .'Thesis.LexSucc.singleton_last'")

    def test_every_problem_is_reported(self):
        self.edit("lexmin/tasks.jsonl", lambda row: row.update(reading="Another reading."))
        self.edit("terminal/tasks.jsonl", lambda row: row["source"].update(text="altered"))
        (self.data / "tactic/pilot.jsonl").write_text("{broken\n")
        self.rejects("(?s)lexmin/tasks.jsonl:1: reading.*tactic/pilot.jsonl:1.*terminal/tasks.jsonl:1: quoted source")

    def test_evidence_split(self):
        self.edit("terminal/evidence/reviews.jsonl", lambda row: row.update(split="pilot"))
        self.rejects("not a split of its batch")

    def test_evidence_needs_one_stated_split(self):
        self.edit("terminal/evidence/reviews.jsonl", lambda row: row.pop("split"))
        self.edit("rulegen-cost/evidence/reviews.jsonl", lambda row: row.pop("split"), 1)
        self.edit("partition-mathematics/evidence/reviews.jsonl", lambda row: row.update(split="provenance-only"))
        self.edit("accelerated/evidence/authoring.jsonl", lambda row: row.pop("split"))
        self.edit("lexmin/evidence/compiler.jsonl", lambda row: row.update(elapsed_s=0))
        self.rejects("(?s)accelerated.*no row states a split.*lexmin/evidence/compiler.jsonl: changed since"
                     ".*partition-mathematics.*rows from different splits.*rulegen-cost.*some rows have no split"
                     ".*terminal.*no row states a split")

    def test_context_exposing_a_held_out_family(self):
        row = rows_of(self.data / "lexmin/tasks.jsonl")[0]
        splits = split_registry.family_splits()
        corpus.check_context(row, splits, "row")
        with HELD_OUT, self.assertRaisesRegex(ValueError, "exposes .*the-feasible-initial-parts"):
            corpus.check_context(row, splits | {"the-feasible-initial-parts": "held-out"}, "row")

    def test_imported_target(self):
        row = rows_of(self.data / "lexmin/tasks.jsonl")[0]
        with mock.patch.object(corpus, "import_closure", return_value={row["context"]["path"]}), \
                self.assertRaisesRegex(ValueError, "an import supplies the target"):
            corpus.check_context(row, split_registry.family_splits(), "row")
        copied = "namespace Thesis.LexMin\ntheorem minimum_exists : True := trivial\n"
        real = corpus.show
        with mock.patch.object(corpus, "import_closure", return_value={"lean/Copy.lean"}), \
                mock.patch.object(corpus, "show", side_effect=lambda r, p: copied if "Copy" in p else real(r, p)), \
                self.assertRaisesRegex(ValueError, "lean/Copy.lean supplies the target"):
            corpus.check_context(row, split_registry.family_splits(), "row")

    def test_restated_target(self):
        row = rows_of(self.data / "lexmin/tasks.jsonl")[0]
        statement = row["statement"].replace(row["declaration"].rsplit(".", 1)[-1], "other_name", 1)
        real = corpus.show
        with mock.patch.object(corpus, "import_closure", return_value={"lean/Copy.lean"}), \
                mock.patch.object(corpus, "show", side_effect=lambda r, p: f"{statement} :=\n  trivial\n" if "Copy" in p
                                  else real(r, p)), \
                self.assertRaisesRegex(ValueError, "lean/Copy.lean proves the target as .'other_name'"):
            corpus.check_context(row, split_registry.family_splits(), "row")

    def test_retired_imported_restatement(self):
        name = "Thesis.Examples.partitions_five"
        path = "datasets/worked-examples/tasks.jsonl"
        old = corpus.show("6f62481bf095b84613664989ceded71e700bf4a9", path)
        row, = (r for r in map(json.loads, old.splitlines()) if r["declaration"] == name)
        with self.assertRaisesRegex(ValueError, "proves the target as .*ascending_five"):
            corpus.check_context(row, split_registry.family_splits(), "row")

    def test_pilot_evidence(self):
        capture = json.loads((self.data / "evaluation/capture.json").read_text())
        (self.data / "evaluation/capture.json").write_text(json.dumps(capture | dict(goals_after="none")))
        self.rejects("feasible.constructor: .'goals_after'. differ from capture.json")
        with zipfile.ZipFile(self.data / "evaluation/pilot-sources.zip", "a") as archive:
            archive.writestr("lean/Extra.lean", "")
        self.rejects("pilot-sources.zip differs from results.json in .'lean/Extra.lean'")

    def test_every_ledger_needs_targets(self):
        with mock.patch.object(corpus, "batch_manifests", return_value={}), \
                self.assertRaisesRegex(ValueError, "ledgers without targets.*lexmin"):
            corpus.check_ledgers()


class Files(Copy):
    """Every expected file is required, and nothing else may be in datasets/."""

    def test_each_expected_file_is_required(self):
        for name in corpus.expected_files():
            path = self.data / name
            kept = path.read_bytes() if path.is_file() else None
            path.unlink(missing_ok=True)
            with self.subTest(name):
                self.assertIn(f"missing dataset file {name}", corpus.check_structure()[1])
            if kept is not None:
                path.write_bytes(kept)

    def test_each_batch_needs_its_tasks(self):
        (self.data / "lexmin/tasks.jsonl").unlink()
        self.rejects("lexmin: the ledger has no published tasks")

    def test_replays_do_not_depend_on_files(self):
        plan = corpus.replays()
        shutil.rmtree(self.data)
        self.data.mkdir()
        self.assertEqual(corpus.replays(), plan)
        self.assertLessEqual({"pilot", "numeric", "derived", "identity-table", "partition-repairs", "audit-control",
                              "definition-baseline", "approval-pins", "partition-algorithms", "counting"}, {name for name, _, _ in plan})

    def test_unexpected_files(self):
        for name in ("proof/extra.jsonl", "proof/extra.json", "lexmin/evidence/notes.txt", "a/b/c/deep.jsonl", "top.jsonl"):
            (self.data / name).parent.mkdir(parents=True, exist_ok=True)
            (self.data / name).write_text("{}\n")
            with self.subTest(name):
                self.assertIn(f"{name} is not a known dataset file", corpus.check_structure()[1])

    def test_tasks_need_a_ledger(self):
        (self.data / "orphan").mkdir()
        (self.data / "orphan/tasks.jsonl").write_text("{}\n")
        self.rejects("orphan/tasks.jsonl has no batch ledger")


class Inputs(unittest.TestCase):
    """Headers, pins and export integrity."""

    def test_header_imports(self):
        text = ("/- import No.A /- nested -/ -/\nmodule -- import No.B\n\npublic import A.B -- note\nimport C  \n"
                "public meta import all D.E\nimport F import G\n/- x -/ import/- y -/H\n\n/-! import No.C -/\nimport No.D\n")
        self.assertEqual(header_imports(text), ["A.B", "C", "D.E", "F", "G", "H"])
        self.assertEqual(header_imports("import A\n@[expose] public section\nimport B\n"), ["A"])
        self.assertEqual(header_imports("module\nprelude\nimport A\npublic section\n"), ["A"])
        for broken in ("import", "import «A b»", "/- open", "public"):
            with self.subTest(broken), self.assertRaises(ValueError):
                header_imports(broken)

    def test_foreign_import_deep_in_the_closure(self):
        sources = {"lean/Thesis/A.lean": "import Thesis.B -- note\n", "lean/Thesis/B.lean": "import Mathlib.X\nimport Aesop \n"}
        with self.assertRaisesRegex(ValueError, "lean/Thesis/B.lean: imports outside.*Aesop"):
            derived_library.project_closure(["Thesis.A"], sources.get)
        # One locked theorem file is permitted, and nothing else of its library.
        external = derived_library.EXTERNAL_MODULE
        derived_library.project_closure(["Thesis.A"], {"lean/Thesis/A.lean": f"import {external}\n"}.get)
        with self.assertRaisesRegex(ValueError, "outside the permitted libraries"):
            derived_library.project_closure(["Thesis.A"], {"lean/Thesis/A.lean": f"import {external}.More\n"}.get)

    def test_pins(self):
        pins = committed_pins(numeric_items.MODULES)
        patch = mock.patch.object(derived_library, "GENERATORS", ("tools/pilot_snapshot.py",))
        patch.start()
        self.addCleanup(patch.stop)
        derived_library.check_pins(pins, numeric_items.MODULES)
        path = "lean/Thesis/IRC/Basic.lean"
        for change, message in ((dict(formal_revision=None), "names no commit"),
                                (dict(inputs_revision=None), "names no inputs commit"),
                                (dict(inputs_revision="0" * 40), "inputs commit 0+ lacks"),
                                (dict(files=pins["files"] | {path: "0" * 64}), "pinned digests differ"),
                                (dict(files={k: v for k, v in pins["files"].items() if k != path}), "pinned digests differ"),
                                (dict(modules=["Thesis.IRC.Basic"]), "needs other modules")):
            with self.subTest(message), self.assertRaisesRegex(ValueError, message):
                derived_library.check_pins(pins | change, numeric_items.MODULES)
        del pins["outputs"]
        with self.assertRaisesRegex(ValueError, "lacks .'outputs'"):
            derived_library.check_pins(pins)

    def test_uncommitted_inputs_stop_an_export(self):
        with mock.patch.object(derived_library, "committed_revision", return_value=None), \
                self.assertRaisesRegex(ValueError, "commit them before exporting"):
            pin(numeric_items.MODULES)
        with mock.patch.object(derived_library, "git", return_value="?? datasets/x/tasks.jsonl"), \
                self.assertRaisesRegex(ValueError, "commit these inputs"):
            derived_library.committed_inputs()
        for path in derived_library.GENERATORS:
            self.assertTrue((corpus.ROOT / path).is_file() and path in derived_library.INPUTS, path)

    def test_outputs_are_bound_to_their_manifest(self):
        with tempfile.TemporaryDirectory() as temp:
            manifest, near, far = (Path(temp) / name for name in ("a/manifest.json", "a/near.jsonl", "b/far.jsonl"))
            derived_library.publish(manifest, dict(formal_revision="x"), {near: "1\n", far: "2\n"})
            pins = json.loads(manifest.read_text())
            self.assertEqual(pins["outputs"], {"near.jsonl": sha("1\n"), "../b/far.jsonl": sha("2\n")})
            self.assertEqual(sorted(p.name for p in Path(temp).rglob("*.*")), ["far.jsonl", "manifest.json", "near.jsonl"])
            problems = derived_library.output_problems
            self.assertEqual(problems(manifest, pins, [near, far]), [])
            self.assertEqual(problems(manifest, pins, [near]), ["the manifest lists other outputs than the exporter writes"])
            near.unlink()
            far.write_text("3\n")
            self.assertEqual(problems(manifest, pins, [near, far]),
                             ["missing output a/near.jsonl", "b/far.jsonl differs from the digest in its manifest"])


class Dispatch(unittest.TestCase):
    def test_runners(self):
        self.assertEqual(corpus.runner("new", {"capture": "git-snapshot"}), ["replay_modules.py", "new"])
        self.assertEqual(corpus.runner("counting", {}), ["replay_counting.py"])
        self.assertEqual(corpus.runner("lexmin", {"fresh_attempt": None}), ["replay_algorithm.py", "lexmin"])
        with self.assertRaisesRegex(ValueError, "no replay tool"):
            corpus.runner("other", {})

    def test_every_tool_is_installed(self):
        self.assertEqual([command[0] for _, command, _ in corpus.replays() if not (corpus.TOOLS / command[0]).is_file()], [])
        self.assertIn("not installed", corpus.run("batch", ["no_such_tool.py"])[1])

    def test_timeout_ends_the_replay(self):
        with tempfile.TemporaryDirectory() as temp, mock.patch.object(corpus, "TOOLS", Path(temp)), \
                contextlib.redirect_stdout(io.StringIO()) as out:
            (Path(temp) / "slow.py").write_text(
                "import subprocess\nprint('started', flush=True)\nsubprocess.run(['sleep', '60'])\n")
            _, problem, elapsed = corpus.run("slow", ["slow.py"], timeout=2)
        self.assertEqual(problem, "stopped after 2 seconds")
        self.assertLess(elapsed, 30)
        self.assertIn("started", out.getvalue())

    PLAN = [("a", ["a.py"], False), ("b", ["b.py"], False), ("c", ["c.py"], True), ("d", ["d.py"], True)]
    OUTCOME = {"a": "exit code 1", "b": None, "c": "exit code 2", "d": None}

    def replay(self, *args, **kwargs):
        with mock.patch.object(corpus, "replays", return_value=self.PLAN), \
                mock.patch.object(corpus, "run", side_effect=lambda name, *_: (name, self.OUTCOME[name], 0)), \
                mock.patch.object(corpus, "ThreadPoolExecutor", side_effect=corpus.ThreadPoolExecutor) as pool:
            return corpus.replay_all(*args, **kwargs), pool.call_args.args

    def test_every_failure_is_reported_and_the_default_is_serial(self):
        failures = {"a": "exit code 1", "c": "exit code 2"}
        self.assertEqual(self.replay(), ((failures, ["a", "b", "c", "d"], []), (1,)))
        self.assertEqual(self.replay(jobs=3)[1], (3,))
        self.assertEqual(self.replay(["b"])[0], ({}, ["b"], ["a", "c", "d"]))

    def status(self, problems, failures, skipped, **kwargs):
        out = io.StringIO()
        with mock.patch.object(corpus, "check_structure", return_value=({"x": 1}, problems)), \
                mock.patch.object(corpus, "replay_all", return_value=(failures, ["a"], skipped)), \
                contextlib.redirect_stdout(out):
            code = corpus.validate(**kwargs)
        return code, out.getvalue().splitlines()[-1]

    def test_status_line(self):
        self.assertEqual(self.status([], {}, []), (0, "COMPLETE: every structural check and replay passed."))
        self.assertEqual(self.status(["bad"], {}, []), (1, "FAILED: the corpus is not valid."))
        self.assertEqual(self.status([], {"a": "exit code 1"}, [])[0], 1)
        for code, line in (self.status([], {}, ["b"], only=["a"]), self.status([], {}, [], structure_only=True)):
            self.assertEqual(code, 0)
            self.assertRegex(line, "^PARTIAL: .*does not validate the corpus")
        self.assertEqual(self.status(["bad"], {}, ["b"], only=["a"])[0], 1)

    def main(self, *args):
        calls = []
        with mock.patch("sys.argv", ["validate_datasets.py", *args]), \
                mock.patch.object(corpus, "validate", side_effect=lambda: calls.append("corpus") or 0), \
                mock.patch.object(validate_datasets, "historical_build", return_value=contextlib.nullcontext(("", ""))), \
                mock.patch.object(validate_datasets, "validate", side_effect=lambda _: calls.append("pilot")), \
                mock.patch.object(validate_datasets, "validate_attempts", side_effect=lambda *_: calls.append("attempts")), \
                contextlib.redirect_stdout(io.StringIO()):
            try:
                validate_datasets.main()
            except SystemExit as stop:
                self.assertFalse(stop.code)
        return calls

    def test_command_line(self):
        attempts = str(corpus.DATASETS / "evaluation/machine_attempt.jsonl")
        self.assertEqual(self.main(), ["corpus"])
        self.assertEqual(self.main("--pilot-only"), ["pilot"])
        self.assertEqual(self.main("--attempts", attempts), ["attempts"])
        self.assertEqual(self.main("--check-current"), [])


class Pilot(unittest.TestCase):
    def test_summary_counts_replayed_outcomes(self):
        ledger = json.loads(validate_datasets.INVENTORY.read_text())
        records = {r["id"]: r for p in corpus.DATASETS.glob("*/pilot.jsonl") for r in rows_of(p)}
        attempts = rows_of(corpus.DATASETS / "evaluation/fresh_attempts.jsonl")
        attempts[1] |= dict(accepted=False, diagnostic="no")
        attempts[2] |= dict(provider_error=True, accepted=False, diagnostic="provider error")
        with mock.patch.object(validate_datasets, "classify", side_effect=[(True, ""), (False, "no")]), \
                contextlib.redirect_stdout(io.StringIO()):
            outcomes = validate_datasets.validate_attempts(attempts, records, ledger, original=True)
        self.assertEqual(outcomes, {"accepted": 1, "rejected": 1, "provider error": 1})
        self.assertEqual(validate_datasets.summary(outcomes), "1 of 2 accepted with 1 provider errors")
        self.assertEqual(validate_datasets.summary(Counter(rejected=1)), "0 of 1 accepted")


class Numeric(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = numeric_items.build(PINS)

    def test_enumeration_agrees_with_cut_patterns(self):
        for spec, _, _ in numeric_items.RESTRICTIONS:
            for n in range(1, 12):
                valid = [p for p in cut_patterns(n)
                         if all(numeric_items.evaluate(spec, x) <= y for x, y in zip(p, p[1:]))]
                for m in range(1, n + 1):
                    found = numeric_items.answers(spec, n, m)
                    rows = [p for p in valid if p[0] >= m]
                    self.assertEqual((found["compositions"], found["minimum_parts"]), (len(rows), len(min(rows))))

    def test_rational_restriction_is_the_strict_quotient(self):
        for p, q in ((4, 3), (3, 2), (2, 1), (7, 3), (5, 2)):
            for x in range(1, 40):
                bound = numeric_items.evaluate(numeric_items.rational(p, q), x)
                self.assertTrue(p * x < q * bound and not p * x < q * (bound - 1))

    def test_coverage_and_splits(self):
        self.assertEqual({row["restriction"]["form"] for row in self.rows},
                         {"offset", "offset_indicator", "multiple", "rational_floor"})
        self.assertEqual({row["quantity"] for row in self.rows}, set(numeric_items.QUANTITIES))
        pilot = {row["family"] for row in self.rows if row["split"] == "pilot"}
        self.assertEqual(pilot, {"tab-enumerative-dualities/alladi"})

    def test_question_sources_count_as_exposure(self):
        for row in self.rows:
            self.assertEqual(bool(row["exposes"]), row["split"] == "pilot")
        splits = split_registry.family_splits()
        with HELD_OUT, mock.patch.object(numeric_items, "family_splits",
                                         return_value=splits | {"the-nirc": "held-out"}), \
                self.assertRaisesRegex(ValueError, "exposes .*the-nirc"):
            numeric_items.build(PINS)
        del splits["def-nirc"]
        with mock.patch.object(numeric_items, "family_splits", return_value=splits), \
                self.assertRaisesRegex(ValueError, "def-nirc has no registered split"):
            numeric_items.build(PINS)

    def test_published_counts_are_not_asked_again(self):
        row = next(row for row in self.rows if row["quantity"] == "compositions")
        table = [dict(family=row["family"], first_n=row["n"], counts=[row["answer"]])]
        with mock.patch.object(numeric_items, "records", return_value=table), \
                self.assertRaisesRegex(ValueError, "identity table publishes the count"):
            numeric_items.build(PINS)

    def test_minimum_lengths_and_scorer_exposure(self):
        answers = [r["answer"] for r in self.rows if r["quantity"] == "minimum_parts"]
        self.assertEqual((len(answers), len(set(answers))), (9, 7))
        self.assertLessEqual(max(answers.count(n) for n in answers), 2)
        shown = split_registry.library_families(PINS["formal_revision"], tuple(numeric_items.MODULES))
        splits = split_registry.family_splits()
        for row in self.rows:
            expected = split_registry.check_exposure(row["split"], shown, splits, row["id"])
            self.assertEqual(row["verifier"]["exposes"], expected)

    def test_reward(self):
        row = self.rows[0]
        self.assertEqual(numeric_items.reward(row, f" {row['answer']}\n"), 1.0)
        for response in (str(row["answer"] + 1), f"answer: {row['answer']}", "", "-1", "9" * 5000, "٣"):
            self.assertEqual(numeric_items.reward(row, response), 0.0)


class Reviews(unittest.TestCase):
    """Approvals come from pins which agree with git, and cover only the pinned text."""

    def tearDown(self):
        review_status.approvals.cache_clear()

    def test_approval_is_bound_to_names_text_and_reading(self):
        pin_ = next(p for p in review_status.approvals() if p["target"] == "the-nirc")
        names, revision = list(pin_["statements"]), pin_["lean_revision"]
        reading = json.loads(Path(corpus.ROOT / "inventory/counting.json").read_text())["targets"]["the-nirc"]["reading"]
        review = review_status.review
        self.assertEqual(review(names, revision, "counting", "the-nirc", reading)["status"], review_status.APPROVED)
        for args in ((names, revision, "counting", "the-nirc", reading + " More."),
                     (names, revision, "lexmin", "the-nirc", reading), (names, revision, "counting", "the-nirc-sum", reading)):
            self.assertEqual(review(*args)["status"], review_status.PENDING)
        partly = review([*names, "Thesis.AccelGen.total_reads"], revision)
        self.assertEqual((partly["status"], partly["pending"]), (review_status.PENDING, ["Thesis.AccelGen.total_reads"]))
        # The definition behind the statements was different, or absent, at another revision.
        changed = review_status.declarations_at(revision) | {"Thesis.IRC.C": dict(digest="0")}
        with mock.patch.object(review_status, "declarations_at", return_value=changed):
            self.assertFalse(review_status.covers(pin_, names, revision))
        self.assertEqual(review([], revision)["status"], review_status.PENDING)

    def test_invented_pins_are_rejected(self):
        real = json.loads(review_status.PINS.read_text())
        edits = (("target", "alg-rec-asc", "not in the ledger"), ("lean_revision", PINS["formal_revision"], "another Lean revision"),
                 ("reading_sha256", "0" * 64, "reading differs"), ("coverage", "everything", "coverage differs"),
                 ("statements", {next(iter(real["approvals"][0]["statements"])): "0"}, "Lean text differs"),
                 ("statements", real["approvals"][0]["statements"] | {"Thesis.IRC.Bounded": "0"}, "does not list .*Bounded"))
        for field, value, message in edits:
            with self.subTest(field), tempfile.TemporaryDirectory() as temp:
                path = Path(temp) / "approvals.json"
                path.write_text(json.dumps(dict(approvals=[real["approvals"][0] | {field: value}])))
                review_status.approvals.cache_clear()
                with mock.patch.object(review_status, "PINS", path), self.assertRaisesRegex(ValueError, message):
                    review_status.approvals()

    def test_withdrawn_approval(self):
        with tempfile.TemporaryDirectory() as temp:
            shutil.copytree(review_status.ROOT / "inventory", Path(temp) / "inventory")
            path = Path(temp) / "inventory/counting.json"
            ledger = json.loads(path.read_text())
            ledger["author_review"]["approved_targets"].remove("the-nirc")
            path.write_text(json.dumps(ledger))
            review_status.approvals.cache_clear()
            with mock.patch.object(review_status, "ROOT", Path(temp)), \
                    self.assertRaisesRegex(ValueError, "counting the-nirc was withdrawn"):
                review_status.approvals()

    def test_decisions_need_author_status_and_date(self):
        def decide(value):
            with tempfile.TemporaryDirectory() as temp, mock.patch.object(review_status, "ROOT", Path(temp)):
                (Path(temp) / "l.json").write_text(json.dumps(dict(note=value)))
                return review_status.decision(dict(id="x", decision=("l.json", ["note"])))
        explicit = dict(author="J", status="approved", date="2026-12-15")
        self.assertEqual(decide(explicit)["outcome"], "approved")
        self.assertEqual(decide("Author approved the step on 2026-12-15. More.")["date"], "2026-12-15")
        for value in (explicit | dict(status="pending"), explicit | dict(date=""), {}, "pending",
                      "The author approved the step.", "The author has not approved the step on 2026-12-15."):
            self.assertEqual(decide(value)["status"], review_status.PENDING)
        with self.assertRaisesRegex(ValueError, "empty note"):
            decide(" ")
        with self.assertRaisesRegex(ValueError, "no decision"):
            review_status.decision(dict(id="x", decision=("inventory/lexmin.json", ["author_review", "none"])))


class Derived(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pins = committed_pins(derived_records.library_modules())
        cls.data = derived_records.build(cls.pins)
        cls.sources = derived_records.Sources(cls.pins)

    def test_quote_follows_the_namespace(self):
        text = ("namespace X\n\ntheorem b : 1 = 1 := rfl\n\nend X\n\nnamespace Y\n\nsection\nvariable (n : Nat)\n"
                "include n\n\n@[simp] theorem a (k : Nat := 2) :\n    f (m := k) = n := by\n  simp\n\nend\n\n"
                "/-- For `b`. -/\ntheorem b : True :=\n  trivial\n\nend Y\n")
        found = {name: derived_library.quote(text, entry) for name, entry in split_registry.parse_module("", text, False)}
        self.assertEqual(found, {"X.b": dict(statement="theorem b : 1 = 1"), "Y.b": dict(statement="theorem b : True"),
                                 "Y.a": dict(statement="theorem a (k : Nat := 2) :\n    f (m := k) = n",
                                             variables="variable (n : Nat)\ninclude n")})
        with self.assertRaisesRegex(ValueError, "not found"):
            self.sources.quote("Thesis.IRC.total_reads")

    def test_quote_keeps_local_definitions_of_a_statement(self):
        for statement in ("theorem a : ∃ x, x = 1 ∧\n    let y := x\n    let z := y\n    z = x",
                          "theorem a (h : let x := 1; x = 1) :\n    True", "theorem a (k : Nat := 2) :\n    letter k = have_ k"):
            with self.subTest(statement):
                text = statement + " := by\n  let w := 1\n  trivial\n"
                (_, entry), = split_registry.parse_module("", text, False)
                self.assertEqual(derived_library.quote(text, entry)["statement"], statement)

    def test_repairs_must_be_theorems(self):
        with self.assertRaisesRegex(ValueError, "is a def and proves nothing"):
            self.sources.quote("Thesis.IdentityTable.lhs", theorem=True)
        for row in self.data["critic"]:
            self.assertTrue(row["repair"].get("evidence") != "proved" or row["repair"]["kind"] == "theorem")

    def test_unproved_relations_are_editorial(self):
        for row in self.data["augmentation"]:
            if row["relation"] != "subgoal":
                self.assertEqual(row["evidence"].startswith("relation proved"), row["check"] is not None)

    def test_edited_witnesses_fail(self):
        for entry in derived_records.CRITICS:
            for key, value in (entry.get("witness") or {}).items() if entry["id"] in witness_checks.CHECKS else ():
                # A small change can give another true counterexample, such as n = 2 for the read total.
                changed = value + 7 if isinstance(value, int) else [*value, 1] if isinstance(value, list) else value + "?"
                with self.subTest(entry["id"], key=key), self.assertRaises(ValueError):
                    witness_checks.recompute(entry | dict(witness=entry["witness"] | {key: changed}))

    def test_statements_point_to_published_tasks(self):
        for row in self.data["statement"]:
            tasks = corpus.DATASETS / row["batch"] / "tasks.jsonl"
            known = {t["id"] for t in rows_of(tasks)} if tasks.is_file() else set()
            self.assertEqual([part["task"] in known for part in row["formal"]], [part["task"] is not None for part in row["formal"]])
            self.assertEqual(row["proofs"]["path"] is None, row["proofs"]["status"] == "no published task")

    def test_program_approval_covers_every_cited_declaration(self):
        for row in self.data["program"]:
            cited = {part["declaration"] for role in ("implementation", "correctness", "cost") for part in row[role]}
            review = row["review"]
            self.assertEqual({a["declaration"] for a in review["approvals"]} | set(review["pending"]), cited)
            self.assertEqual(review["status"] == review_status.APPROVED, not review["pending"])

    def test_failed_evidence_keeps_its_status(self):
        rows = {row["id"]: row for row in self.data["evidence"]}
        self.assertEqual(rows["evidence/lexmin/authoring/greedy_first"]["outcome"], "rejected")
        self.assertEqual(rows["evidence/identity-table/reviews/identity-table-review-06"]["outcome"], "empty response")
        blind = [row for row in rows.values() if row["exposure"] == "blind"]
        self.assertEqual(len(blind), 7)
        self.assertTrue(all(row["mode"] == "blind attempt" for row in blind))
        self.assertTrue(all(row["author_review"] == "none" for row in rows.values()))

    def classify(self, path, rows):
        lines = [json.dumps(row) if isinstance(row, dict) else row for row in rows]
        return [fields for _, _, fields in derived_records.classify_evidence(
            corpus.DATASETS / path, lines, self.sources, derived_records.pilot_prompts(self.sources))]

    def test_only_the_pinned_row_is_the_blind_attempt(self):
        path = "lexmin/evidence/authoring.jsonl"
        line = (corpus.DATASETS / path).read_text().removesuffix("\n")
        row = json.loads(line)
        retry, tools = row | dict(utc="later"), row | dict(tools=["Bash"])
        review = row | dict(response="Looks right.")
        found = self.classify(path, [line, retry, tools, review, row | dict(provider_error=True)])
        self.assertEqual([f["mode"] for f in found], ["blind attempt", "tool-free proposal", "proposal, tools not excluded",
                                                      "adversarial model review", "tool-free proposal"])
        self.assertEqual([f.get("accepted") for f in found], [False, None, None, None, None])
        self.assertEqual(found[-1]["outcome"], "provider error")
        for other in (retry, tools, row | dict(provider_error=True)):
            with self.assertRaisesRegex(ValueError, "attempt changed"):
                self.classify(path, [other])

    def test_interrupted_streams_and_empty_reviews(self):
        path = "workflow/evidence/new.jsonl"
        stream = [dict(kind="request", split="provenance-only"), dict(kind="tool_call"), dict(kind="response", text="Limit.")]
        self.assertEqual(self.classify(path, stream)[0]["outcome"], "stream preserved")
        stream[-1]["provider_error"] = True
        self.assertEqual(self.classify(path, stream)[0]["outcome"], "stream ended by a provider error")
        found = self.classify(path, [dict(id="a", response=" "), dict(id="b", response="Fine."),
                                     dict(id="c", response="Limit.", provider_error=True)])
        self.assertEqual([row["outcome"] for row in found], ["empty response", "response recorded", "provider error"])

    def test_pilot_provider_error_is_no_rejection(self):
        path = "evaluation/machine_attempt.jsonl"
        row, = rows_of(corpus.DATASETS / path)
        self.assertEqual(self.classify(path, [row])[0]["accepted"], False)
        failed, = self.classify(path, [row | dict(provider_error=True)])
        self.assertEqual((failed["outcome"], "accepted" in failed), ("provider error", False))
        for change in (dict(tools=["Bash"]), dict(prompt_context="other")):
            with self.assertRaisesRegex(ValueError, "not a tool-free attempt"):
                self.classify(path, [row | change])

    def test_exercise_is_restored_by_its_answer(self):
        rows = [row for row in self.data["augmentation"] if row["relation"] == "subgoal"]
        self.assertTrue(rows)
        for row in rows:
            self.assertEqual(derived_records.holes_in(derived_records.prompt_with_hole(row)), 1)
        row = rows[0]
        with self.assertRaisesRegex(ValueError, "exactly one hole"):
            derived_records.prompt_with_hole(row | dict(hole=row["hole"] | dict(replacement="trivial")))


class Lean(unittest.TestCase):
    def test_wrong_answers_are_rejected(self):
        row = numeric_items.build(PINS)[0]
        wrong = row["answer"] + 1
        claim = row["verifier"]["claim"].replace(f"= {row['answer']}", f"= {wrong}")
        with library(pin(numeric_items.MODULES)):
            numeric_items.verify([row])
            with self.assertRaisesRegex(ValueError, "Lean evaluated"):
                numeric_items.verify([dict(row, answer=wrong)])
            with self.assertRaises(ValueError):
                numeric_items.verify([dict(row, answer=wrong, verifier=dict(row["verifier"], claim=claim))])


if __name__ == "__main__":
    unittest.main()
