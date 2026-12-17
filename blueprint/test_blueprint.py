"""Deterministic tests of the blueprint tools. They need no network, Lean or LaTeX.

    uv run blueprint/test_blueprint.py

    uv run blueprint/test_blueprint.py Approvals Pinning    run some of the classes

Each mutation is made in a temporary copy of the inputs. That copy holds a synthetic Lean audit which
agrees with the sources, so the tests also run while the real audit is out of date. `Committed` reads
the repository itself. The site checks run on synthetic pages.
"""
import contextlib
import io
import json
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import audit_blueprint as ab  # noqa: E402
import blueprint_lean as bl  # noqa: E402
import blueprint_site as bs  # noqa: E402
import build_blueprint as bb  # noqa: E402
import pin_approvals as pa  # noqa: E402

CONTENT, MACROS = "blueprint/src/generated/content.tex", "blueprint/src/generated/macros.tex"
COVERAGE, ERRATA, NOTES = "blueprint/COVERAGE.md", "errata/ERRATA.md", "errata/annotations.json"
PINS = "blueprint/approvals.json"
INDEX, EVALUATIONS = "inventory/chapters.json", "datasets/identity-table/evaluations.jsonl"
ACCEPTED = "the-lexmin"  # approved in inventory/lexmin.json with its Lean statements


def unquoted(content):
    """Drop copied listings, whose own \\label commands are printed verbatim."""
    return re.sub(r"\\begin\{verbatim\}.*?\\end\{verbatim\}", "", content, flags=re.S)


def block(content, key):
    """The statement of one item and any proof that follows it."""
    content = unquoted(content)
    start = content.index(rf"\label{{{bb.slug(key)}}}")
    end = content.find(r"\label{", start + 1)
    return content[start:end if end >= 0 else None]


def entry(data, identifier):
    return next(e for e in data["entries"] if e["id"] == identifier)


def meaning(name):
    return bl.sha(f"meaning of {name}")


def synthetic_audit(root):
    """An audit record that describes the sources under `root`, with made-up meanings."""
    declarations, _, _ = bl.lean_library(ab.reader(root))
    rows = [json.loads(line) for line in (root / EVALUATIONS).read_text().splitlines()]
    return dict(
        lean_version="Lean (synthetic)", library_revision="a" * 40, declarations_audited=len(declarations),
        allowed_axioms=sorted(ab.ALLOWED_AXIOMS), inputs=ab.input_digests(root),
        bounded_comparison=dict(rows=len(rows), totals=sum(r["last_n"] - r["first_n"] + 1 for r in rows), outcome="equal"),
        declarations={n: dict(kind="theorem" if d["kind"] in ("theorem", "lemma") else "definition", axioms=["propext"],
                              uses=[], line=d["line"], meaning=meaning(n)) for n, d in declarations.items()})


class Case(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if hasattr(Case, "inputs"):
            return  # every class shares one read-only copy
        cls = Case
        cls.directory = tempfile.TemporaryDirectory(prefix="blueprint-inputs-")
        unittest.addModuleCleanup(cls.directory.cleanup)
        cls.inputs = Path(cls.directory.name) / "inputs"
        patterns = ["*.md", "lean/*.lean", "lean/Thesis/**/*.lean", "lean/lake*", "lean/lean-toolchain",
                    "inventory/*.json", "datasets/*/tasks.jsonl", "datasets/*/pilot.jsonl", EVALUATIONS, "errata/*",
                    "blueprint/*.*", "blueprint/src/**/*", "tools/*.py", "tools/*.lean", *bb.SOURCE_HASHES]
        for path in {p for pattern in patterns for p in ROOT.glob(pattern)}:
            if path.is_file() and "__pycache__" not in path.parts:
                copy = cls.inputs / path.relative_to(ROOT)
                copy.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, copy)
        audit = synthetic_audit(cls.inputs)
        (cls.inputs / ab.RECORD).write_text(json.dumps(audit))
        pins = json.loads((cls.inputs / PINS).read_text())
        for pin in pins["approvals"]:
            if "statements" in pin:
                pin["compiled"] = dict(inputs={p: audit["inputs"][p] for p in (ab.DUMPER, *ab.SETTINGS)},
                                       sources_sha256="", meanings={n: meaning(n) for n in pin["statements"]})
        (cls.inputs / PINS).write_text(json.dumps(pins))
        cls.project, cls.files = bb.generate(cls.inputs)
        for path, text in cls.files.items():
            (cls.inputs / path).write_text(text)

    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="blueprint-test-")
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name) / "root"
        shutil.copytree(self.inputs, self.root)

    def edit(self, path, change):
        """Apply `change` to a JSON value or text and insist that it did something."""
        file = self.root / path
        old = file.read_text()
        if path.endswith(".json"):
            value = json.loads(old)
            change(value)
            new = json.dumps(value)
            self.assertNotEqual(json.loads(old), value)
        else:
            new = change(old)
            self.assertNotEqual(old, new)
        file.write_text(new)

    def item(self, key, **values):
        self.edit(INDEX, lambda data: next(r for r in data["items"] if r["id"] == key).update(values))

    def load(self):
        return bb.load(self.root)

    def state(self, key):
        return self.load()["items"][key]["state"]

    def generate(self):
        return bb.generate(self.root)[1]

    def fails(self, pattern):
        with self.assertRaisesRegex(bb.Problem, pattern):
            self.generate()


class Committed(unittest.TestCase):
    """The repository's own files. They can describe an outdated Lean audit, and then have to say so."""

    def test_files_are_current(self):
        project, files = bb.generate(ROOT)
        for path, text in files.items():
            self.assertEqual((ROOT / path).read_text(), text, path)
        if project["audit_problems"]:
            self.assertNotIn(r"\leanok", files[CONTENT])
            self.assertNotIn(r"\reviewstatus{accepted}", files[CONTENT])
            self.assertFalse(json.loads(files[bb.REVIEWS])["audit_is_current"])

    def test_pins_agree_with_git_history(self):
        pins = json.loads((ROOT / PINS).read_text())["approvals"]
        if pa.git("cat-file", "-e", pins[0]["recorded_in"]) is None:
            self.skipTest("this clone lacks the approval commits")
        self.assertEqual(pa.check_pins(pins), [])
        pin = next(p for p in pins if p["target"] == ACCEPTED)
        for field, name in (("statements", "Thesis.LexMin.greedy_minimum"), ("definitions", "Thesis.LexMin.greedy")):
            with self.subTest(field), self.assertRaisesRegex(bb.Problem, f"history for lexmin {ACCEPTED}"):
                pa.check_pin({**pin, field: {**pin[field], name: "0" * 64}})

    def test_nothing_recorded_has_vanished(self):
        bb.check_history(ROOT)


class Generated(Case):
    def test_output_is_reproducible(self):
        self.assertEqual(self.generate(), self.files)

    def test_integrated_inventory(self):
        items, environments = self.project["items"], self.project["environments"]
        self.assertEqual((len(items), len(environments)), (123, 98))
        self.assertEqual(sum(r["status"] == "finite check" for r in items.values()),
                         sum(r["state"] == "bounded" for r in items.values()))
        self.assertIn("All 123 source IDs", self.files[COVERAGE])

    def test_review_metadata(self):
        data = json.loads(self.files[bb.REVIEWS])
        approved = {(r["batch"], r["target"]) for r in json.loads((self.root / PINS).read_text())["approvals"]}
        listed = {(b, k): t for b, batch in data["batches"].items() for k, t in batch["targets"].items()}
        self.assertEqual({place for place, t in listed.items() if t["outcome"] != "pending"}, approved)
        self.assertEqual(listed["lexmin", ACCEPTED]["scope"], bb.ELABORATED)
        self.assertEqual(listed["results", "alg-rule-asc"]["scope"], bb.INFORMAL)
        self.assertEqual(listed["results", "alg-rule-asc"]["covers"], [])
        self.assertEqual(listed["counting", "the-rec-gen-correctness"]["outcome"], "lapsed")
        for target in listed.values():
            self.assertEqual(target["outcome"] == "approved", target["scope"] is not None)

    def test_every_source_id_appears_once_with_its_state(self):
        inventory = json.loads((ROOT / INDEX).read_text())["items"]
        content = self.files[CONTENT]
        found = re.findall(r"\\label\{([^}]*)\}", unquoted(content))
        self.assertEqual(sorted(found), sorted(bb.slug(r["id"]) for r in inventory))
        for row in inventory:
            text, state = block(content, row["id"]), self.project["items"][row["id"]]["state"]
            # What the index permits. The pins and questions can only lower the state.
            allowed = {"indexed": {"indexed"}, "finite check": {"bounded"}, "partial": {"partial"}}.get(
                row["status"], {"author approved": {"accepted", "partial", "unreviewed"}, "unreviewed": {"unreviewed"},
                                "partially approved": {"partial", "unreviewed"}}.get(row.get("statement_review")))
            self.assertIn(state, allowed, row["id"])
            self.assertEqual(re.findall(r"\\reviewstatus\{(\w+)\}", text), [state], row["id"])
            self.assertLessEqual(r"\leanok" in text, state == "accepted", row["id"])
            self.assertEqual(r"\lean{" in text, bool(row["declarations"]), row["id"])
            self.assertEqual(self.files[COVERAGE].count(f"\n| `{row['id']}` | ["), 1, row["id"])

    def test_inspected_dependencies_stay_apart_from_candidates(self):
        for key, row in self.project["items"].items():
            text = block(self.files[CONTENT], key)
            uses = [x for group in re.findall(r"\\uses\{([^}]*)\}", text) for x in group.split(", ")]
            listed = [x for group in re.findall(r"\\candidates\{([^}]*)\}", text) for x in group.split(", ")]
            self.assertEqual(uses, [bb.slug(x) for x in row["inspected_source_dependencies"]], key)
            self.assertFalse(set(uses) & set(listed), key)

    def test_numbers_cited_in_the_plan(self):
        rows = sorted(self.project["items"].values(), key=lambda r: (r["chapter"], r["lines"][0], r["id"]))
        counts, numbers = {}, {}
        for row in rows:
            place = (row["environment"], row["chapter"])
            counts[place] = counts.get(place, 0) + 1
            numbers[row["id"]] = f"{row['environment']} {row['chapter']}.{counts[place]}"
        self.assertEqual(numbers["the-nirc"], "theorem 3.4")
        self.assertEqual(numbers["def-lexicographic-order"], "definition 4.1")
        self.assertEqual(numbers["lem-a_k-1-can-be-increased"], "lemma 4.1")


class Approvals(Case):
    def lapses(self, key, reason):
        files = self.generate()
        text = block(files[CONTENT], key)
        self.assertIn(r"\reviewstatus{unreviewed}", text)
        self.assertNotIn(r"\leanok", text)
        self.assertNotIn(r"\textbf{Approved reading.}", text)
        self.assertRegex(files[ERRATA], rf"\| `{re.escape(key)}` \| .*{reason}")

    def test_accepted_item(self):
        text = block(self.files[CONTENT], ACCEPTED)
        self.assertIn(r"\reviewstatus{accepted}", text)
        self.assertEqual(text.count(r"\leanok"), 2)

    def test_edited_reading_loses_its_approval(self):
        def change(data):
            data["targets"][ACCEPTED]["reading"] += " It also holds for m = 0."
        self.edit("inventory/lexmin.json", change)
        self.lapses(ACCEPTED, "The reading has changed since the approval")

    def test_edited_statement_loses_its_approval(self):
        self.edit("lean/Thesis/Algorithms/LexMin.lean",
                  lambda t: t.replace("theorem greedy_minimum ", "theorem greedy_minimum (_extra : True) "))
        self.lapses(ACCEPTED, r"Lean text has changed since the approval: Thesis\.LexMin\.greedy_minimum")

    def test_edited_definition_loses_its_approval(self):
        self.edit("lean/Thesis/Algorithms/LexMin.lean",
                  lambda t: re.sub(r"(?m)^(def greedy [^\n]*)", r"\1 /- -/ id <|", t, count=1))
        self.lapses(ACCEPTED, r"Lean text has changed since the approval: .*Thesis\.LexMin\.greedy")

    def test_unaudited_edit_limits_the_approval_to_the_source_text(self):
        self.edit("lean/Thesis/Algorithms/LexMin.lean", lambda t: t + "\ntheorem extra : True := trivial\n")
        text = block(self.generate()[CONTENT], ACCEPTED)
        self.assertIn(r"\reviewstatus{partial}", text)
        self.assertIn("tied to the Lean source text only. The present statements need a new run", text)
        self.assertNotIn(r"\leanok", text)
        self.assertIn("audit record does not describe the present sources", text)

    def test_same_text_with_another_meaning(self):
        # For instance, an `include` that the text digest misses adds a hypothesis.
        self.edit(ab.RECORD, lambda d: d["declarations"]["Thesis.LexMin.greedy_minimum"].update(meaning="0" * 64))
        self.lapses(ACCEPTED, r"Lean elaborates it differently since the approval: Thesis\.LexMin\.greedy_minimum")

    def test_approval_without_compiled_evidence(self):
        def forget(data):
            del next(r for r in data["approvals"] if r["target"] == ACCEPTED)["compiled"]
        self.edit(PINS, forget)
        files = self.generate()
        self.assertIn(r"\reviewstatus{partial}", block(files[CONTENT], ACCEPTED))
        self.assertIn("source text only. No compiled build of revision c82f8c4", block(files[CONTENT], ACCEPTED))
        self.assertIn(f"| lexmin | `{ACCEPTED}` | {bb.SOURCE} |", files[COVERAGE])
        self.assertIn("No compiled evidence has been recorded for these pinned revisions", files[COVERAGE])

    def test_evidence_from_another_package_lock(self):
        self.edit(PINS, lambda d: next(r for r in d["approvals"] if r["target"] == ACCEPTED)["compiled"]["inputs"].update(
            {"lean/lake-manifest.json": "0" * 64}))
        self.assertIn("made with another version of lean/lake-manifest.json", block(self.generate()[CONTENT], ACCEPTED))

    def test_recorded_package_extension(self):
        from package_extension import COMPILER, FILES, TOOLCHAIN
        old, new = ({TOOLCHAIN: COMPILER, **{p: pair[i] for p, pair in FILES.items()}} for i in (0, 1))
        pin = dict(compiled=dict(inputs=old, meanings={"a": "1"}))

        def compare(inputs, value="1"):
            return bb.compare_compiled(pin, dict(inputs=inputs, declarations={"a": dict(meaning=value)}))
        self.assertEqual(compare(new), ([], None))
        self.assertEqual(compare(new, "2"), (["a"], None))
        self.assertRegex(compare({**old, "lean/lake-manifest.json": new["lean/lake-manifest.json"]})[1], "another version of lean/lake")

    def test_approval_without_a_pin(self):
        key = "def-composition"
        self.edit("inventory/feasibility.json",
                  lambda d: d.setdefault("author_review", {}).setdefault("approved_targets", []).append(key))
        self.fails("Regenerate the index")
        self.item(key, statement_review="author approved")
        self.lapses(key, "does not pin")

    def test_index_alone_cannot_claim_approval(self):
        self.item("def-composition", statement_review="author approved")
        self.fails("def-composition has statement_review 'author approved' in chapters.json and 'unreviewed'")

    def test_withdrawn_pilot_decision(self):
        key = "the-feasible-initial-parts"
        self.assertEqual(self.state(key), "partial")
        self.edit("inventory/results.json", lambda d: next(r for r in d["results"] if r["id"] == key).update(
            review="Author approved the mathematical target on 2026-12-14. Later withdrawn."))
        self.lapses(key, "The recorded decision has changed")

    def test_pilot_approval_covers_the_reading_only(self):
        for key in ("the-feasible-initial-parts", "alg-rule-asc"):
            text = block(self.files[CONTENT], key)
            self.assertIn(r"\reviewstatus{partial}", text)
            self.assertIn("limits this approval to the informal reading", text)

    def test_definition_changed_after_the_counting_review(self):
        # RecGen.visits moved to the array interpreter after revision 2f8b3b8 was reviewed.
        self.assertIn("Thesis.RecGen.visits", " ".join(
            r["approval"]["reasons"][0] for r in self.project["items"]["the-rec-gen-correctness"]["readings"]))

    def test_new_declaration_is_outside_the_approval(self):
        names = [*bb.FORMAL[ACCEPTED], "Thesis.LexMin.run"]
        with mock.patch.dict(bb.FORMAL, {ACCEPTED: names}):
            self.item(ACCEPTED, declarations=names)
            text = block(self.generate()[CONTENT], ACCEPTED)
        self.assertIn(r"\reviewstatus{partial}", text)
        self.assertIn(r"No approval covers \texttt{Thesis.LexMin.run}", text)

    def test_unused_pin_is_reported(self):
        self.edit("inventory/lexmin.json", lambda d: d["author_review"]["approved_targets"].remove(ACCEPTED))
        self.item(ACCEPTED, statement_review="unreviewed")
        files = self.generate()
        self.assertIn(r"\reviewstatus{unreviewed}", block(files[CONTENT], ACCEPTED))
        self.assertIn(f"- lexmin `{ACCEPTED}`", files[COVERAGE])


class Pinning(unittest.TestCase):
    """pin_approvals.py in a small repository with its own history."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="blueprint-pin-")
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        patch = mock.patch.object(pa, "ROOT", self.root)
        patch.start()
        self.addCleanup(patch.stop)
        self.git("init", "--quiet")

    def git(self, *args):
        result = subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid", "-c",
                                 "commit.gpgsign=false", *args], cwd=self.root, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.strip()

    def commit(self, reading, value, names=("a",), **review):
        target = dict(file="Thesis/A.lean", declarations=list(names), reading=reading)
        ledger = dict(targets={"t": target, "s": target}, author_review=review)
        for path, text in (("inventory/b.json", json.dumps(ledger)), ("lean/Thesis.lean", "import Thesis.A\n"),
                           ("lean/Thesis/A.lean", f"namespace T\ndef d := {value}\ntheorem a : d = d := rfl\n"
                            "theorem b : d = d := rfl\nend T\n"),
                           *((p, "{}\n") for p in ab.SETTINGS)):
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(text)
        self.git("add", "-A")
        self.git("commit", "--quiet", "--allow-empty", "-m", "x")
        return self.git("rev-parse", "HEAD")

    USES = {"T.a": {"uses": ["T.d"]}, "T.b": {"uses": ["T.d"]}, "T.d": {"uses": []}}

    def test_pins_follow_the_reviewed_text(self):
        uses = self.USES
        self.commit("first", 1)
        with self.assertRaisesRegex(bb.Problem, "records an approval"):
            pa.pin("b", "t")
        approved = self.commit("first", 1, approved_targets=["t"])
        pin = pa.pin("b", "t", uses=uses)
        self.assertEqual((pin["recorded_in"], pin["lean_revision"]), (approved, approved))
        self.assertEqual((list(pin["statements"]), list(pin["definitions"])), (["T.a"], ["T.d"]))
        # Later edits stay outside the pin, although the ledger still lists the approval.
        edited = self.commit("second", 2, approved_targets=["t"])
        self.assertEqual(pa.pin("b", "t", uses=uses), pin)
        # A second review names the revision that the author read.
        self.commit("second", 2, approved_targets=["t"], reviewed_revisions={"t": edited})
        self.assertEqual(pa.approvals(), [("b", "t", edited)])
        again = pa.pin("b", "t", edited, uses=uses)
        self.assertEqual((again["lean_revision"], again["reading_sha256"]), (edited, bl.sha("second")))
        self.assertNotEqual(again["definitions"], pin["definitions"])
        self.assertEqual(pa.pin("b", "t", known=pin["definitions"]), pin)
        # The old pin no longer describes the ledger, and is not replaced silently.
        with self.assertRaisesRegex(bb.Problem, "another reviewed revision than the pin of b t"):
            pa.check_pins([pin])
        self.assertEqual(pa.check_pins([again]), [])

    def test_batch_wide_revision(self):
        read = self.commit("first", 1)
        self.commit("first", 1, approved_targets=["s", "t"], reviewed_revision=read)
        self.assertEqual(pa.pin("b", "t", read)["lean_revision"], read)
        # Moving it for one target must not carry the other along.
        later = self.commit("first", 2, approved_targets=["s", "t"], reviewed_revision=read)
        self.commit("first", 2, approved_targets=["s", "t"], reviewed_revision=later)
        with self.assertRaisesRegex(bb.Problem, "changed its batch-wide reviewed revision after it approved s"):
            pa.pin("b", "s", later)
        self.commit("first", 2, approved_targets=["s", "t"], reviewed_revision=read, reviewed_revisions={"t": later})
        self.assertEqual(pa.approvals(), [("b", "s", read), ("b", "t", later)])
        self.assertEqual(pa.pin("b", "t", later)["lean_revision"], later)

    def test_statement_added_after_the_review(self):
        read = self.commit("first", 1)
        self.commit("first", 1, names=["a", "b"], approved_targets=["t"], reviewed_revision=read)
        with self.assertRaisesRegex(bb.Problem, "approves t with other statements than it listed at the reviewed revision"):
            pa.pin("b", "t", read)

    def test_dropped_definition_is_found(self):
        self.commit("first", 1, approved_targets=["t"])
        audit, pin = dict(declarations=self.USES), pa.pin("b", "t", uses=self.USES)
        pa.check_pin(pin, audit)
        with self.assertRaisesRegex(bb.Problem, "its definitions are not those behind the statements"):
            pa.check_pin({**pin, "definitions": {}}, audit)
        # A later edit lapses the approval. A pin without the definition would hide that.
        self.commit("first", 2, approved_targets=["t"])
        pa.check_pin(pin, audit)
        with self.assertRaisesRegex(bb.Problem, "its definitions are not those"):
            pa.check_pin({**pin, "definitions": {}}, audit)

    def test_compiled_evidence_belongs_to_the_pinned_sources(self):
        self.commit("first", 1, approved_targets=["t"])
        (self.root / "tools").mkdir()
        (self.root / ab.DUMPER).write_text("")
        pin = pa.pin("b", "t", uses=self.USES)
        files = pa.source_files(pin)
        evidence = dict(sources_sha256=bl.sha(json.dumps(files, sort_keys=True)), inputs=pa.compiled_inputs(files),
                        meanings={"T.a": "0"})
        pa.check_pin({**pin, "compiled": evidence})
        for change in (dict(sources_sha256="0"), dict(meanings={}), dict(inputs={**evidence["inputs"], ab.SETTINGS[0]: "0"})):
            with self.subTest(change), self.assertRaisesRegex(bb.Problem, "compiled evidence describes other sources"):
                pa.check_pin({**pin, "compiled": {**evidence, **change}})


class Inventory(Case):
    def test_ledger_and_index_disagree_on_coverage(self):
        def narrow(data):
            data["targets"][ACCEPTED]["coverage"] = "the base case only"
        self.edit("inventory/lexmin.json", narrow)
        self.fails("the-lexmin has status 'formalized' in chapters.json and 'partial'")
        self.item(ACCEPTED, status="partial")
        self.fails("the-lexmin has coverage None in chapters.json and 'the base case only'")
        self.item(ACCEPTED, coverage="the base case only")
        text = block(self.generate()[CONTENT], ACCEPTED)
        self.assertIn(r"\reviewstatus{partial}", text)
        self.assertIn("The coverage note was changed after the approval.", text)

    def test_index_has_to_follow_the_extractor(self):
        for values in (dict(declarations=["Thesis.IRC.C"]), dict(inspected_source_dependencies=["def-sirc"]),
                       dict(status="partial", coverage="")):
            with self.subTest(values):
                old = (self.root / INDEX).read_text()
                self.item("def-composition", **values)
                self.fails("def-composition has .* Regenerate the index")
                (self.root / INDEX).write_text(old)

    def test_missing_and_private_declarations(self):
        for name, message in (("Thesis.IRC.nonexistent", "no built Lean module declares"),
                              (next(n for n, d in self.project["declarations"].items() if d["private"]), "private")):
            with self.subTest(name), mock.patch.dict(bb.FORMAL, {"def-composition": [name]}):
                self.item("def-composition", declarations=[name])
                self.fails(message)

    def test_dependency_cycle(self):
        with mock.patch.dict(bb.DEPENDENCIES, {"def-sirc": ["the-nirc"]}):
            self.item("def-sirc", inspected_source_dependencies=["the-nirc"])
            self.fails("form a cycle")

    def test_changed_thesis_source(self):
        self.edit("thesis/gap/gap.tex", lambda t: t + "\n")
        self.fails("differs from the pinned thesis revision")

    def test_independent_scan(self):
        row = self.project["items"]["the-trs-alg-rule-gen"]
        self.item(row["id"], lines=[row["lines"][0], row["lines"][1] - 1])
        self.fails("the-trs-alg-rule-gen is a totalReadsTheorem ending at line")
        self.item(row["id"], lines=row["lines"], kind="totalWritesTheorem")
        self.fails("the-trs-alg-rule-gen is a totalWritesTheorem")
        items = json.loads(json.dumps({k: {f: r[f] for f in ("id", "kind", "file", "lines")}
                                       for k, r in self.project["items"].items()}))
        items["the-nirc"]["id"] = "the-other"
        with self.assertRaisesRegex(bb.Problem, "the-other has the label the-nirc"):
            bb.check_environments(ROOT, items)
        del items["alg-accel-gen"]
        with self.assertRaisesRegex(bb.Problem, "absent from the inventory"):
            bb.check_environments(ROOT, items)

    def test_unknown_dataset_family(self):
        self.edit("datasets/counting/tasks.jsonl", lambda t: t.replace('"family": "the-nirc"', '"family": "the-nrc"', 1))
        self.fails("names an unknown source ID the-nrc")

    def test_paths_stay_in_the_repository(self):
        self.edit(NOTES, lambda d: entry(d, "alladi-row")["decision"].update(file="../../etc/hostname"))
        self.fails("outside the repository")


class Bounded(Case):
    KEY = "tab-enumerative-dualities/schur-1"  # a row with no Lean proof

    def record(self, change):
        rows = [json.loads(line) for line in (self.root / EVALUATIONS).read_text().splitlines()]
        change(rows, next(r for r in rows if r["family"] == self.KEY))
        (self.root / EVALUATIONS).write_text("".join(json.dumps(r) + "\n" for r in rows))

    def test_range_must_match_its_record(self):
        row = self.project["items"][self.KEY]
        self.item(self.KEY, bounded_evaluation={**row["bounded_evaluation"], "last_n": 26})
        self.fails("evaluation range that its record does not support")

    def test_evidence_is_required(self):
        self.edit(INDEX, lambda d: next(r for r in d["items"] if r["id"] == self.KEY).pop("bounded_evaluation"))
        self.fails("finite check with no bounded evaluation")

    def test_failed_evaluation(self):
        self.record(lambda rows, r: r.update(outcome="different"))
        self.fails("does not report a successful check")

    def test_gap_in_the_range(self):
        self.record(lambda rows, r: r["counts"].pop())
        self.fails("one count for every n")
        self.record(lambda rows, r: r["counts"].append(None))
        self.fails("one count for every n")

    def test_duplicate_record(self):
        self.record(lambda rows, r: rows.append(dict(r)))
        self.fails("repeats the evaluation")

    def test_edited_counts_make_the_lean_comparison_stale(self):
        self.record(lambda rows, r: r["counts"].__setitem__(3, 99))
        text = block(self.generate()[CONTENT], self.KEY)
        self.assertIn("this comparison needs a new run", text)


class Audit(Case):
    def audit(self, change):
        self.edit(ab.RECORD, change)

    def test_stale_audit_withholds_every_mark(self):
        for path in ("lean/lake-manifest.json", "lean/lean-toolchain", "lean/CheckThesis.lean"):
            with self.subTest(path):
                self.edit(path, lambda t: t + "\n" if isinstance(t, str) else t.update(extra=1))
                files = self.generate()
                self.assertNotIn(r"\leanok", files[CONTENT])
                self.assertIn(f"{path} differs from the audited file", files[COVERAGE])

    def test_missing_audit(self):
        (self.root / ab.RECORD).unlink()
        files = self.generate()
        self.assertNotIn(r"\leanok", files[CONTENT])
        self.assertNotIn(r"\leansource", files[CONTENT])

    def test_disallowed_axiom(self):
        self.audit(lambda d: d["declarations"]["Thesis.LexMin.greedy_minimum"]["axioms"].append("sorryAx"))
        self.fails("greedy_minimum uses a disallowed axiom")

    def test_theorem_needs_a_theorem(self):
        def weaken(data):
            for name in bb.FORMAL[ACCEPTED]:
                data["declarations"][name]["kind"] = "definition"
        self.audit(weaken)
        text = block(self.generate()[CONTENT], ACCEPTED)
        self.assertIn(r"\reviewstatus{accepted}", text)
        self.assertNotIn(r"\leanok", text)
        self.assertIn("withheld because no linked declaration is a theorem", text)

    def test_every_claim_needs_a_theorem(self):
        declarations = self.project["audit"]["declarations"]
        for row in self.project["items"].values():
            proved = any(declarations[n]["kind"] == "theorem" for n in row["declarations"])
            if row["declarations"] and row["environment"] != "definition":
                self.assertEqual("no linked declaration is a theorem" in row["withheld"], not proved, row["id"])
        # This one is approved, and its two declarations are the transcribed loop.
        self.assertEqual(self.project["items"]["alg-lexmin"]["state"], "accepted")
        self.assertFalse(self.project["items"]["alg-lexmin"]["leanok"])

    def test_declaration_line_comes_from_lean(self):
        self.audit(lambda d: d["declarations"]["Thesis.LexMin.greedy_minimum"].update(line=1))
        self.fails("lean-audit.json places Thesis.LexMin.greedy_minimum at line 1, not")

    def test_uncommitted_sources_have_no_links(self):
        self.audit(lambda d: d.update(library_revision=None))
        self.assertNotIn(r"\leansource", self.generate()[CONTENT])

    def test_generated_constants_are_traced_to_the_source(self):
        rows = [dict(name="A.f", kind="definition", axioms=[], uses=["A.f.match_1", "A.T.mk"]),
                dict(name="A.f.match_1", kind="definition", axioms=[], uses=["A.S"]),
                dict(name="A.T.mk", kind="constructor", axioms=[], uses=["A.T"]),
                dict(name="A.T", kind="inductive", axioms=[], uses=["A.T.mk"]),
                dict(name="_private.A.0.A.S", kind="definition", axioms=[], uses=[])]
        found = ab.summarize({r["name"]: r for r in rows}, {"A.f": 0, "A.T": 0, "A.S": 0})
        self.assertEqual(found["A.f"]["uses"], ["A.S", "A.T"])
        with self.assertRaisesRegex(bb.Problem, "absent from the Lean environment"):
            ab.summarize({}, {"A.f": 0})


class Dump(unittest.TestCase):
    """Meanings from the output of tools/dump_declarations.lean."""

    def row(self, name, kind, type_, value="", module="Thesis.A"):
        return dict(module=module, name=name, kind=kind, levels=[], type=type_, value=value)

    def digest(self, *rows, name="Thesis.t"):
        counts = {}
        for row in rows:
            counts[row["module"]] = counts.get(row["module"], 0) + 1
        return ab.meanings(ab.read_dump([json.dumps(dict(modules=counts)), *map(json.dumps, rows)]), [name])[name]

    def library(self, **changes):
        texts = {**dict(type="c `Thesis.f []", proof="n 1", body="c `Thesis.inst [0]", instance="n 2"), **changes}
        return [self.row("Thesis.t", "theorem", texts["type"], texts["proof"]),
                self.row("Thesis.f", "def safe", "c `Nat []", texts["body"]),
                self.row("Thesis.inst", "def safe", "c `Nat []", texts["instance"]), self.row("Thesis.other", "def safe", "s 0", "n 7")]

    def test_meaning_covers_types_and_bodies_and_no_proofs(self):
        base = self.digest(*self.library())
        self.assertEqual(base, self.digest(*self.library(proof="n 9")))
        self.assertEqual(base, self.digest(*self.library()[:3], self.row("Thesis.other", "def safe", "s 0", "n 8")))
        for change in (dict(type="c `Thesis.f []\nc `Nat []\np `h 0 1 0"), dict(body="n 3\nc `Thesis.inst [0]"), dict(instance="n 4")):
            with self.subTest(change):
                self.assertNotEqual(base, self.digest(*self.library(**change)))

    def test_constructors_count(self):
        def inductive(*fields):
            return [self.row("Thesis.t", "theorem", "c `Thesis.T []"),
                    self.row("Thesis.T", "inductive 0 0 [`Thesis.T.mk] 0 false false false", "s (s 0)"),
                    self.row("Thesis.T.mk", "constructor `Thesis.T 0 0 1", "\n".join(["c `Thesis.T []", *fields]))]
        self.assertNotEqual(self.digest(*inductive("c `Nat []")), self.digest(*inductive("c `Int []")))

    def test_names_that_lean_prints_as_constructor_calls(self):
        nested = ('Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `_private.Thesis.A 0) "Thesis") "_aux 2"', "_private.Thesis.A.0.Thesis._aux 2")
        self.assertEqual(ab.plain_name(nested[0]), nested[1])
        self.assertEqual(ab.plain_name("Lean.Name.mkNum `Thesis.x 3"), "Thesis.x.3")
        self.assertEqual(ab.plain_name("`Thesis.«a b».c"), "Thesis.a b.c")

        def library(value):
            return self.row("Thesis.t", "theorem", f"c {nested[0]} [0, (s 0)]"), self.row(
                "_private.Thesis.A.0.Thesis.«_aux 2»", "def safe", "s 0", value)
        self.assertNotEqual(self.digest(*library("n 1")), self.digest(*library("n 2")))

    def test_incomplete_dump(self):
        with self.assertRaisesRegex(bb.Problem, r"does not contain 1 constants that it refers to: \['Thesis.t uses Thesis.f'\]"):
            self.digest(self.library()[0])
        with self.assertRaisesRegex(bb.Problem, "dump is incomplete"):
            ab.read_dump([json.dumps(dict(modules={"Thesis.A": 2})), json.dumps(self.library()[3])])


class LeanText(unittest.TestCase):
    def test_quick_check(self):
        for text in ("theorem a : P := by sorry", "theorem a : P := sorryAx _", "theorem a : P := by decide +native",
                     "theorem a : P := by\n  stop\n  simp", "open Foo in axiom a : False", "theorem a : P := by native_decide",
                     'def s := "/-"\ntheorem a : P := by sorry'):
            with self.subTest(text), self.assertRaises(bb.Problem):
                bl.parse_module("x.lean", text)
        for text in ("-- sorry\n/- nor /- axiom -/ sorry -/\ndef a := 1", 'def a := "sorry -- "', "theorem a : P := b.stop"):
            with self.subTest(text):
                self.assertEqual([n for n, _ in bl.parse_module("x.lean", text)], ["a"])

    def test_names(self):
        text = ("namespace A\nprivate theorem p : P := q\ntheorem foo.{u} : P := q\n"
                "def c := '\"'\nopen B in\ntheorem d : P := q\nend A\ndef e := 1")
        found = dict(bl.parse_module("x.lean", text))
        self.assertEqual(list(found), ["A.p", "A.foo", "A.c", "A.d", "e"])
        self.assertEqual([n for n, d in found.items() if d["private"]], ["A.p"])
        self.assertEqual([d["line"] for d in found.values()], [2, 3, 4, 6, 8])

    def test_digest_follows_the_statement(self):
        def digest(text):
            return dict(bl.parse_module("x.lean", text))["a"]["digest"]
        base = digest("variable (n : Nat)\ntheorem a (h : 0 < n) : P := by\n  simp")
        self.assertEqual(base, digest("variable (n : Nat)\n-- note\ntheorem a  (h : 0 < n) :\n    P := by\n  omega"))
        self.assertNotEqual(base, digest("variable (n : Int)\ntheorem a (h : 0 < n) : P := by\n  simp"))
        self.assertNotEqual(base, digest("variable (n : Nat)\ntheorem a (h : 0 ≤ n) : P := by\n  simp"))
        for before in ("include h in\n", "omit [Fact p] in\n", "open Foo in\n", "include h\n", "local notation \"P\" => Q\n",
                       "attribute [local instance] foo\n"):
            with self.subTest(before):
                self.assertNotEqual(base, digest("variable (n : Nat)\n" + before + "theorem a (h : 0 < n) : P := by\n  simp"))
        self.assertNotEqual(digest("def a := 1"), digest("def a := 2"))
        self.assertNotEqual(digest('def a := "x"'), digest('def a := "y"'))


class Errata(Case):
    def entries(self):
        return {e["id"]: e for e in self.load()["errata"]}

    def test_only_quoted_approvals_count(self):
        approved = {k for k, e in self.entries().items() if e["status"] == "approved"}
        self.assertEqual(approved, {"alladi-row", "lexicographic-order-bound", "penultimate-witness", "two-term-boundary"})

    def test_a_request_is_not_an_approval(self):
        found = self.entries()["recgen-invocation-cost"]
        self.assertEqual((found["status"], found["decision"]["outcome"]), ("proposed", "requested"))
        self.assertIn("### recgen-invocation-cost\n\n**Proposed only, requested by the author.**", self.files[ERRATA])

    def test_alladi_approval_excludes_the_gollnitz_row(self):
        section = self.files[ERRATA].split("### alladi-row")[1].split("### gollnitz-row")[0]
        candidate, rest = section.split("The same PLAN.md candidate also says")
        self.assertNotIn("Göllnitz row the candidate", section)
        self.assertNotIn("Göllnitz for", candidate)
        self.assertIn("carries no decision here", rest)
        self.assertEqual(self.entries()["gollnitz-row"]["status"], "proposed")

    def test_renumbered_candidate(self):
        def swap(text):
            return re.sub(r"(?ms)^4\. (.*?)^5\. (.*?)(?=^6\. )", r"4. \g<2>5. \g<1>", text)
        self.edit("PLAN.md", swap)
        self.fails("candidate 4 no longer contains the text annotated as lexicographic-order-bound. Candidate 5 does")

    def test_edited_candidate(self):
        self.edit("PLAN.md", lambda t: t.replace("requires equal heads.", "requires equal heads and equal length."))
        self.fails("candidate 4 no longer contains the text")

    def test_extended_candidate(self):
        self.edit("PLAN.md", lambda t: t.replace("same total.\n5. ", "same total. It also covers Definition 4.2.\n5. "))
        self.fails("candidate 4 has changed")

    def test_decision_must_still_be_in_the_ledger(self):
        def withdraw(data):
            data["author_review"]["order_convention"] += " Later withdrawn."
        self.edit("inventory/lexmin.json", withdraw)
        self.fails("no longer contains the decision quoted for lexicographic-order-bound")

    def test_the_ledger_decides_the_outcome(self):
        text = "The author declined erratum 8."
        self.edit(NOTES, lambda d: entry(d, "floor-inequality").update(decision={
            "file": "inventory/lexmin.json", "path": ["author_review", "note"], "text": text, "scope": "Test."}))
        self.fails("no longer contains the decision quoted for floor-inequality")
        self.edit("inventory/lexmin.json", lambda d: d["author_review"].update(note=text))
        self.assertEqual(self.entries()["floor-inequality"]["status"], "rejected")
        self.assertIn("1 rejected", self.generate()[ERRATA])

    def add_candidate(self, sentence):
        number = max(self.project["candidates"]) + 1
        last = self.project["candidates"][number - 1]
        section = r"(^### Candidate errata.*?" + re.escape(last.split()[-1]) + r")(\n+#{1,3} )"
        self.edit("PLAN.md", lambda t: re.sub(section, rf"\g<1>\n{number}. {sentence}\g<2>", t, count=1, flags=re.M | re.S))
        return f"plan-{number}"

    def test_new_plan_candidate_is_proposed(self):
        for sentence in ("A fresh candidate.", "The author approved this."):
            identifier = self.add_candidate(sentence)
            self.assertEqual(self.entries()[identifier]["status"], "proposed")
            self.assertIn(sentence, self.generate()[ERRATA])
            shutil.copyfile(self.inputs / "PLAN.md", self.root / "PLAN.md")

    def test_removed_plan_candidate(self):
        self.edit("PLAN.md", lambda t: re.sub(r"(^### Candidate errata.*?)^1\. .*?(?=^2\. )", r"\1", t,
                                              count=1, flags=re.M | re.S))
        self.fails("PLAN.md candidate 1, which is gone")

    def test_corrected_reading_comes_before_the_printed_error(self):
        text = block(self.files[CONTENT], "the-nirc")
        places = [text.index(x) for x in ("two-term-boundary", "Approved reading.", "Printed text (contains an error)",
                                          "For all positive integers $m")]
        self.assertEqual(places, sorted(places))
        self.assertIn("Printed text (a correction is proposed)", block(self.files[CONTENT], "lem-nonterminal-lexmin-two-parts"))
        # An error in a proof leaves the statement first.
        self.assertNotIn("Printed text (", block(self.files[CONTENT], "lem-a_k-1-can-be-increased"))

    def test_proposed_statement_erratum_withholds_the_mark(self):
        row = self.project["items"][ACCEPTED]
        place = {"file": row["file"], "lines": row["lines"], "contains": r"\begin{theorem}"}
        self.edit(NOTES, lambda d: entry(d, "floor-inequality").update(items=[ACCEPTED], locations=[place]))
        text = block(self.generate()[CONTENT], ACCEPTED)
        self.assertNotIn(r"\leanok", text)
        self.assertIn("no author decision settles a proposed correction to the printed statement", text)

    def move(self, **changes):
        """Put a candidate on the statement of the accepted theorem, without naming the theorem."""
        row = self.project["items"][ACCEPTED]
        place = {"file": row["file"], "lines": [row["lines"][0], row["lines"][0] + 1], "contains": r"\begin{theorem}"}
        self.edit(NOTES, lambda d: entry(d, "floor-inequality").update(items=[], locations=[place], **changes))

    def test_location_alone_attaches_an_erratum(self):
        self.move()
        text = block(self.generate()[CONTENT], ACCEPTED)
        self.assertIn("floor-inequality", text)
        self.assertNotIn(r"\leanok", text)

    def test_rejected_erratum_stays_on_record_and_frees_the_mark(self):
        text = "The author declined erratum 8."
        self.edit("inventory/lexmin.json", lambda d: d["author_review"].update(note=text))
        self.move(decision={"file": "inventory/lexmin.json", "path": ["author_review", "note"], "text": text, "scope": "Test."})
        files = self.generate()
        shown = block(files[CONTENT], ACCEPTED)
        self.assertEqual(shown.count(r"\leanok"), 2)
        self.assertIn("rejected by the author", shown)
        self.assertNotIn("a correction is proposed", shown)
        self.assertIn("**Rejected by the author.**", files[ERRATA])
        self.assertIn(text, files[ERRATA])

    def erase(self):
        """Drop candidate 8 from PLAN.md, and renumber the rest as an author of the plan would."""
        def change(text):
            head, body = text.split("### Candidate errata", 1)
            body = re.sub(r"(?ms)^8\. .*?(?=^9\. )", "", body)
            return head + "### Candidate errata" + re.sub(r"(?m)^(9|1[012])\. ", lambda m: f"{int(m[1]) - 1}. ", body)
        self.edit("PLAN.md", change)

        def renumber(data):
            for note in data["entries"]:
                if note.get("plan_item", 0) > 8:
                    note["plan_item"] -= 1
        self.edit(NOTES, renumber)

    def test_erased_erratum_needs_a_record(self):
        self.erase()
        self.fails("annotated as floor-inequality")
        if pa.git("cat-file", "-e", "be0fa62") is None:
            self.skipTest("this clone lacks the revision that holds the candidate")
        revision = pa.git("rev-parse", "be0fa62").strip()

        def record(data):
            note = entry(data, "floor-inequality")
            note["erased"] = dict(revision=revision, plan_item=note.pop("plan_item"))
        self.edit(NOTES, record)
        self.move()
        files = self.generate()
        self.assertIn("**Erased from PLAN.md with no author decision.**", files[ERRATA])
        self.assertIn("PLAN.md candidate 8 at commit be0fa62", files[ERRATA])
        self.assertNotIn(r"\leanok", block(files[CONTENT], ACCEPTED))
        self.edit(NOTES, lambda d: entry(d, "floor-inequality")["erased"].update(plan_item=7))
        self.fails("has no candidate 7 with the text of floor-inequality")

    def test_links_in_the_generated_markdown(self):
        check = bb.check_markdown_links
        for path in (COVERAGE, ERRATA):
            check(self.root, path, self.files[path])
        check(self.root, ERRATA, "[a](../DECISIONS.md) [b](https://example.invalid) [c](#x)\n<a id=\"x\"></a>")
        for target, problem in (("DECISIONS.md", "missing DECISIONS.md"), ("../blueprint/none.md", "missing"), ("#y", "missing anchor"),
                                ("../PLAN.md#L99999", "past the end"), ("../../x", "missing")):
            with self.subTest(target), self.assertRaisesRegex(bb.Problem, problem):
                check(self.root, ERRATA, f"[a]({target})")


class History(unittest.TestCase):
    """check_history in a small repository: what a commit recorded cannot vanish."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="blueprint-history-")
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        patch = mock.patch.object(pa, "ROOT", self.root)
        patch.start()
        self.addCleanup(patch.stop)
        (self.root / "errata").mkdir()
        self.write()
        for command in (["init", "--quiet"], ["add", "-A"], ["-c", "user.name=Test", "-c", "user.email=test@example.invalid", "-c",
                                                            "commit.gpgsign=false", "commit", "--quiet", "-m", "x"]):
            subprocess.run(["git", *command], cwd=self.root, check=True, capture_output=True)

    def write(self, entries=("e",), noted=(), rows=("Q",), candidates=(1, 2), **note):
        (self.root / NOTES).write_text(json.dumps(dict(entries=[dict(id=e, **note) for e in entries],
                                                       open_questions={q: {} for q in noted})))
        (self.root / "DECISIONS.md").write_text("| Source | Text |\n|---|---|\n" + "".join(f"| {q} | `x` |\n" for q in rows))
        (self.root / "PLAN.md").write_text("### Candidate errata\n\n" + "".join(f"{n}. Text.\n" for n in candidates) + "\n## End\n")

    def test_losses(self):
        bb.check_history(self.root)
        for change, problem in ((dict(entries=()), r"annotations.json has lost \['e'\]"), (dict(rows=()), r"lost the questions \['Q'\]"),
                                (dict(candidates=(1,)), r"lost the candidates \[2\]")):
            with self.subTest(change):
                self.write(**change)
                with self.assertRaisesRegex(bb.Problem, problem):
                    bb.check_history(self.root)
        self.write(rows=(), noted=("Q",), candidates=(1,), erased=dict(plan_item=2))
        bb.check_history(self.root)


class Questions(Case):
    SOURCE = "Chapter 4, RuleGen proof and read-count proof"

    def ask(self, row):
        self.edit("DECISIONS.md", lambda t: t.rstrip() + f"\n{row}\n")

    def test_questions_appear_on_their_items(self):
        for question in self.project["questions"]["open"]:
            for key in question["items"]:
                self.assertIn(bb.escape(question["source"]), block(self.files[CONTENT], key))
                self.assertNotEqual(self.project["items"][key]["state"], "accepted")

    def test_question_blocks_acceptance_unless_marked(self):
        key = "the-alg-rule-gen-correctness"
        self.assertEqual(self.state(key), "partial")
        self.edit(NOTES, lambda d: d["open_questions"][self.SOURCE].update(outside_approval={key: "It concerns the proof."}))
        text = block(self.generate()[CONTENT], key)
        self.assertIn(r"\reviewstatus{accepted}", text)
        self.assertIn("Marked as outside the approval: It concerns the proof.", text)
        self.edit(NOTES, lambda d: d["open_questions"][self.SOURCE].update(outside_approval={ACCEPTED: "Wrong item."}))
        self.fails("exempts the-lexmin")

    def test_row_names_its_items_by_source_id(self):
        self.ask(f"| Chapter 4, new question | A reading of `{ACCEPTED}` and `n + 1`. | An answer. |")
        self.assertEqual(self.state(ACCEPTED), "partial")
        self.assertIn("Chapter 4, new question", block(self.generate()[CONTENT], ACCEPTED))

    def test_unmapped_question_is_reported(self):
        self.ask("| Chapter 5, new question | A reading. | An answer. |")
        files = self.generate()
        self.assertIn("### Chapter 5, new question", files[ERRATA])
        self.assertIn("**No source item is attached to this question**", files[ERRATA])
        self.assertIn("These name no item: Chapter 5, new question.", files[CONTENT])

    def close(self, how, source):
        """Mark a question as resolved, or delete its row."""
        def change(text):
            lines = []
            for line in text.splitlines():
                if line.startswith(f"| {source} "):
                    if how == "resolved":
                        lines.append(line.rstrip() + " resolved |")
                elif line.startswith("|"):
                    lines.append(line.rstrip() + (" Status |" if line.startswith("| Source") else "---|" if line.startswith("|--") else "  |"))
                else:
                    lines.append(line)
            return "\n".join(lines) + "\n"
        shutil.copyfile(self.inputs / "DECISIONS.md", self.root / "DECISIONS.md")
        self.edit("DECISIONS.md", change)

    def test_closing_a_question_does_not_promote_its_items(self):
        key = "the-alg-rule-gen-correctness"  # approved, and held back by this question alone
        for how in ("resolved", "deleted"):
            with self.subTest(how):
                self.close(how, self.SOURCE)
                files = self.generate()
                text = block(files[CONTENT], key)
                self.assertIn(r"\reviewstatus{partial}", text)
                self.assertNotIn(r"\leanok", text)
                self.assertIn("no author decision is cited for it", text)
                self.assertRegex(files[ERRATA], rf"still counts against `{key}`")

    def test_a_cited_decision_settles_a_closed_question(self):
        key = "the-alg-rule-gen-correctness"

        def cite(text):
            self.edit("inventory/rulegen.json", lambda d: d["author_review"].update(proof_wording=text))
            self.edit(NOTES, lambda d: d["open_questions"][self.SOURCE].update(decision={
                "file": "inventory/rulegen.json", "path": ["author_review", "proof_wording"], "text": text}))
        cite("The author approved both notation corrections.")
        self.assertEqual(self.state(key), "partial")  # the row is still open
        self.close("resolved", self.SOURCE)
        self.assertEqual(self.state(key), "accepted")
        cite("The author rejected both notation corrections.")
        self.assertEqual(self.state(key), "partial")
        self.edit("inventory/rulegen.json", lambda d: d["author_review"].update(proof_wording="Edited."))
        self.fails("no longer contains the decision quoted for " + re.escape(self.SOURCE))

    def test_closing_a_question_does_not_approve_it(self):
        before = len(self.project["questions"]["open"])
        self.edit("DECISIONS.md", lambda t: re.sub(r"^\| Chapter 3 identity table .*\n", "", t, flags=re.M))
        text = self.generate()[ERRATA]
        self.assertIn(f"{before - 1} questions are open", text)
        self.assertIn("“Chapter 3 identity table” is no longer open there", text)
        self.assertIn("“Chapter 3 identity table” is annotated and has no row", text)

    def test_status_column(self):
        def add_status(value):
            shutil.copyfile(self.inputs / "DECISIONS.md", self.root / "DECISIONS.md")

            def change(text):
                lines = [line + " " if line.startswith("|") else line for line in text.splitlines()]
                extra = iter([" Status |", "---|", f" {value} |"])
                return "\n".join(line.rstrip() + next(extra, " |") if line.startswith("|") else line for line in lines) + "\n"
            self.edit("DECISIONS.md", change)
        before = len(self.project["questions"]["open"])
        add_status("resolved")
        questions = self.load()["questions"]
        self.assertEqual((len(questions["open"]), [q["status"] for q in questions["closed"]]), (before - 1, ["resolved"]))
        add_status("maybe")
        self.fails("unknown status maybe")


class Site(Case):
    """verify_site on pages that have the structure of the plasTeX output."""

    def setUp(self):
        super().setUp()
        self.web = self.root / "blueprint/web"
        shutil.rmtree(self.web, ignore_errors=True)
        self.web.mkdir(parents=True)
        items = self.project["items"]
        panels, chapters = {}, {}
        for key, row in items.items():
            lean = [(n, bb.lean_url(self.project, n)) for n in row["declarations"]]
            links = [self.source(row, *row["lines"]), *lean]
            body = "".join(f'<a href="{u}"><code>{n}</code></a><br>' for n, u in links)
            body = f'<p><span class="review-status status-{row["state"]}"><b>s</b></span>{body}'
            short = f'<a class="lean_link" href="{lean[0][1]}">Lean</a>' if len(lean) == 1 else ""
            panels[key] = f'<div class="thm" id="{row["slug"]}">{body}{short}</div>\n'
            badge = f'<span class="status-badge status-{row["state"]}">s</span>'
            proof, marks = "", ["statement"] if row["leanok"] else []
            if row["environment"] in bb.PROVED:
                marks += ["proof"] if row["leanok"] else []
                name, url = self.source(row, row["lines"][1] + 1, row["through_proof"]) if row.get("through_proof") else ("", "#")
                proof = f'<div class="proof_wrapper" id="p-{row["slug"]}"><a href="{url}">{name}</a></div>\n'
            badge += "".join(f'<span class="formalized formalized-{m}">m</span>' for m in marks)
            page = f"sect{row['chapter']}.html"
            chapters[page] = chapters.get(page, "") + (f'<div id="{row["slug"]}">{badge}<a href="#{row["slug"]}">#</a>'
                                                       f"{body}</div>\n{proof}")
        chapters["index.html"] = '<h1 id="top">x</h1><a href="sect3.html#the-nirc">x</a><a href="#top">x</a>'
        colours = bs.fill_colours(ROOT)
        for name, targets in (("document", lambda r: r["inspected_source_dependencies"]),
                              ("candidates", lambda r: bb.split_candidates(self.project, r)[0])):
            edges = [(d, k) for k, r in items.items() for d in targets(r)]
            nodes = sorted({k for e in edges for k in e})
            dot = "".join(f'"{items[k]["slug"]}" [color="#000000",\nfillcolor="{colours[items[k]["state"]]}",\nstyle=filled];\n'
                          for k in nodes)
            dot += "".join(f'"{items[a]["slug"]}" -> "{items[b]["slug"]}" [style=solid];\n' for a, b in edges)
            chapters[f"dep_graph_{name}.html"] = "".join(panels[k] for k in nodes) + f"<script>renderDot(`digraph {{{dot}}}`)</script>"
        for name, text in chapters.items():
            (self.web / name).write_text(text)
        self.declarations = self.root / "lean_decls"
        self.declarations.write_text("\n".join(n for r in items.values() for n in r["declarations"]))

    @staticmethod
    def source(row, first, last):
        address = f"{bb.REPOSITORY}/{bb.SOURCE_REVISION}/{row['file']}#L{first}" + (f"-L{last}" if last != first else "")
        return f"{row['file']}:{first}-{last}", address

    def change(self, page, change):
        self.edit(f"blueprint/web/{page}", change)

    def rejects(self, pattern):
        with self.assertRaisesRegex(bb.Problem, pattern):
            bs.verify_site(self.project, self.web, self.declarations)

    def test_valid_site(self):
        self.assertIn(f"each of {len(self.project['items'])} source items",
                      bs.verify_site(self.project, self.web, self.declarations)[0])

    def swap(self, text, first, second, kind):
        """Exchange the states that two items show, which leaves the site-wide totals alone."""
        patterns = [re.compile(rf'(<div [^>]*id="{k}">.*?class="{kind} status-)(\w+)', re.S) for k in (first, second)]
        states = [p.search(text)[2] for p in patterns]
        self.assertNotEqual(*states)
        for pattern, state in zip(patterns, reversed(states)):
            text = pattern.sub(rf"\g<1>{state}", text, count=1)
        return text

    def test_swapped_states(self):
        self.change("sect4.html", lambda t: self.swap(t, "the-lexmin", "def-lexsucc", "review-status"))
        self.rejects("shows the states")

    def test_swapped_badges(self):
        self.change("sect4.html", lambda t: self.swap(t, "the-lexmin", "def-lexsucc", "status-badge"))
        self.rejects("has the heading badges")

    def test_broken_same_page_anchor(self):
        self.change("index.html", lambda t: t.replace('"#top"', '"#nowhere"'))
        self.rejects("index.html links to missing anchor #nowhere")

    def test_broken_links_to_other_pages(self):
        self.change("index.html", lambda t: t.replace("#the-nirc", "#the-nrc"))
        self.rejects("missing anchor sect3.html#the-nrc")
        self.change("index.html", lambda t: t.replace("sect3.html", "sect9.html"))
        self.rejects("missing page sect9.html")

    def test_broken_link_in_a_graph_page(self):
        self.change("dep_graph_document.html", lambda t: t + '<a href="sect3.html#gone">x</a>')
        self.rejects("dep_graph_document.html links to missing anchor")

    def test_lean_link_under_another_item(self):
        name = "Thesis.LexMin.greedy_unique"
        link = f'<a href="{bb.lean_url(self.project, name)}"><code>{name}</code></a><br>'
        self.change("sect4.html", lambda t: t.replace(link, "", 1).replace('<div id="def-lexsucc">', f'<div id="def-lexsucc">{link}'))
        self.rejects("has links that differ from the inventory")

    def test_swapped_destinations(self):
        first, second = (f'"{bb.lean_url(self.project, f"Thesis.LexMin.{n}")}"' for n in ("greedy_minimum", "greedy_unique"))
        self.change("sect4.html", lambda t: t.replace(first, "@").replace(second, first).replace("@", second))
        self.rejects("the-lexmin in sect4.html has links that differ")

    def test_foreign_and_extra_links(self):
        wrong = self.source(self.project["items"]["def-lexsucc"], 1, 2)
        for name, url in (("Thesis.LexMin.greedy", "https://example.invalid/lean/Thesis.lean#L1"), wrong):
            with self.subTest(url):
                old = (self.web / "sect4.html").read_text()
                self.change("sect4.html", lambda t: t.replace('<div id="the-lexmin">', f'<div id="the-lexmin"><a href="{url}">{name}</a>'))
                self.rejects("the-lexmin in sect4.html has links that differ")
                (self.web / "sect4.html").write_text(old)

    def test_proof_span(self):
        row = self.project["items"]["the-lexmin"]
        _, url = self.source(row, row["lines"][1] + 1, row["through_proof"])
        self.change("sect4.html", lambda t: t.replace(url, url + "0"))
        self.rejects("the proof of the-lexmin in sect4.html has links that differ")

    def test_formalized_marks(self):
        mark = '<span class="formalized formalized-{}">m</span>'
        for old, new in ((mark.format("statement"), ""), (mark.format("proof"), ""),
                         ('<div id="def-lexsucc">', '<div id="def-lexsucc">' + mark.format("statement"))):
            with self.subTest(old=old, new=new):
                text = (self.web / "sect4.html").read_text()
                start = text.index('<div id="the-lexmin">') if new == "" else 0
                (self.web / "sect4.html").write_text(text[:start] + text[start:].replace(old, new, 1))
                self.rejects("has the formalized marks")
                (self.web / "sect4.html").write_text(text)

    def test_every_accepted_item_with_a_theorem_is_marked(self):
        marked = {k for k, r in self.project["items"].items() if r["leanok"]}
        self.assertIn(ACCEPTED, marked)
        self.assertEqual(marked, {k for k, r in self.project["items"].items() if r["state"] == "accepted" and not r["withheld"]})

    def test_graph_colour(self):
        colours = bs.fill_colours(ROOT)
        self.change("dep_graph_document.html", lambda t: re.sub(
            r'("the-lexmin" \[[^\]]*?fillcolor=")[^"]*', rf"\g<1>{colours['unreviewed']}", t, count=1))
        self.rejects("colours the-lexmin as another state than accepted")

    def test_graph_edges(self):
        self.change("dep_graph_candidates.html", lambda t: re.sub(r'"[\w-]+" -> "[\w-]+" \[style=solid\];\n', "", t, count=1))
        self.rejects("dep_graph_candidates.html does not match the inventory")


class Destinations(Case):
    """The linked commits, read from the repository's own history."""

    def test_linked_commits_hold_the_audited_declarations(self):
        audit = self.project["audit"]
        revision = ab.source_revision(ROOT, audit["inputs"])
        if revision is None:
            self.skipTest("the Lean sources are not committed")
        project = {**self.project, "audit": {**audit, "library_revision": revision}}
        self.assertRegex(bs.check_destinations(ROOT, project)[-1], r"ok: \d+ declaration links use the line numbers")
        name = "Thesis.LexMin.greedy_minimum"
        moved = {**audit["declarations"], name: {**audit["declarations"][name], "line": 1}}
        for change, problem in ((dict(declarations=moved), f"{name} links to .*, not line 1"),
                                (dict(library_revision=bb.SOURCE_REVISION), "lacks a reviewed file")):
            with self.subTest(problem), self.assertRaisesRegex(bb.Problem, problem):
                bs.check_destinations(ROOT, {**project, "audit": {**project["audit"], **change}})


class RealSite(unittest.TestCase):
    def test_real_site_if_built(self):
        manifest = json.loads((ROOT / bs.MANIFEST).read_text())
        if not (ROOT / "blueprint/web/index.html").is_file() or manifest["inputs"] != bs.inputs(ROOT):
            self.skipTest("no local build of the present sources")
        project, _ = bb.generate(ROOT)
        with tempfile.TemporaryDirectory() as directory:
            names = Path(directory) / "lean_decls"
            names.write_text("\n".join(n for r in project["items"].values() for n in r["declarations"]))
            bs.verify_site(project, ROOT / "blueprint/web", names)


class Record(Case):
    """build_blueprint.py --check, with a build record for the copied inputs. Checks of git history run elsewhere."""

    def setUp(self):
        super().setUp()
        manifest = json.loads((self.root / bs.MANIFEST).read_text())
        manifest.update(inputs=bs.inputs(self.root), outputs=dict(web=dict(files=1, sha256="0"), pdf=None))
        (self.root / bs.MANIFEST).write_text(json.dumps(manifest))
        (self.root / bs.VERIFICATION).write_text(bs.verification_markdown(manifest))

    def check(self):
        with mock.patch.object(bb, "ROOT", self.root), mock.patch.object(sys, "argv", ["build", "--check"]), \
                mock.patch.object(bb, "check_history"), mock.patch.object(bs, "check_destinations", return_value=[]), \
                mock.patch.object(bb, "check_pins", side_effect=self.pins), contextlib.redirect_stdout(io.StringIO()) as out:
            bb.main()
        return out.getvalue()

    @staticmethod
    def pins(pins, audit):
        return []

    def test_pins_are_checked(self):
        def refuse(pins, audit):
            self.assertEqual((len(pins), audit["library_revision"]), (18, "a" * 40))
            raise bb.Problem("a pin differs from git history")
        self.pins = refuse
        with self.assertRaisesRegex(SystemExit, "a pin differs from git history"):
            self.check()

    def test_unpinned_approval_fails(self):
        self.pins = lambda pins, audit: [("lexmin", ACCEPTED, None)]
        with self.assertRaisesRegex(SystemExit, f"--add: no pin for lexmin {ACCEPTED}"):
            self.check()

    def test_stale_outputs_fail(self):
        self.assertIn(f"match {len(self.project['items'])} source items", self.check())
        for path in self.files:
            with self.subTest(path):
                old = (self.root / path).read_text()
                (self.root / path).write_text(old + "edited\n")
                with self.assertRaisesRegex(SystemExit, "stale files.*" + re.escape(path)):
                    self.check()
                (self.root / path).write_text(old)

    def test_build_record_covers_sources_and_tools(self):
        for path in ("blueprint/src/extra_styles.css", "blueprint/requirements.txt", "tools/blueprint_site.py"):
            with self.subTest(path):
                old = (self.root / path).read_text()
                self.edit(path, lambda t: t + "\n# edited\n")
                with self.assertRaisesRegex(SystemExit, "other versions of " + re.escape(path)):
                    self.check()
                (self.root / path).write_text(old)

    def test_verification_page_follows_the_manifest(self):
        self.edit(bs.VERIFICATION, lambda t: t.replace("no undefined references", "no problems of any kind")
                  if "no undefined references" in t else t + "\nAll proofs verified.\n")
        with self.assertRaisesRegex(SystemExit, "VERIFICATION.md differs"):
            self.check()

    def test_altered_local_site(self):
        (self.root / "blueprint/web").mkdir()
        (self.root / "blueprint/web/index.html").write_text("other")
        with self.assertRaisesRegex(SystemExit, "local web output differs"):
            self.check()

    def test_stale_lean_audit_fails(self):
        self.edit("lean/lean-toolchain", lambda t: t + "\n")
        for path, text in self.generate().items():
            (self.root / path).write_text(text)
        with self.assertRaisesRegex(SystemExit, "audit_blueprint.py: lean/lean-toolchain differs"):
            self.check()

    def test_failed_copy_keeps_the_old_site(self):
        target, source = self.root / "site", self.root / "source"
        target.mkdir()
        (target / "old").touch()
        with self.assertRaises(FileNotFoundError):
            bs.install(source, target)
        self.assertTrue((target / "old").is_file())
        source.mkdir()
        (source / "new").touch()
        bs.install(source, target)
        self.assertEqual([p.name for p in target.iterdir()], ["new"])
        self.assertEqual(list(self.root.glob("site.*")), [])


if __name__ == "__main__":
    unittest.main()
