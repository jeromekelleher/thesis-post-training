"""Check that the recorded migration admits nothing beyond its exact digests and listed proofs.

These tests need git but no compiler. `source_migration.py` compares the real declarations.
"""
import contextlib
import copy
import io
import json
import subprocess
import unittest
from pathlib import Path
from unittest import mock

import replay_algorithm
import source_migration as sm
from pilot_snapshot import sha


def row(module, name, kind="theorem", type="T", value="proof", **extra):
    return dict(module=module, name=name, kind=kind, levels=[], type=type, value=value, **extra)


def table(*rows):
    return {r["name"]: r for r in rows}


def reader(files):
    def read(path):
        if path not in files:
            raise FileNotFoundError(path)
        return files[path]
    return read


class Digests(unittest.TestCase):
    def matches(self, text, digest, path="lean/A.lean"):
        migration = {"files": {"lean/A.lean": {"before": sha("old"), "after": sha("new")},
                               "lean/New.lean": {"before": None, "after": sha("new")}}}
        with mock.patch.object(sm, "current", lambda _: text):
            return sm.current_matches(path, digest, migration)

    def test_exact_pair(self):
        self.assertEqual(self.matches("old", sha("old")), "same")
        self.assertEqual(self.matches("new", sha("old")), "migrated")

    def test_other_pairs(self):
        self.assertIsNone(self.matches("edited", sha("old")))
        self.assertIsNone(self.matches("new", sha("older")))
        self.assertIsNone(self.matches("new", sha("old"), "lean/B.lean"))
        self.assertIsNone(self.matches("new", sha("old"), "lean/New.lean"))


class History(unittest.TestCase):
    """Compare the repository with its own history. New batches and approvals stay possible."""

    def test_manifests_keep_their_digests(self):
        revision = sm.load()["before_revision"]
        paths = subprocess.check_output(
            ["git", "ls-tree", "--name-only", revision, "inventory/"], cwd=sm.ROOT, text=True).split()
        historical, compared = sm.at_revision(revision), 0
        for path in (p for p in paths if p.endswith(".json")):
            before, now = json.loads(historical(path)), json.loads(sm.current(path))
            for key in ("files", "historical_files"):
                with self.subTest(path=path, key=key):
                    self.assertEqual(now.get(key), before.get(key))
                compared += key in before
        self.assertGreater(compared, 0)

    def test_ledger_names_the_historical_sources(self):
        migration = sm.load()
        historical = sm.at_revision(migration["before_revision"])
        for path, pair in migration["files"].items():
            with self.subTest(path=path):
                self.assertEqual(sm.digest_of(historical, path), pair["before"])


class Tree(unittest.TestCase):
    """Run the source checks on a small library: Thesis imports R and D, and R moves a lemma to New."""

    def setUp(self):
        self.old = {path: "pinned\n" for path in sm.CONFIGURATION} | {
            "lean/Thesis.lean": "import Thesis.R\nimport Thesis.D\n",
            "lean/Thesis/R.lean": "public import Thesis.Base\nold\n",
            "lean/Thesis/D.lean": "public import Thesis.Base\n",
            "lean/Thesis/Base.lean": "base\n"}
        self.now = self.old | {"lean/Thesis/R.lean": "public import Thesis.New\nnew\n",
                               "lean/Thesis/New.lean": "public import Thesis.Base\nlemma\n"}
        self.migration = {
            "before_revision": "0123456789", "renamed": {}, "reproved": {"Thesis.R.old": "Thesis.R"},
            "files": {"lean/Thesis/R.lean": {"before": sha(self.old["lean/Thesis/R.lean"]),
                                             "after": sha(self.now["lean/Thesis/R.lean"])},
                      "lean/Thesis/New.lean": {"before": None, "after": sha(self.now["lean/Thesis/New.lean"])}}}
        self.builds = []

        @contextlib.contextmanager
        def build(sources, targets, seed=None):
            self.builds.append((sources, list(targets), seed))
            yield Path(f"/build{len(self.builds)}"), "path"

        # `sm.current` reads `self.now` when it is called, so a test can edit the tree first.
        for name, value in dict(current=lambda path: reader(self.now)(path), load=lambda: self.migration,
                                at_revision=lambda _: reader(self.old), build_package=build,
                                dump=lambda *_: {}, compare=lambda *_: set()).items():
            patch = mock.patch.object(sm, name, value)
            patch.start()
            self.addCleanup(patch.stop)

    def batch(self, *names, files=None):
        files = files or self.old
        return {path: sha(files[path]) for path in (*names, *sm.CONFIGURATION)}

    def verify(self, *args):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            sm.verify(*args)
        return out.getvalue()

    def rejects(self, message, *args):
        with self.assertRaisesRegex(ValueError, message):
            self.verify(*args)
        self.assertEqual(self.builds, [])

    def test_full_run_starts_from_source(self):
        self.assertNotIn("Not covered", self.verify())
        (_, before, seed), (_, after, reused) = self.builds
        self.assertIsNone(seed)
        self.assertEqual(reused, Path("/build1/.lake/build"))
        self.assertEqual(before, ["Thesis", "Thesis.Base", "Thesis.D", "Thesis.R"])
        self.assertEqual(set(after) - set(before), {"Thesis.New"})

    def test_full_run_reports_other_changes(self):
        self.now["lean/Thesis/Base.lean"] = "edited\n"
        self.now["lean/lakefile.toml"] = "edited\n"
        self.now["lean/Thesis.lean"] += "import Thesis.Later\n"
        self.now["lean/Thesis/Later.lean"] = "later\n"
        output = self.verify()
        self.assertIn("Tree 0123456 with and without the migration", output)
        self.assertIn("outside the migration: lean/Thesis.lean, lean/Thesis/Base.lean, "
                      "lean/Thesis/Later.lean, lean/lakefile.toml", output)

    def test_batch_rejects_other_changes(self):
        batch = self.batch("lean/Thesis/R.lean")
        self.verify(batch, Path("/seed"))
        self.assertEqual(self.builds[0][2], Path("/seed"))
        self.builds.clear()
        # The batch does not record Base, so only the comparison can notice this edit.
        self.now["lean/Thesis/Base.lean"] = "edited\n"
        self.rejects(r"unrecorded source changes: \['lean/Thesis/Base.lean'\]", batch)
        self.now["lean/Thesis/Base.lean"] = self.old["lean/Thesis/Base.lean"]
        self.now["lean/lakefile.toml"] = "edited\n"
        self.rejects("unrecorded source changes", batch)

    def test_batch_starts_from_the_migration_baseline(self):
        self.verify(self.batch("lean/Thesis/D.lean", "lean/Thesis/New.lean", "lean/Thesis/R.lean", files=self.now))
        self.builds.clear()
        batch = self.batch("lean/Thesis/R.lean") | {"lean/Thesis/Base.lean": sha("another baseline")}
        self.rejects("batch digest is not from the migration baseline: lean/Thesis/Base.lean", batch)

    def test_wrong_historical_digest(self):
        self.migration["files"]["lean/Thesis/R.lean"]["before"] = sha("wrong")
        self.rejects("historical source mismatch: lean/Thesis/R.lean")

    def test_wrong_current_digest(self):
        self.now["lean/Thesis/New.lean"] += "edited\n"
        self.rejects("migrated source changed: lean/Thesis/New.lean")

    def test_added_file_already_existed(self):
        self.old["lean/Thesis/New.lean"] = "earlier\n"
        self.rejects("historical source mismatch: lean/Thesis/New.lean")

    def test_recorded_module_outside_the_library(self):
        self.migration["reproved"]["Thesis.X.lemma"] = "Thesis.X"
        self.rejects("the library omits a recorded module")

    def test_audited_imports(self):
        recorded = self.batch("lean/Thesis/R.lean", "lean/Thesis/Base.lean")
        self.now["lean/Thesis/Client.lean"] = "public import Thesis.R\n"
        sources, targets = sm.audited_imports("lean/Thesis/Client.lean", recorded)
        self.assertEqual(targets, ["Thesis.R"])
        self.assertEqual(sources[Path("Thesis/R.lean")], self.now["lean/Thesis/R.lean"])
        self.assertIn(Path("Thesis/New.lean"), sources)

    def test_unrecorded_import(self):
        self.now["lean/Thesis/Client.lean"] = "public import Thesis.R\npublic import Thesis.D\n"
        recorded = self.batch("lean/Thesis/R.lean", "lean/Thesis/Base.lean")
        with self.assertRaisesRegex(ValueError, "unrecorded import: lean/Thesis/D.lean"):
            sm.audited_imports("lean/Thesis/Client.lean", recorded)
        del recorded["lean/lakefile.toml"]
        self.now["lean/Thesis/Client.lean"] = "public import Thesis.R\n"
        with self.assertRaisesRegex(ValueError, "unrecorded import: lean/lakefile.toml"):
            sm.audited_imports("lean/Thesis/Client.lean", recorded)

    def test_edited_import(self):
        self.now["lean/Thesis/Client.lean"] = "public import Thesis.R\n"
        self.now["lean/Thesis/Base.lean"] = "edited\n"
        with self.assertRaisesRegex(ValueError, "current source mismatch: lean/Thesis/Base.lean"):
            sm.audited_imports("lean/Thesis/Client.lean", self.batch("lean/Thesis/R.lean", "lean/Thesis/Base.lean"))

    def test_newly_approved_module_uses_its_current_imports(self):
        # Once the migrated R is approved, every digest of this batch matches and nothing is "migrated".
        file = "lean/Thesis/R.lean"
        recorded = self.batch(file, files=self.now) | {"lean/Thesis/Base.lean": sha(self.old["lean/Thesis/Base.lean"])}
        self.assertEqual({sm.current_matches(path, digest) for path, digest in recorded.items()}, {"same"})
        active, audited = [], []

        @contextlib.contextmanager
        def environment(package):
            with package as (work, _):
                active.append(self.builds[-1][0])
                yield work
                active.pop()

        inv = {"targets": {"t": {"current_evidence": ["Thesis.R.old"]}}}
        with mock.patch.multiple(replay_algorithm, ROOT=mock.MagicMock(), pinned_environment=environment,
                                 build_package=sm.build_package, verify=mock.DEFAULT,
                                 check_proof=lambda *_: audited.append(active[-1])) as patched, \
                contextlib.redirect_stdout(io.StringIO()):
            replay_algorithm.check_current("r", inv, file, [], recorded, False, Path("/frozen"))
            patched["verify"].assert_not_called()
            self.assertIn(Path("Thesis/New.lean"), audited[0])
            self.assertEqual(self.builds[0][2], Path("/frozen"))
            replay_algorithm.check_current("r", inv, file, [], recorded, True, Path("/frozen"))
            patched["verify"].assert_called_once_with(recorded, Path("/frozen"))


class Dump(unittest.TestCase):
    def setUp(self):
        self.modules = {"Thesis": 0, "Thesis.R": 2}
        self.rows = [row("Thesis.R", "Thesis.R.a"), row("Thesis.R", "Thesis.R.b")]

    def parse(self, requested=("Thesis", "Thesis.R")):
        return sm.parse("".join(json.dumps(line) + "\n" for line in [{"modules": self.modules}, *self.rows]),
                        requested)

    def rejects(self, message, **kwargs):
        with self.assertRaisesRegex(ValueError, message):
            self.parse(**kwargs)

    def test_complete(self):
        self.assertEqual(self.parse().keys(), {"Thesis.R.a", "Thesis.R.b"})

    def test_modules(self):
        self.rejects(r"loaded modules differ: \['Thesis.S'\]", requested=("Thesis", "Thesis.R", "Thesis.S"))
        self.rejects(r"loaded modules differ: \['Thesis'\]", requested=("Thesis.R",))

    def test_missing_rows(self):
        del self.rows[1]
        self.rejects("the dump is incomplete")
        self.rows.clear()
        self.rejects("the dump is incomplete")

    def test_generated_equations_belong_to_each_emitting_module(self):
        self.modules["Thesis"] = 1
        self.rows.append(row("Thesis", "Thesis.R.a", value="another proof"))
        rows = self.parse()
        self.assertEqual([rows[f"[{m}]:Thesis.R.a"]["value"] for m in ("Thesis.R", "Thesis")],
                         ["proof", "another proof"])

    def test_repeated_declaration(self):
        self.rows[1] = self.rows[0]
        self.rejects("repeated declaration")

    def test_no_module_list(self):
        for output in ("", json.dumps(self.rows[0])):
            with self.assertRaisesRegex(ValueError, "no module list"):
                sm.parse(output, [])


class Declarations(unittest.TestCase):
    def setUp(self):
        self.migration = {
            "files": {"lean/Thesis/R.lean": {"before": "x", "after": "y"},
                      "lean/Thesis/New.lean": {"before": None, "after": "z"}},
            "renamed": {"Thesis.R.old": "Thesis.New.lemma"},
            "reproved": {"Thesis.R.old": "Thesis.R", "Thesis.S.user": "Thesis.S"}}
        self.modules = {"Thesis.R", "Thesis.S"}
        self.before = table(
            row("Thesis.R", "Thesis.R.old"), row("Thesis.R", "Thesis.R.old._unary"),
            row("Thesis.R", "_private.Thesis.R.0.Thesis.R.old._proof_1_1"),
            row("Thesis.R", "Thesis.R.f", kind="def", value="body"), row("Thesis.R", "Thesis.R.uses_f"),
            row("Thesis.S", "Thesis.S.user"), row("Thesis.S", "_private.Thesis.S.0.Thesis.S.user._proof_1_1"))
        self.after = copy.deepcopy(self.before)
        del self.after["Thesis.R.old._unary"], self.after["_private.Thesis.R.0.Thesis.R.old._proof_1_1"]
        self.after["Thesis.R.old"].update(value="alias", axioms=["propext"])
        self.after["Thesis.S.user"].update(value="shorter", axioms=[])
        self.after["_private.Thesis.S.0.Thesis.S.user._proof_1_1"]["type"] = "another step"
        self.after |= table(
            row("Thesis.New", "Thesis.New.lemma", axioms=["propext"]), row("Thesis.New", "Thesis.New.lemma._unary"),
            row("Thesis.New", "_private.Thesis.New.0.Thesis.New.lemma._proof_1_1"))

    def compare(self):
        return sm.compare(self.before, self.after, self.migration, self.modules)

    def rejects(self, message):
        with self.assertRaisesRegex(ValueError, message):
            self.compare()

    def test_accepts_the_move(self):
        self.assertEqual(self.compare(), {"Thesis.R.old", "Thesis.S.user"})

    def test_partial_closure(self):
        # A batch without S expects only the proofs of the modules it loads.
        self.modules.discard("Thesis.S")
        for rows in (self.before, self.after):
            for name in [name for name in rows if rows[name]["module"] == "Thesis.S"]:
                del rows[name]
        self.assertEqual(self.compare(), {"Thesis.R.old"})

    def test_nothing_to_compare(self):
        self.before, self.after = {}, {}
        self.rejects("recorded declaration missing")

    def test_missing_recorded_declaration(self):
        del self.before["Thesis.S.user"], self.after["Thesis.S.user"]
        self.rejects("recorded declaration missing: Thesis.S.user")

    def test_recorded_declaration_in_another_module(self):
        self.migration["reproved"]["Thesis.S.user"] = "Thesis.R"
        self.rejects("recorded declaration missing: Thesis.S.user")

    def test_missing_moved_declaration(self):
        del self.after["Thesis.New.lemma"]
        self.rejects("moved declaration missing: Thesis.New.lemma")

    def test_unlisted_proof(self):
        self.after["Thesis.R.uses_f"]["value"] = "other"
        self.rejects(r"changed proofs differ from the record: \['Thesis.R.uses_f'\]")

    def test_listed_proof_did_not_change(self):
        self.after["Thesis.S.user"]["value"] = "proof"
        self.rejects(r"changed proofs differ from the record: \['Thesis.S.user'\]")

    def test_changed_field(self):
        for field, value in dict(type="U", kind="opaque", levels=["u"], module="Thesis.S").items():
            for name in ("Thesis.R.uses_f", "Thesis.R.old"):
                with self.subTest(field=field, name=name):
                    self.setUp()
                    self.after[name][field] = value
                    self.rejects(f"{name}: {field} changed|recorded declaration missing: {name}")

    def test_new_name_with_another_statement(self):
        for field, value in dict(type="U", kind="opaque", levels=["u"]).items():
            with self.subTest(field=field):
                self.setUp()
                self.after["Thesis.New.lemma"][field] = value
                self.rejects(f"Thesis.New.lemma: {field} differs from Thesis.R.old")

    def test_changed_definition(self):
        self.after["Thesis.R.f"]["value"] = "other"
        self.rejects("definition changed")

    def test_removed_declaration(self):
        del self.after["Thesis.R.uses_f"]
        self.rejects("declarations removed")

    def test_added_declarations(self):
        for module, name, kind in (
                ("Thesis.New", "Thesis.New.more", "theorem"),
                ("Thesis.New", "Thesis.IRC.ircs.eq_1", "theorem"),
                ("Thesis.New", "Thesis.New.lemma.more", "theorem"),
                ("Thesis.New", "Thesis.New.lemma._more", "axiom False"),
                ("Thesis.New", "_private.Thesis.R.0.Thesis.New.lemma._proof_1_2", "theorem"),
                ("Thesis.R", "Thesis.R.more", "theorem"),
                ("Thesis.R", "Thesis.R.old._more", "axiom False"),
                ("Thesis.R", "Thesis.R.uses_f._proof_1", "theorem")):
            with self.subTest(name=name, kind=kind):
                self.setUp()
                self.after[name] = row(module, name, kind=kind)
                self.rejects("unexpected declaration")

    def test_axiom(self):
        for name in ("Thesis.New.lemma", "Thesis.R.old", "Thesis.S.user"):
            with self.subTest(name=name):
                self.setUp()
                self.after[name]["axioms"].append("sorryAx")
                self.rejects(f"disallowed axiom in {name}")


if __name__ == "__main__":
    unittest.main()
