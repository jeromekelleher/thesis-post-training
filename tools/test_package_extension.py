"""Regression checks for historical replays under the pinned FormalPapers package extension."""
import copy
import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import package_extension as extension
import pilot_snapshot as pilot
import replay_modules as replay
import source_migration as migration


BASE = "05d45a98b46eb631bf785f0d20fcded9bbd51a7d"


class PackageExtension(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old = {p: subprocess.check_output(["git", "show", f"{BASE}:{p}"], cwd=pilot.ROOT).decode()
                   for p in (*extension.FILES, extension.TOOLCHAIN)}
        cls.new = {p: (pilot.ROOT / p).read_text() for p in cls.old}

    def test_lock_preserves_every_prior_entry(self):
        old, new = (json.loads(c["lean/lake-manifest.json"]) for c in (self.old, self.new))
        prior = old.pop("packages")
        entries = new.pop("packages")
        self.assertEqual(old, new)
        self.assertTrue(all(package in entries for package in prior))
        added = {pilot.package_directory(package) for package in entries if package not in prior}
        self.assertEqual(added, {"FormalPapers", "TauCeti", "cslib", "cslib-frontier"})

    def test_only_both_digests_and_the_toolchain_match(self):
        old, new = ({p: pilot.sha(s) for p, s in c.items()} for c in (self.old, self.new))
        self.assertTrue(extension.exact_extension(old, new))
        self.assertFalse(extension.exact_extension(new, old))
        for path in old:
            self.assertFalse(extension.exact_extension(old, new | {path: "edited"}))
            self.assertFalse(extension.exact_extension(old | {path: "edited"}, new))

    def test_snapshot_reuse_requires_whole_entries(self):
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            for path, text in self.old.items():
                (work / Path(path).name).write_text(text)
            self.assertTrue(pilot.lock_is_current(work))
            old = json.loads(self.old["lean/lake-manifest.json"])
            for field in ("rev", "url"):
                changed = copy.deepcopy(old)
                changed["packages"][0][field] += "changed"
                (work / "lake-manifest.json").write_text(json.dumps(changed))
                self.assertFalse(pilot.lock_is_current(work))

    def test_current_sources_outside_enum_baseline(self):
        from contextlib import contextmanager
        from io import StringIO
        imported = "lean/Thesis/Later.lean"
        source = "theorem newlyApproved : True := trivial"
        recorded = {p: pilot.sha(t) for p, t in self.old.items()} | {imported: pilot.sha(source)}
        builds = []

        @contextmanager
        def build(files, targets, seed=None):
            builds.append(files)
            yield Path("/build"), ""

        with mock.patch.object(migration, "current", (self.new | {imported: source}).__getitem__), \
             mock.patch.object(migration, "build_package", build), mock.patch.object(migration, "dump", return_value={}), \
             mock.patch("sys.stdout", new_callable=StringIO):
            migration.verify_extension(recorded)
        self.assertEqual(len(builds), 2)
        for files, config in zip(builds, (self.old, self.new)):
            self.assertEqual(files[Path("Thesis/Later.lean")], source)
            self.assertEqual(files[Path("lake-manifest.json")], config["lean/lake-manifest.json"])

    def test_cold_cache_compiles_external_proof(self):
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            (work / "lean-toolchain").write_text("test")
            for pkg, module in [("FormalPapers", "PaperLib/A"), ("TauCeti", "TauCeti/B")]:
                file = work / ".lake/packages" / pkg / (module + ".lean")
                file.parent.mkdir(parents=True)
                file.write_text("source")
            imports = {"PaperLib.A": ["Mathlib.A", "TauCeti.B"], "TauCeti.B": ["Mathlib.B"]}
            with mock.patch.object(replay, "extract", side_effect=lambda r, *_: {m: imports[m] for m in r["headers"]}), \
                 mock.patch.object(replay, "lake", return_value=False) as lake:
                replay.build_external(work, ["PaperLib.A"], [{"name": "mathlib"}])
            self.assertEqual(lake.call_args_list, [
                mock.call(work, "build", "--no-build", "PaperLib.A", required=False),
                mock.call(work, "exe", "cache", "get", "Mathlib.A", "Mathlib.B"),
                mock.call(work, "build", "PaperLib.A")])


if __name__ == "__main__":
    unittest.main()
