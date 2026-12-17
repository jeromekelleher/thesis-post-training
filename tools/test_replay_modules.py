"""Regression tests for replay_modules.py and split_checks.py on a small two-module batch.

The first classes need only Python and Git, `python3 tools/test_replay_modules.py Manifest Sources Splits`.
The others run Lean one process at a time and need the packages of lean/. When the compiler is shared
with other builds, run `lake env python3 ../tools/test_replay_modules.py` from lean/ instead.
"""
import contextlib
import copy
import io
import json
import os
import re
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import replay_modules as rm
import split_checks as sc
from validate_datasets import records

CONFIG = {f"lean/{name}": (rm.LEAN / name).read_text()
          for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")}
# The theorem `autoBound` needs this option, which is not the project's own.
CONFIG["lean/lakefile.toml"] = CONFIG["lean/lakefile.toml"].replace('"Thesis"', '"Fix"').replace(
    "autoImplicit = false", "autoImplicit = true")
TOOLCHAIN = CONFIG["lean/lean-toolchain"]
BASE = """module

public import Init.Data.Nat.Basic

@[expose] public section

namespace Fix.Base

def double (n : Nat) (k : Nat := 2) : Nat := k * n

theorem shared : double 1 = 2 := rfl

end Fix.Base
"""
# Mathlib.Tactic.Lemma is imported by the target alone. Each theorem precedes a command that the
# former textual search did not recognize.
MAIN = """module

public import Fix.Base -- a trailing comment
/- import Fix.Missing -/
public import Mathlib.Tactic.Lemma

@[expose] public section

namespace Fix.Main

open Fix.Base

def f : Nat → Nat
  | 0 => 1
  | n + 1 => f n

/-- The documentation contains ∀ and x := y. -/
theorem shared : f 0 = 1 := by rfl

@[simp] theorem named : double (k := 3) 1 = 3 := by
  decide

instance : Inhabited Nat := ⟨0⟩

section
variable (n : Nat) (h : 0 < n)
include h

private theorem helper : n ≠ 0 := by omega

theorem letIn : let m := n; 0 < m := by
  have := helper n h
  omega

end

theorem down (n : Nat) : f n = 1 := match n with
  | 0 => rfl
  | n + 1 => down n
termination_by n

lemma viaLemma : f 2 = 1 := down 2

open Nat in
theorem opened : succ 0 = 1 := rfl

open Nat in theorem sameLine : succ 1 = 2 := rfl

section
  theorem indented : f 1 = 1 := by rfl
end

theorem autoBound (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩

private theorem hidden : f 3 = 1 := by rfl

theorem restated : f 3 = 1 := hidden

namespace Inner

theorem shared (_ : f 0 = 1 := rfl) : double (k := 5) 1 = 5 := rfl
-- no declaration follows"""
SOURCES = {**CONFIG, "lean/Fix/Base.lean": BASE, "lean/Fix/Main.lean": MAIN,
           "thesis/fix.tex": "one\ntwo\x0c two\nthree\n"}
MAIN_NAMES = ["Fix.Main." + name for name in
              ("shared", "named", "letIn", "down", "viaLemma", "opened", "sameLine", "indented", "autoBound",
               "restated", "Inner.shared")]
SOURCE = {"path": "thesis/fix.tex", "lines": [1, 2]}
LEDGER = {
    "source_revision": "s", "formal_revision": "f", "split": "train", "capture": "git-snapshot",
    "statement_review": "author approved",
    "targets": {"item": {"file": "Fix/Main.lean", "declarations": MAIN_NAMES, "source": SOURCE,
                         "supporting_tasks": {"Fix.Base.shared": "Fix/Base.lean"},
                         "source_lines": {"Fix.Base.shared": {"lines": [3, 3], "outside_family": "next line"},
                                          "Fix.Main.named": [2, 2]}, "reading": "r"}},
    "task_roles": {"proof": MAIN_NAMES, "support": ["Fix.Base.shared"]},
}
MODULES = ["lean/Fix/Main.lean", "lean/Fix/Base.lean"]


def edited(ledger, **target):
    """Copy the ledger with changes to its only target."""
    ledger = copy.deepcopy(ledger)
    ledger["targets"]["item"].update(target)
    return ledger


def task(name, split, family="other", lines=(8, 9), text="", **fields):
    return {"id": f"{family}/{name}", "declaration": name, "split": split, "family": family,
            "source_revision": "s", "source": {"path": SOURCE["path"], "lines": list(lines), "text": text}, **fields}


class Repository:
    """A temporary project with Git history, installed as the tools' root."""

    def __init__(self, test):
        directory = tempfile.TemporaryDirectory()
        test.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.git("init", "-q")
        (self.root / "inventory").mkdir()
        (self.root / "inventory/results.json").write_text('{"results": []}')
        for target, name, value in ((rm, "ROOT", self.root),
                                    (rm.batch_manifests, "INVENTORY_DIR", self.root / "inventory")):
            patch = mock.patch.object(target, name, value)
            patch.start()
            test.addCleanup(patch.stop)

    def git(self, *args):
        identity = ("-c", "user.name=Test", "-c", "user.email=test@example.invalid", "-c", "commit.gpgsign=false")
        return subprocess.check_output(["git", *identity, *args], cwd=self.root, text=True).strip()

    def commit(self, files):
        for path, text in files.items():
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_bytes(text.encode())
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", "fixture")
        return self.git("rev-parse", "HEAD")


class Manifest(unittest.TestCase):
    def test_names_and_roles_are_unambiguous(self):
        self.assertEqual(len(rm.declared_targets(LEDGER, SOURCES)), 12)
        target = LEDGER["targets"]["item"]
        for change in ({"targets": {"item": target, "again": target}},
                       {"task_roles": {"proof": [*MAIN_NAMES, "Fix.Base.shared"], "support": ["Fix.Base.shared"]}},
                       {"task_roles": {"proof": MAIN_NAMES}}):
            with self.subTest(change=list(change)), self.assertRaises(ValueError):
                rm.declared_targets({**LEDGER, **change}, SOURCES)

    def test_import_closure_rejects_cycles_and_unpinned_modules(self):
        graph = {"lean/P/A.lean": ["P.B"], "lean/P/B.lean": ["P.A", "Ext.C", "Std"]}
        with self.assertRaisesRegex(ValueError, "own context"):
            rm.import_closure("lean/P/A.lean", graph)
        with self.assertRaisesRegex(ValueError, "does not pin"):
            rm.import_closure("lean/P/A.lean", {"lean/P/A.lean": ["P.Missing"]})
        graph["lean/P/B.lean"] = ["Ext.C", "Std"]
        self.assertEqual(rm.import_closure("lean/P/A.lean", graph), ({"lean/P/B.lean"}, {"Ext.C"}))

    def test_configuration_must_be_pinned_and_supported(self):
        for name in CONFIG:
            sources = {path: text for path, text in SOURCES.items() if path != name}
            with self.subTest(missing=name), self.assertRaisesRegex(ValueError, "must pin"):
                with rm.build_snapshot(sources, MODULES):
                    pass
        extra = {"lean/lakefile.toml": 'moreLeanArgs = ["-DmaxRecDepth=1"]\n' + CONFIG["lean/lakefile.toml"]}
        with self.assertRaisesRegex(ValueError, "extra Lean arguments"):
            with rm.build_snapshot({**SOURCES, **extra}, MODULES):
                pass

    def test_options_come_from_lake_and_keep_the_kernel_on(self):
        with tempfile.TemporaryDirectory() as directory:
            setup = Path(directory) / ".lake/build/ir/Fix/Main.setup.json"
            setup.parent.mkdir(parents=True)
            for options, plugins, message in (({"autoImplicit": True}, [], None), ({}, ["p"], "plugins"),
                                              ({"debug.skipKernelTC": True}, [], "kernel"),
                                              ({"weak.debug.skipKernelTC": True}, [], "kernel")):
                setup.write_text(json.dumps({"options": options, "plugins": plugins, "dynlibs": []}))
                with self.subTest(options=options, plugins=plugins):
                    if message:
                        with self.assertRaisesRegex(ValueError, message):
                            rm.module_options(Path(directory), "Fix/Main")
                    else:
                        self.assertEqual(rm.module_options(Path(directory), "Fix/Main"), options)

    def test_source_spans(self):
        target = LEDGER["targets"]["item"]
        # A form feed is not a line break for TeX or the chapter index.
        self.assertEqual(rm.source_span(target, "Fix.Main.shared", SOURCES)["text"], "one\ntwo\x0c two")
        self.assertEqual(rm.source_span(target, "Fix.Base.shared", SOURCES),
                         {"path": "thesis/fix.tex", "lines": [3, 3], "text": "three", "outside_family": "next line"})
        for lines, message in (([3, 3], "disagree"), ([2, 4], "invalid source span"), ([0, 1], "invalid source span"),
                               ({"lines": [3, 3], "outside_family": " "}, "reason"),
                               ({"lines": [1, 1], "outside_family": "not outside"}, "disagree")):
            change = edited(LEDGER, source_lines={"Fix.Main.named": lines})["targets"]["item"]
            with self.subTest(lines=lines), self.assertRaisesRegex(ValueError, message):
                rm.source_span(change, "Fix.Main.named", SOURCES)
        with self.assertRaisesRegex(ValueError, "source_lines for unknown"):
            rm.declared_targets(edited(LEDGER, source_lines={"Fix.Main.nmaed": [2, 2]}), SOURCES)

    def test_nested_proofs_share_a_compilation(self):
        def pair(prefix, name, completion=" p"):
            return prefix, {"declaration": name, "statement": f"theorem {name}", "completion": completion}
        first, second = pair("", "a"), pair("theorem a := p\n", "b")
        self.assertEqual(rm.submissions([first, second]), [("theorem a := p\ntheorem b := p", ["b", "a"])])
        self.assertEqual(len(rm.submissions([first, second], isolated=True)), 2)
        # Neither an altered proof nor one that stops inside a line is covered by another file.
        for altered in (pair("", "a", " q"), pair("", "a", "")):
            self.assertEqual(len(rm.submissions([altered, second])), 2)

    def test_inherited_toolchain_is_dropped(self):
        with tempfile.TemporaryDirectory() as directory:
            proxy, pinned = Path(directory) / "bin", Path(directory) / "toolchains/other/bin"
            for path in (proxy, pinned):
                path.mkdir(parents=True)
                for name in ("lean", "lake"):
                    (path / name).write_text("#!/bin/sh\n")
                    (path / name).chmod(0o755)
            with mock.patch.dict(os.environ, {"PATH": f"{pinned}:{proxy}", "ELAN_TOOLCHAIN": "x", "LEAN_PATH": "y"}):
                rm.select_pinned_toolchain()
                self.assertEqual(os.environ["PATH"], str(proxy))
                self.assertFalse({"ELAN_TOOLCHAIN", "LEAN_PATH"} & os.environ.keys())


class Sources(unittest.TestCase):
    def test_pinned_revisions_and_bytes(self):
        repo = Repository(self)
        source = repo.commit({"thesis/a.tex": "old\r\nline\n"})
        formal = repo.commit({"thesis/a.tex": "new\n", "lean/A.lean": "def a := 1\n", "lean/lean-toolchain": "t\n"})
        repo.commit({"lean/A.lean": "def a := 2\n"})
        files = {"thesis/a.tex": "old\r\nline\n", "lean/A.lean": "def a := 1\n", "lean/lean-toolchain": "t\n"}
        ledger = {"source_revision": source, "formal_revision": formal,
                  "files": {path: rm.sha(text) for path, text in files.items()}}
        self.assertEqual(rm.read_sources(ledger), files)
        with self.assertRaisesRegex(ValueError, "current input differs"):
            rm.read_sources(ledger, check_current=True)
        # The digest with translated line endings describes other bytes.
        wrong = {**ledger, "files": {**ledger["files"], "thesis/a.tex": rm.sha("old\nline\n")}}
        with self.assertRaisesRegex(ValueError, "pinned input changed"):
            rm.read_sources(wrong)
        omitted = {**ledger, "files": {"lean/A.lean": ledger["files"]["lean/A.lean"]}}
        with self.assertRaisesRegex(ValueError, "omits Lean configuration.*lean-toolchain"):
            rm.read_sources(omitted)

    def test_pilot_tasks_receive_their_inventory_span(self):
        repo = Repository(self)
        (repo.root / "inventory/results.json").write_text(json.dumps({"results": [
            {"id": "fam", "source": {"path": "thesis/a.tex", "first_line": 4, "last_line": 6}}]}))
        for batch, name, row in (("proof", "pilot", {"family": "fam", "informal": "x\u2028y", "declaration": "T.a"}),
                                 ("own", "tasks", {"declaration": "T.b"}), ("new", "tasks", {"declaration": "T.c"})):
            path = repo.root / f"datasets/{batch}/{name}.jsonl"
            path.parent.mkdir(parents=True)
            path.write_text(json.dumps(row, ensure_ascii=False) + "\n")
        rows = {row["declaration"]: row for row in sc.recorded_tasks(repo.root, "own")}
        self.assertEqual(sorted(rows), ["T.a", "T.c"])
        self.assertEqual(rows["T.a"]["source"], {"path": "thesis/a.tex", "lines": [4, 6], "text": "x\u2028y"})
        (repo.root / "datasets/new/tasks.jsonl").write_text('{"declaration": "unqualified"}\n')
        with self.assertRaisesRegex(ValueError, "not a qualified name"):
            sc.recorded_tasks(repo.root, "own")


class Splits(unittest.TestCase):
    PUBLIC = {"split": "counting-development", "source_revision": "s"}
    TRAIN = {"split": "train", "source_revision": "s"}
    SOURCE = {"path": SOURCE["path"], "lines": [1, 2], "text": "a line that is long enough to compare"}

    def overlaps(self, ledger, *recorded):
        return sc.source_overlaps(ledger, [("T.new", "item", self.SOURCE)], recorded)

    def test_declarations_families_and_passages_stay_in_one_split(self):
        far = {"path": SOURCE["path"], "lines": [50, 51], "text": self.SOURCE["text"]}
        crossing = [task("T.renamed", "test", family="item"), task("T.x", "test", lines=(2, 3)),
                    {**task("T.x", "test"), "source_revision": "later", "source": far}]
        for row in crossing:
            with self.subTest(row=row), self.assertRaisesRegex(ValueError, "share a source passage"):
                self.overlaps(self.TRAIN, row)
            public = {**row, "split": "pilot"}
            with self.subTest(row=public), self.assertRaisesRegex(ValueError, "share a source passage"):
                self.overlaps(self.TRAIN, public)
            self.assertEqual(self.overlaps(self.PUBLIC, public),
                             [{"family": "item", "overlaps": row["family"], "split": "pilot"}])
        self.assertEqual(self.overlaps(self.TRAIN, task("T.x", "test"), task("T.new", "train", family="item")), [])
        for ledger, split in ((self.TRAIN, "test"), (self.PUBLIC, "pilot")):
            with self.assertRaisesRegex(ValueError, "already a task"):
                self.overlaps(ledger, task("T.new", split))

    def test_exposures_are_documented_per_task(self):
        visible = {"T.a": ["T.pilot", "T.held"], "T.b": ["T.pilot"]}
        pilot, held = task("T.pilot", "pilot"), task("T.held", "test")
        public = {"exposes": "T.pilot", "split": "pilot", "tasks": ["T.a", "T.b"]}
        self.assertEqual(sc.split_exposures(self.TRAIN, visible, [pilot]), [public])
        with self.assertRaisesRegex(ValueError, "T.a exposes T.held from held-out split test"):
            sc.split_exposures(self.TRAIN, visible, [pilot, held])
        waiver = {"exposes": "T.held", "split": "test", "tasks": ["T.a"], "reason": "agreed"}
        ledger = {**self.TRAIN, "split_exposures": [waiver]}
        self.assertCountEqual(sc.split_exposures(ledger, visible, [pilot, held]), [public, waiver])
        with self.assertRaisesRegex(ValueError, "T.b exposes T.held"):
            sc.split_exposures(ledger, {**visible, "T.b": ["T.held"]}, [held])
        with self.assertRaisesRegex(ValueError, "unused"):
            sc.split_exposures(ledger, visible, [pilot])
        for change, message in (({"reason": " "}, "needs a reason"), ({"tasks": ["T.held"]}, "cannot be waived"),
                                ({"tasks": ["T.a", "T.a"]}, "repeated")):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, message):
                sc.documented_exposures({"split_exposures": [{**waiver, **change}]})

    def test_recorded_contexts_may_not_show_a_held_out_proof(self):
        repo = Repository(self)
        prefix = "import P.Lib\nnamespace P\ntheorem B : True := trivial\n  "
        formal = repo.commit({"lean/P/Main.lean": prefix + "theorem C : True := trivial\ntheorem D : True := B\n",
                              "lean/P/Lib.lean": "theorem P.Lib.A : True := trivial\n",
                              "lean/P/Unrelated.lean": "theorem P.E : True := trivial\n"})
        # The recorded batch is replayed at its own revision. Later edits are irrelevant.
        repo.commit({"lean/P/Main.lean": "theorem P.C : True := trivial\n"})
        ref = {"path": "lean/P/Main.lean", "sha256": rm.sha(prefix), "lines": 3, "bytes": len(prefix)}
        recorded = [task("P.C", "train", formal_revision=formal, context=ref)]

        def headers(request, *_):
            return {path: re.findall(r"^import (\S+)", text, re.M) for path, text in request["headers"].items()}

        def export(split, name, tasks=recorded):
            sc.check_recorded_contexts({"split": split}, [name], tasks, rm.recorded_context(None, TOOLCHAIN))

        with mock.patch.object(rm, "extract", headers):
            for name in ("P.B", "P.Lib.A"):
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, f"already exposes {name}"):
                    export("test", name)
            for split, name in (("test", "P.D"), ("test", "P.E"), ("train", "P.B"), ("pilot", "P.B")):
                export(split, name)
            # An indented target cannot be restored from a line count.
            lines_only = [{**recorded[0], "context": {k: v for k, v in ref.items() if k != "bytes"}}]
            with self.assertRaisesRegex(ValueError, "cannot be reconstructed"):
                export("test", "P.D", lines_only)


def extract_one(body, target, options=()):
    request = dict(module="M", source=body, options=dict(options), targets=[target], known=[])
    return rm.extract(request, rm.LEAN, TOOLCHAIN)[target]


class Extraction(unittest.TestCase):
    def test_headers(self):
        header = "module -- note\n/- import Z -/\nimport A import all B.C\npublic meta import D -- E\n/-! import F -/\n"
        self.assertEqual(rm.extract({"headers": {"M": header}}, rm.LEAN, TOOLCHAIN), {"M": ["A", "B.C", "D"]})

    def test_unsupported_targets_fail_clearly(self):
        cases = [
            ("def f : Nat → Nat\n  | 0 => 1\n  | n + 1 => f n\ntheorem g : f 0 = 1 := by rfl\n", "f", "not a theorem"),
            ("theorem t : ∀ n : Nat, n = n\n  | 0 => rfl\n  | _ + 1 => rfl\n", "t", "equation"),
            ("mutual\ntheorem a : True := trivial\ntheorem b : True := trivial\nend\n", "a", "continues after the proof"),
            ("private theorem p : True := trivial\n", "p", "no public declaration"),
            ("namespace N\ntheorem t : True := trivial\n", "t", "no public declaration"),
            ("theorem t : True\n  := trivial\n", "t", None),
            ("theorem t : True:= trivial\n", "t", "separator"),
            ("theorem t : True := by exact missing\n", "t", "does not elaborate"),
            ("theorem bad : True := by exact missing\ntheorem t : True := trivial\n", "t", "does not elaborate"),
            ("theorem t : True := trivial )\ndef x := 1\n", "t", "does not elaborate"),
            ("theorem t : True := trivial\n", "Nat.add_comm", "not declared in this module"),
        ]
        for body, target, message in cases:
            with self.subTest(body=body):
                if message is None:
                    self.assertEqual(extract_one(body, target)["statement"], "theorem t : True\n ")
                else:
                    with self.assertRaisesRegex(ValueError, message):
                        extract_one(body, target)

    def test_async_matches_pinned_frontend(self):
        body = ("import Lean\nopen Lean Elab Command\n"
                "run_cmd unless Elab.async.get (← getOptions) do throwError \"async disabled\"\n"
                "theorem t : True := trivial")
        self.assertEqual(extract_one(body, "t")["completion"], " trivial")
        with self.assertRaisesRegex(ValueError, "async disabled"):
            extract_one(body, "t", {"Elab.async": False})
        with self.assertRaisesRegex(ValueError, "source does not elaborate"):
            extract_one("theorem invalid : False := by decide\ntheorem t : False := invalid", "t")

    def test_lake_options_reach_the_elaborator(self):
        body = "theorem t (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩\n"
        options = {"autoImplicit": True, "maxRecDepth": "1000", "weak.not.defined": True}
        self.assertEqual(extract_one(body, "t", options)["completion"], " ⟨h.2, h.1⟩")
        with self.assertRaisesRegex(ValueError, "does not elaborate"):
            extract_one(body, "t", {"autoImplicit": False})
        strict = {"warningAsError": True}
        self.assertEqual(extract_one("theorem t : True := trivial", "t", strict)["completion"], " trivial")
        with self.assertRaisesRegex(ValueError, "does not elaborate"):
            extract_one("theorem t : True := sorry", "t", strict)


class Packages(unittest.TestCase):
    def test_older_lock_is_installed_beside_the_working_tree(self):
        dep = Repository(self)
        rev = dep.commit({"lakefile.toml": 'name = "dep"\n[[lean_lib]]\nname = "Dep"\n',
                          "Dep.lean": "theorem dep : True := trivial\n"})
        dep.commit({"Dep.lean": "theorem later : True := trivial\n"})
        package = {"url": str(dep.root), "type": "git", "subDir": None, "scope": "", "rev": rev, "name": "dep",
                   "manifestFile": "lake-manifest.json", "inputRev": rev, "inherited": False,
                   "configFile": "lakefile.toml"}
        sources = {
            "lean/lean-toolchain": TOOLCHAIN,
            "lean/lakefile.toml": f'name = "Old"\n[[require]]\nname = "dep"\ngit = "{dep.root}"\nrev = "{rev}"\n'
                                  '[[lean_lib]]\nname = "Old"\n',
            "lean/lake-manifest.json": json.dumps({"version": "1.3.0", "packagesDir": ".lake/packages",
                                                   "packages": [package], "name": "Old", "lakeDir": ".lake"}),
            "lean/Old.lean": "import Dep\ntheorem old : True := dep\n"}
        self.assertNotEqual(sources["lean/lake-manifest.json"], CONFIG["lean/lake-manifest.json"])
        with tempfile.TemporaryDirectory() as cache, contextlib.redirect_stderr(io.StringIO()) as notice, \
                mock.patch.dict(os.environ, {"THESIS_PACKAGE_CACHE": cache}):
            with rm.build_snapshot(sources, ["lean/Old.lean"]) as environments:
                (work, _), *_ = environments["lean/Old.lean"]
                self.assertEqual((work / ".lake/packages").resolve().parent.parent, Path(cache).resolve())
                parts = rm.extract_parts([("f", {}, "lean/Old.lean", "old", "proof")], sources, environments, [])
                self.assertEqual(parts["old"]["completion"], " dep")
            self.assertIn("pinned lock", notice.getvalue())
            # Local edits to the cache are noticed.
            (next(Path(cache).iterdir()) / "packages/dep/Dep.lean").write_text("theorem dep : True := sorry\n")
            with self.assertRaisesRegex(ValueError, "local edits|lake env"):
                with rm.build_snapshot(sources, ["lean/Old.lean"]):
                    pass


class Batch(unittest.TestCase):
    """One Lake build serves every test. The command line tests replace it, but nothing after it."""

    @classmethod
    def setUpClass(cls):
        snapshot = rm.build_snapshot(SOURCES, MODULES)
        cls.environments = cls.enterClassContext(snapshot)
        rows = rm.declared_targets(LEDGER, SOURCES)
        known = {row[3] for row in rows} | {"Fix.Base.double"}
        cls.parts = rm.extract_parts(rows, SOURCES, cls.environments, known)

    def tasks(self, ledger):
        return {task["declaration"]: task for _, task in rm.tasks(ledger, SOURCES, self.environments, self.parts)}

    def test_parts_and_contexts(self):
        rows = self.tasks(LEDGER)
        self.assertEqual(len({row["id"] for row in rows.values()}), 12)
        parts = {name: (row["statement"], row["completion"]) for name, row in rows.items()}
        self.assertEqual(parts, {
            "Fix.Base.shared": ("theorem shared : double 1 = 2", " rfl"),
            "Fix.Main.shared": ("theorem shared : f 0 = 1", " by rfl"),
            "Fix.Main.named": ("@[simp] theorem named : double (k := 3) 1 = 3", " by\n  decide"),
            "Fix.Main.letIn": ("theorem letIn : let m := n; 0 < m", " by\n  have := helper n h\n  omega"),
            "Fix.Main.down": ("theorem down (n : Nat) : f n = 1",
                              " match n with\n  | 0 => rfl\n  | n + 1 => down n\ntermination_by n"),
            "Fix.Main.viaLemma": ("lemma viaLemma : f 2 = 1", " down 2"),
            "Fix.Main.opened": ("theorem opened : succ 0 = 1", " rfl"),
            "Fix.Main.sameLine": ("theorem sameLine : succ 1 = 2", " rfl"),
            "Fix.Main.indented": ("theorem indented : f 1 = 1", " by rfl"),
            "Fix.Main.autoBound": ("theorem autoBound (h : p ∧ q) : q ∧ p", " ⟨h.2, h.1⟩"),
            "Fix.Main.restated": ("theorem restated : f 3 = 1", " hidden"),
            "Fix.Main.Inner.shared": ("theorem shared (_ : f 0 = 1 := rfl) : double (k := 5) 1 = 5", " rfl"),
        })
        for row in rows.values():
            ref = row["context"]
            prefix = SOURCES[ref["path"]].encode()[:ref["bytes"]].decode()
            self.assertEqual(rm.sha(prefix), ref["sha256"])
        self.assertTrue(MAIN[:MAIN.index("theorem sameLine")].endswith("open Nat in "))
        context = rows["Fix.Main.named"]["context"]
        self.assertEqual(context["project_imports"], {"Fix.Base": rm.sha(BASE)})
        self.assertEqual(context["imports"], ["Fix.Base", "Mathlib.Tactic.Lemma"])
        self.assertEqual(context["lean_options"], {"autoImplicit": True, "warningAsError": True})
        self.assertEqual(sorted(context["visible_tasks"]), ["item/Fix.Base.shared", "item/Fix.Main.shared"])
        self.assertEqual(rows["Fix.Base.shared"]["context"]["project_imports"], {})
        hints = {name: row["answer_hints"] for name, row in rows.items() if any(row["answer_hints"].values())}
        self.assertEqual(hints, {"Fix.Main.shared": {"same_type": [], "docstring": True},
                                 "Fix.Main.restated": {"same_type": ["Fix.Main.hidden"], "docstring": False}})

    def test_target_is_absent_from_its_library(self):
        for module, expected in (("lean/Fix/Main.lean", {"Base.olean"}), ("lean/Fix/Base.lean", set())):
            (_, path), *_ = self.environments[module]
            found = {p.name for entry in path.split(":") for p in Path(entry).glob("Fix/*.olean")}
            self.assertEqual(found, expected)

    def test_exposure_reaches_the_record(self):
        entry = {"exposes": "Fix.Base.double", "split": "test", "tasks": ["Fix.Main.named"], "reason": "agreed"}
        rows = self.tasks({**LEDGER, "split_exposures": [entry]})
        self.assertEqual(rows["Fix.Main.named"]["split_exposures"],
                         [{"declaration": "Fix.Base.double", "split": "test", "reason": "agreed"}])
        self.assertEqual(rows["Fix.Main.shared"]["split_exposures"], [])
        with self.assertRaisesRegex(ValueError, "do not occur"):
            self.tasks({**LEDGER, "split_exposures": [{**entry, "exposes": "Fix.Base.missing"}]})

    def test_approval_is_explicit_and_bound_to_content(self):
        # The ledger says "author approved" throughout, which approves no task.
        rows = self.tasks(LEDGER)
        self.assertEqual({row["author_approval"] for row in rows.values()}, {"pending"})
        with self.assertRaisesRegex(ValueError, "without author approval"):
            rm.check_approved([("", row) for row in rows.values()])
        entries = {name: {"review_digest": row["review_digest"], "approved_by": "author", "date": "2026-01-01"}
                   for name, row in rows.items()}
        approved = {**LEDGER, "approvals": entries}
        rm.check_approved([("", row) for row in self.tasks(approved).values()])
        roles = {"proof": ["Fix.Base.shared", *MAIN_NAMES[1:]], "support": [MAIN_NAMES[0]]}
        for change in (edited(approved, reading="other"), edited(approved, source={**SOURCE, "lines": [1, 3]},
                                                                 source_lines={}), {**approved, "task_roles": roles}):
            with self.assertRaisesRegex(ValueError, "approval is stale"):
                self.tasks(change)
        incomplete = {**LEDGER, "approvals": {MAIN_NAMES[0]: {**entries[MAIN_NAMES[0]], "approved_by": ""}}}
        with self.assertRaisesRegex(ValueError, "approval needs"):
            self.tasks(incomplete)
        with self.assertRaisesRegex(ValueError, "unknown declarations"):
            self.tasks({**LEDGER, "approvals": {"Fix.Main.missing": {}}})

    def test_replay_rejects_bad_proofs(self):
        pairs = {task["declaration"]: (prefix, task) for prefix, task in
                 rm.tasks(LEDGER, SOURCES, self.environments, self.parts)}
        prefix, row = pairs["Fix.Base.shared"]
        environments = {"lean/Fix/Base.lean": self.environments["lean/Fix/Base.lean"]}
        for before, completion, message in (("", " by omega", "error"), ("", " sorry", "sorry"),
                                            ("axiom cheat : double 1 = 2\n", " cheat", "disallowed axiom")):
            with self.subTest(completion=completion), self.assertRaisesRegex(ValueError, message):
                rm.replay([(prefix + before, {**row, "completion": completion})], environments)

    def test_command_line(self):
        repo = Repository(self)
        source = repo.commit({"thesis/fix.tex": SOURCES["thesis/fix.tex"]})
        formal = repo.commit({**SOURCES, "thesis/fix.tex": "later edition\n"})
        ledger = {**LEDGER, "split": "counting-development", "source_revision": source, "formal_revision": formal,
                  "files": {path: rm.sha(text) for path, text in SOURCES.items()}}
        manifest, out = repo.root / "inventory/fix.json", repo.root / "datasets/fix/tasks.jsonl"
        manifest.write_text(json.dumps(ledger, indent=2, ensure_ascii=False) + "\n")
        (repo.root / "inventory/chapters.json").write_text(json.dumps(
            {"source_revision": source, "items": [{"id": "item", "file": SOURCE["path"], "lines": SOURCE["lines"]}]}))
        pilot = repo.root / "datasets/proof/tasks.jsonl"
        pilot.parent.mkdir(parents=True)
        pilot.write_text(json.dumps(task("Fix.Base.double", "pilot")) + "\n")
        patch = mock.patch.object(rm, "build_snapshot", lambda *_: contextlib.nullcontext(self.environments))
        patch.start()
        self.addCleanup(patch.stop)

        def run(*flags):
            output = io.StringIO()
            with mock.patch("sys.argv", ["replay_modules.py", "fix", *flags]), contextlib.redirect_stdout(output):
                rm.main()
            return output.getvalue()

        with mock.patch.object(rm, "replay", side_effect=ValueError("bad proof")):
            with self.assertRaisesRegex(ValueError, "bad proof"):
                run("--export")
        self.assertFalse(out.exists())
        self.assertNotIn("tasks_sha256", json.loads(manifest.read_text()))
        self.assertIn("Main.lean: 11 proofs replayed and audited in 1 fresh", run("--export"))
        exported = out.read_bytes()
        self.assertEqual(json.loads(manifest.read_text())["split_exposures"], [
            {"exposes": "Fix.Base.double", "split": "pilot", "tasks": MAIN_NAMES + ["Fix.Base.shared"]}])
        with self.assertRaisesRegex(ValueError, "--replace"):
            run("--export")
        # Replay needs neither the other batches nor the current chapter index.
        pilot.unlink()
        (repo.root / "inventory/chapters.json").unlink()
        self.assertIn("12 awaiting author approval", run())
        with self.assertRaisesRegex(ValueError, "without author approval"):
            run("--require-approved")

        # Moving text across the boundary leaves a file that still compiles.
        rows = records(out)
        row, = (row for row in rows if row["declaration"] == "Fix.Main.named")
        row.update(statement="@[simp] theorem named : double (k", completion=" 3) 1 = 3 := by\n  decide")
        out.write_text("".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows))
        with self.assertRaisesRegex(ValueError, "digest in the manifest"):
            run()
        pinned = json.loads(manifest.read_text())
        manifest.write_text(json.dumps({**pinned, "tasks_sha256": rm.sha(out.read_text())}))
        with self.assertRaisesRegex(ValueError, "differ from the snapshot"):
            run()
        self.assertNotEqual(out.read_bytes(), exported)


if __name__ == "__main__":
    unittest.main()
