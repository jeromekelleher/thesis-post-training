"""Exercise the release axiom audit against a private dependency and an unimported module."""
import os
from pathlib import Path
import subprocess
import tempfile

from pilot_snapshot import LEAN, check


def main():
    with tempfile.TemporaryDirectory(prefix="thesis-audit-") as directory:
        work = Path(directory)
        (work / "lean-toolchain").write_bytes((LEAN / "lean-toolchain").read_bytes())
        (work / "Thesis").mkdir()
        env = dict(os.environ, LEAN_PATH=str(work))
        env.pop("ELAN_TOOLCHAIN", None)

        def lean(*args):
            return subprocess.run(["lean", *args], cwd=work, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)

        def compile_module(name, source):
            path = Path(*name.split("."))
            (work / path.with_suffix(".lean")).write_text(source)
            result = lean("-o", str(path.with_suffix(".olean")), str(path.with_suffix(".lean")))
            check(result.returncode == 0, result.stdout)

        (work / "CheckThesis.lean").write_bytes((LEAN / "CheckThesis.lean").read_bytes())
        compile_module("Outside", "axiom unaudited : False\nprivate theorem viaPrivate : False := unaudited\n"
                       "theorem throughPrivate : False := viaPrivate\n")
        compile_module("Thesis.Subject", "import Outside\ndef subject : Prop := True\n")
        compile_module("Thesis", "import Thesis.Subject\n")
        ok = lean("CheckThesis.lean")
        check(ok.returncode == 0 and "Audited" in ok.stdout, ok.stdout)
        compile_module("Thesis.Subject", "import Outside\nopaque subject : False := throughPrivate\n")
        bad = lean("CheckThesis.lean")
        check(bad.returncode != 0 and "disallowed axiom unaudited" in bad.stdout, bad.stdout)
        (work / "Thesis/Omitted.lean").write_text("theorem omitted : True := True.intro\n")
        missing = lean("CheckThesis.lean")
        check(missing.returncode != 0 and "missing module Thesis.Omitted" in missing.stdout,
              missing.stdout)
    print("Library audit accepted the control and rejected both the private dependency and missing module.")


if __name__ == "__main__":
    main()
