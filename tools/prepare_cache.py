"""Prepare the external dependencies of the thesis from the committed Lean and Lake pins."""
import json

from pilot_snapshot import LEAN, check
from replay_modules import TOOLCHAIN_LIBRARIES, build_external, extract, lake, select_pinned_toolchain


def main():
    select_pinned_toolchain()
    manifest = LEAN / "lake-manifest.json"
    pinned = manifest.read_bytes()
    lake(LEAN, "env", "true")
    check(pinned == manifest.read_bytes(), "Lake changed the package lock")
    files = [LEAN / "Thesis.lean", *sorted((LEAN / "Thesis").rglob("*.lean"))]
    modules = {str(p.relative_to(LEAN)): p.read_text() for p in files}
    imports = extract({"headers": modules}, LEAN, (LEAN / "lean-toolchain").read_text())
    external = {m for names in imports.values() for m in names if m.split(".")[0] not in TOOLCHAIN_LIBRARIES | {"Thesis"}}
    build_external(LEAN, sorted(external), json.loads(pinned)["packages"])
    print(f"The external imports of {len(files)} thesis modules are built.")


if __name__ == "__main__":
    main()
