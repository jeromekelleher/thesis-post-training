"""Build the pilot's historical Thesis modules separately from the working tree."""
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
import zipfile
from contextlib import contextmanager
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
INVENTORY = ROOT / "inventory/results.json"
ARCHIVE = ROOT / "datasets/evaluation/pilot-sources.zip"


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def check(condition, message):
    if not condition:
        raise ValueError(message)


def git_file(revision, path):
    proc = subprocess.run(["git", "show", f"{revision}:{path}"], cwd=ROOT,
                          text=True, capture_output=True)
    if proc.returncode == 0:
        return proc.stdout
    inv = json.loads(INVENTORY.read_text())
    if revision == inv["formal_revision"] and path.startswith("lean/"):
        with zipfile.ZipFile(ARCHIVE) as archive:
            text = archive.read(path).decode()
    else:
        check(revision == inv["source_revision"], f"unknown revision {revision}")
        text = (ROOT / path).read_text()
    check(sha(text) == inv["historical_files"][path], f"missing verified snapshot {revision}:{path}")
    return text


def historical_build(inv):
    sources = {}
    for name, digest in inv["historical_files"].items():
        if name.startswith("lean/"):
            text = git_file(inv["formal_revision"], name)
            check(sha(text) == digest, f"historical source mismatch: {name}")
            sources[Path(name).relative_to("lean")] = text
    return build_package(sources)


def package_directory(package):
    """Lake escapes a name such as «cslib-frontier» in the lock, but not in its directory."""
    name = package["name"]
    if name.startswith("«") and name.endswith("»"):
        name = name[1:-1]
    check(name not in {"", ".", ".."} and Path(name).name == name, f"invalid package directory: {name}")
    return name


def lock_is_current(work):
    """Check that the working tree uses a snapshot's toolchain and has every entry of its lock.

    The working tree may lock further packages. Whole entries are compared because Lake resets the
    remote of an installed package whose URL differs."""
    current, pinned = (json.loads((path / "lake-manifest.json").read_text())["packages"] for path in (LEAN, work))
    return ((work / "lean-toolchain").read_text() == (LEAN / "lean-toolchain").read_text()
            and all(package in current for package in pinned))


@contextmanager
def build_package(sources, targets=(), seed=None):
    """Share locked third-party packages and build project oleans from the selected sources.
    Lake reuses a seeded artifact if its trace agrees with its inputs. The trace does not cover the
    artifact's own contents, so seed only from a build that can be trusted."""
    with tempfile.TemporaryDirectory(prefix="thesis-replay-") as directory:
        work = Path(directory)
        for name, text in sources.items():
            dest = work / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(text)
        # Import here since replay_modules uses the snapshot context manager for legacy batches.
        from replay_modules import TOOLCHAIN_LIBRARIES, extract, package_problem, provide_packages

        lock = json.loads((work / "lake-manifest.json").read_text())["packages"]
        packages = LEAN / ".lake/packages"
        if lock_is_current(work) and not package_problem(packages, lock):
            (work / ".lake").mkdir()
            (work / ".lake/packages").symlink_to(packages, target_is_directory=True)
        else:
            modules = {str(p): text for p, text in sources.items()
                       if str(p).endswith(".lean") and Path(p).name != "lakefile.lean"}
            headers = extract({"headers": modules}, work, (work / "lean-toolchain").read_text())
            roots = {Path(p).parts[0].split(".")[0] for p in modules}
            imports = {m for names in headers.values() for m in names
                       if m.split(".")[0] not in roots | TOOLCHAIN_LIBRARIES}
            provide_packages(work, sorted(imports))
        if seed is not None and seed.is_dir():
            shutil.copytree(seed, work / ".lake/build", symlinks=True)
        env = os.environ.copy()
        env.pop("LEAN_PATH", None)
        subprocess.run(["lake", "build", *targets], cwd=work, env=env, check=True, stdout=subprocess.PIPE)
        path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                      cwd=work, env=env, text=True).strip()
        yield work, path
