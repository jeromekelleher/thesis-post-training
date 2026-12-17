"""Build the blueprint site and PDF, compare the pages with the inventory, and record the result."""
import ast
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from html.parser import HTMLParser
from pathlib import Path
from urllib.request import Request, urlopen

from blueprint_lean import Problem, require, sha
from build_blueprint import NAMES, PROVED, REPOSITORY, STATES, anchor, lean_url, slug, split_candidates
from extract_inventory import SOURCE_HASHES, SOURCE_REVISION

MANIFEST, VERIFICATION = "blueprint/manifest.json", "blueprint/VERIFICATION.md"
LOCK = "blueprint/requirements.txt"
PYTHON = "3.12"
# The build reads these files, besides everything in blueprint/src.
TOOLS = ["lean/lakefile.toml", LOCK, "tools/audit_blueprint.py", "tools/blueprint_lean.py", "tools/blueprint_site.py", "tools/build_blueprint.py", "tools/package_extension.py"]
MATHJAX = {"equation*", "multline*", "cases"}  # environments that the pages use and MathJax supports
FETCH_SECONDS, BUILD_SECONDS = 600, 600
VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "track", "wbr"}


# Reading the pages

class Page(HTMLParser):
    """Collect IDs and links, and assign states, marks and links to the source item that contains them.

    A proof follows its statement in a container of its own. Its content is assigned to (slug, "proof").
    """

    def __init__(self, text, slugs=()):
        super().__init__()
        self.slugs, self.stack = set(slugs), []
        self.ids, self.links = Counter(), []
        self.states, self.badges, self.marks = defaultdict(list), defaultdict(list), defaultdict(list)
        self.item_links = defaultdict(set)  # (text, address) pairs
        self.item, self.anchors = None, []
        self.feed(text)
        self.close()

    def handle_starttag(self, tag, attributes):
        values = dict(attributes)
        identifier = values.get("id")
        if identifier:
            self.ids[identifier] += 1
        inherited = self.stack[-1][1] if self.stack else None
        classes = (values.get("class") or "").split()
        owner = inherited
        if identifier in self.slugs:
            owner = self.item = identifier
        elif "proof_wrapper" in classes and inherited is None and self.item:
            owner = self.item, "proof"
        if tag not in VOID:
            self.stack.append((tag, owner))
        if tag == "a" and "href" in values:
            self.links.append(values["href"])
            self.anchors.append((owner, values["href"], []))
        self.marks[owner] += [c.removeprefix("formalized-") for c in classes if c.startswith("formalized-")]
        for name, found in (("review-status", self.states), ("status-badge", self.badges)):
            if name in classes:
                found[owner] += [c.removeprefix("status-") for c in classes if c.startswith("status-") and c != name]

    def handle_startendtag(self, tag, attributes):
        self.handle_starttag(tag, attributes)
        if tag not in VOID:
            self.stack.pop()

    def handle_data(self, data):
        if self.anchors:
            self.anchors[-1][2].append(data)

    def handle_endtag(self, tag):
        if tag == "a" and self.anchors:
            owner, address, text = self.anchors.pop()
            self.item_links[owner].add((" ".join("".join(text).split()), address))
        for i in range(len(self.stack) - 1, -1, -1):
            if self.stack[i][0] == tag:
                del self.stack[i:]
                return


def read_graph(text):
    """Read the edges and the fill colour of each node from the DOT source in a graph page."""
    dot = re.search(r"renderDot\(`(.*?)`\)", text, re.S)
    require(dot, "a graph page has no DOT source")
    name = r'(?:"[^"]+"|[\w-]+)'
    edges = Counter((a.strip('"'), b.strip('"')) for a, b in re.findall(rf"({name})\s*->\s*({name})", dot[1]))
    body = re.sub(rf"{name}\s*->\s*{name}\s*\[[^\]]*\]", "", dot[1])
    nodes = {n.strip('"'): re.search(r'fillcolor="?([^",\]\s]+)', attributes)
             for n, attributes in re.findall(rf"({name})\s*\[([^\]]*)\]", body)}
    return edges, {n: match[1] for n, match in nodes.items() if match}


def fill_colours(root):
    """The fill colour of each state, read from the plasTeX package without importing it."""
    tree = ast.parse((root / "blueprint/src/thesisstatus.py").read_text())
    value = next(n.value for n in tree.body if isinstance(n, ast.Assign) and n.targets[0].id == "STATES")
    return {key: entry[2] for key, entry in ast.literal_eval(value).items()}


def external(links):
    return {(text, address) for text, address in links if re.match(r"(?:[a-z][a-z0-9+.-]*:|//)", address)}


def source_link(row, first, last):
    return f"{row['file']}:{first}-{last}", f"{REPOSITORY}/{SOURCE_REVISION}/{row['file']}{anchor(first, last)}"


def check_item(project, row, page, where, panel=False):
    """One item's container has to show its own state, thesis span and Lean links, and no other address outside the site."""
    key, name = row["slug"], f"{row['id']} in {where}"
    require(page.states[key] == [row["state"]], f"{name} shows the states {page.states[key]}, expected {row['state']}")
    lean = {(n, url) for n in row["declarations"] if (url := lean_url(project, n))}
    expected = {source_link(row, *row["lines"]), *lean}
    if panel and len(lean) == 1:
        expected |= {("Lean", url) for _, url in lean}  # leanblueprint's own short link
    found = external(page.item_links[key])
    require(found == expected, f"{name} has links that differ from the inventory: {sorted(found ^ expected)}")


def check_proof(row, page, where):
    """The proof of an item has to link its own thesis span and nothing else outside the site."""
    expected = set()
    if row["environment"] in PROVED and row.get("through_proof"):
        expected = {source_link(row, row["lines"][1] + 1, row["through_proof"])}
    found = external(page.item_links[row["slug"], "proof"])
    require(found == expected, f"the proof of {row['id']} in {where} has links that differ from the inventory: {sorted(found ^ expected)}")


def check_marks(row, page, where):
    """The formalized marks of a statement and its proof appear exactly where the generator allows them."""
    expected = ["statement"] + ["proof"] * (row["environment"] in PROVED) if row["leanok"] else []
    found = page.marks[row["slug"]]
    require(found == expected, f"{row['id']} in {where} has the formalized marks {found}, expected {expected}")


def check_destinations(root, project):
    """Compare the linked commits with the pinned thesis and the audited library, using git alone.

    Lean reported the line of every declaration to the audit, and the links use these lines.
    """
    library, audit = project["audit"]["library_revision"], project["audit"]
    expected = {SOURCE_REVISION: SOURCE_HASHES}
    if library:
        expected[library] = {p: d for p, d in audit["inputs"].items() if p == "lean/Thesis.lean" or p.startswith("lean/Thesis/")}
    for revision, files in expected.items():
        require(re.fullmatch(r"[0-9a-f]{40}", revision), f"expected a full commit ID, got {revision}")
        require(files, f"{revision} has no linked or audited files")
        for path, digest in files.items():
            blob = subprocess.run(["git", "--no-replace-objects", "cat-file", "blob", f"{revision}:{path}"],
                                  cwd=root, capture_output=True, timeout=120)
            require(blob.returncode == 0, f"{revision[:10]} lacks a reviewed file: {path}")
            require(sha(blob.stdout) == digest, f"{path} at {revision[:10]} is not the reviewed file")
    names = {n for r in project["items"].values() for n in r["declarations"]}
    if library:
        for name in names:
            file = project["declarations"][name]["file"]
            line = audit["declarations"][name]["line"]
            require(file in expected[library], f"{name} links outside the audited Thesis files")
            url = lean_url(project, name)
            require(url == f"{REPOSITORY}/{library}/{file}#L{line}", f"{name} links to {url}, not line {line}")
    return [f"ok: the local commit {revision[:10]} holds {len(files)} "
            + ("audited Thesis Lean files" if revision == library else "pinned thesis source files")
            for revision, files in expected.items()] + (
        [f"ok: {len(names)} declaration links use the line numbers reported by Lean"] if library else
        ["not checked: the audited Lean sources are not all committed, so declarations carry no links"])


def verify_site(project, web, declarations_file):
    """Compare the built pages with the inventory."""
    items = project["items"]
    slugs = {r["slug"]: r for r in items.values()}
    texts = {p.name: p.read_text() for p in sorted(web.glob("*.html"))}
    pages = {name: Page(text, slugs) for name, text in texts.items()}
    chapters = {name: page for name, page in pages.items() if not name.startswith("dep_graph")}

    for key, row in slugs.items():
        holders = [name for name, page in chapters.items() for _ in range(page.ids[key])]
        require(len(holders) == 1, f"{row['id']} appears {len(holders)} times in the built chapters")
        page = chapters[holders[0]]
        check_item(project, row, page, holders[0])
        require(page.badges[key] == [row["state"]], f"{row['id']} has the heading badges {page.badges[key]}")
        check_proof(row, page, holders[0])
        check_marks(row, page, holders[0])

    internal = {r["id"]: split_candidates(project, r)[0] for r in items.values()}
    inspected = Counter((slug(d), r["slug"]) for r in items.values() for d in r["inspected_source_dependencies"])
    candidate = Counter((slug(d), items[k]["slug"]) for k, targets in internal.items() for d in targets)
    colours, shown = fill_colours(project["root"]), 0
    require(len(set(colours.values())) == len(STATES), "two review states share a graph colour")
    for name, expected in (("dep_graph_document.html", inspected), ("dep_graph_candidates.html", candidate)):
        require(name in pages, f"the site has no {name}")
        edges, nodes = read_graph(texts[name])
        require(edges == expected, f"{name} does not match the inventory")
        require(nodes.keys() == {n for edge in expected for n in edge}, f"{name} has other nodes than its edges join")
        for key, colour in nodes.items():
            row = slugs[key]
            require(colour == colours[row["state"]], f"{name} colours {row['id']} as another state than {row['state']}")
            require(pages[name].ids[key] == 1, f"{name} has no single panel for {row['id']}")
            check_item(project, row, pages[name], name, panel=True)
            require(not pages[name].marks[key], f"{name} shows a formalized mark for {row['id']}")
        shown += len(nodes)

    for name, text in texts.items():
        text = re.sub(r"<pre.*?</pre>", "", text, flags=re.S)
        unknown = set(re.findall(r"\\begin\{([^}]*)\}", text)) - MATHJAX
        require(not unknown, f"{name} gives MathJax unknown environments: {sorted(unknown)}")

    expected = [n for r in items.values() for n in r["declarations"]]
    require(sorted(declarations_file.read_text().split()) == sorted(expected), "lean_decls differs from the inventory")

    checked = 0
    for name, page in pages.items():
        for link in page.links:
            target, _, fragment = link.partition("#")
            if re.match(r"[a-z][a-z0-9+.-]*:", target) or target.startswith("//"):
                continue
            checked += 1
            destination = target or name
            require((web / destination).is_file(), f"{name} links to missing page {target}")
            if fragment:
                require(destination in pages and pages[destination].ids[fragment], f"{name} links to missing anchor {link}")
    tally = Counter(r["state"] for r in items.values())
    linked = sum(bool(lean_url(project, n)) for n in set(expected))
    return [f"each of {len(items)} source items appears in one chapter, with the generator's review state in its own "
            "heading and text",
            "review states: " + ", ".join(f"{tally[s]} {STATES[s].lower()}" for s in STATES),
            f"each item links to its own thesis spans and Lean declarations by name and address, and to nothing else outside "
            f"the site, {linked} of {len(set(expected))} declaration names with a link",
            f"{sum(r['leanok'] for r in items.values())} items show a formalized mark, on the statement and on any proof, and "
            "no other item shows one",
            f"dependency graph: {sum(inspected.values())} inspected edges, equal to the inventory",
            f"candidate page: {sum(candidate.values())} uninspected references between items, equal to the inventory",
            f"{shown} nodes on the two graph pages have the colour and panel of their own state",
            f"{checked} links inside the site resolve to a page and anchor. External links were not requested"]


# Building

def run(command, seconds, **options):
    try:
        return subprocess.run(command, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=seconds, **options)
    except subprocess.TimeoutExpired:
        raise Problem(f"{command[0]} exceeded {seconds} seconds") from None


def network_isolation():
    """The prefix that cuts off the network, where the system lets an ordinary user do so."""
    prefix = ["unshare", "--map-root-user", "--net"]
    try:
        allowed = subprocess.run([*prefix, "true"], capture_output=True, timeout=10).returncode == 0
    except (OSError, subprocess.TimeoutExpired):
        allowed = False
    return prefix if allowed else []


def install(source, target):
    """Replace a directory by renaming, so that a failed copy leaves the old one in place."""
    new, old = target.with_name(target.name + ".new"), target.with_name(target.name + ".old")
    for leftover in (new, old):
        shutil.rmtree(leftover, ignore_errors=True)
    shutil.copytree(source, new)
    if target.exists():
        target.rename(old)
    try:
        new.rename(target)
    except OSError:
        if old.exists():
            old.rename(target)
        raise
    shutil.rmtree(old, ignore_errors=True)


def build(root, project, pdf):
    """Run leanblueprint in a staging repository whose root holds a copy of the lakefile."""
    output, before = root / "blueprint", inputs(root)
    destinations = (check_destinations(root, project) if not project["audit_problems"] else
                    ["not checked: the Lean audit is out of date, so declarations carry no links"])
    with tempfile.TemporaryDirectory(prefix="blueprint-") as directory:
        stage, venv, home = Path(directory) / "repository", Path(directory) / "venv", Path(directory) / "home"
        home.mkdir()
        (stage / "blueprint").mkdir(parents=True)
        shutil.copy(root / "lean/lakefile.toml", stage)
        shutil.copytree(output / "src", stage / "blueprint/src", ignore=shutil.ignore_patterns("__pycache__", "*.paux"))
        # Fetch wheels that match the lock. No package code runs in this step.
        for command in (["uv", "venv", "--quiet", "--python", PYTHON, str(venv)],
                        ["uv", "pip", "install", "--quiet", "--python", str(venv / "bin/python"), "--require-hashes",
                         "--only-binary", ":all:", "-r", str(root / LOCK)]):
            result = run(command, FETCH_SECONDS)
            require(result.returncode == 0, f"{' '.join(command[:3])} failed:\n{result.stdout[-3000:]}")
        # Run the packages with none of the caller's environment.
        environment = dict(PATH=f"{venv / 'bin'}:/usr/local/bin:/usr/bin:/bin", HOME=str(home), LANG="C.UTF-8",
                           SOURCE_DATE_EPOCH="0", FORCE_SOURCE_DATE="1", PYTHONHASHSEED="0",
                           max_print_line="10000")  # TeX would otherwise wrap the messages read below
        require(run(["git", "init", "--quiet", str(stage)], 60, env=environment).returncode == 0, "git init failed")
        isolation, lines, pages = network_isolation(), [], None
        for task in ["pdf"] * pdf + ["web"]:
            result = run([*isolation, str(venv / "bin/leanblueprint"), task], BUILD_SECONDS, cwd=stage, env=environment)
            if result.returncode:
                sys.stderr.write(result.stdout[-6000:])
                raise Problem(f"leanblueprint {task} failed")
            if task == "web":
                # plasTeX probes for a localized \\<kind>name macro for each theorem kind.
                benign = re.compile(r"unrecognized command/environment: (" + "|".join(NAMES) + r")name$")
                problems = [line for line in result.stdout.splitlines()
                            if re.search(r"ERROR|WARNING", line) and not benign.search(line.strip())]
                require(not problems, "plasTeX reported:\n" + "\n".join(problems[:20]))
            else:
                log = (stage / "blueprint/print/print.log").read_text(errors="replace")
                problems = re.findall(r"^(?:LaTeX Warning: (?:Reference|Label).*|Missing character.*)$", log, re.M)
                require(not problems, "LaTeX reported:\n" + "\n".join(problems[:20]))
                written = re.search(r"Output written on .*?\((\d+) pages?", log)
                require(written, "the LaTeX log reports no output")
                pages = int(written[1])
        lines = verify_site(project, stage / "blueprint/web", stage / "blueprint/lean_decls")
        lines += [line.removeprefix("ok: ") for line in destinations]
        if pdf:
            lines.append(f"PDF: {pages} pages, no undefined references or missing characters in the LaTeX log")
        require(inputs(root) == before, "an input changed during the build")

        def version(*command):
            return run(list(command), 60, env=environment).stdout.splitlines()[0]
        install(stage / "blueprint/web", output / "web")
        if pdf:
            install(stage / "blueprint/print", output / "print")
        elif (output / "print").exists():
            # An older PDF could show other review states than the new pages.
            shutil.rmtree(output / "print")
            print("removed blueprint/print, whose PDF came from an earlier build")
        manifest = dict(
            comment="Written by tools/build_blueprint.py --build. Do not edit.", inputs=before,
            environment=dict(python=version(str(venv / "bin/python"), "--version"), uv=version("uv", "--version")
                             if shutil.which("uv", path=environment["PATH"]) else run(["uv", "--version"], 60).stdout.strip(),
                             xelatex=version("xelatex", "--version") if pdf else None,
                             network="disabled" if isolation else "available"),
            checks=lines, outputs=outputs(root))
    (root / MANIFEST).write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")
    (root / VERIFICATION).write_text(verification_markdown(manifest))
    return lines


# The build record

def inputs(root):
    paths = [p for p in (root / "blueprint/src").rglob("*")
             if p.is_file() and "__pycache__" not in p.parts and p.suffix != ".paux"]
    return {str(p.relative_to(root)): sha(p.read_bytes()) for p in sorted([*paths, *(root / t for t in TOOLS)])}


def outputs(root):
    """Digests of the built site and PDF. Git ignores both, so either can be absent."""
    web, pdf = root / "blueprint/web", root / "blueprint/print/print.pdf"
    files = sorted(p for p in web.rglob("*") if p.is_file())
    listing = "".join(f"{sha(p.read_bytes())}  {p.relative_to(web)}\n" for p in files)
    return dict(web=dict(files=len(files), sha256=sha(listing)) if files else None,
                pdf=sha(pdf.read_bytes()) if pdf.is_file() else None)


def verification_markdown(manifest):
    environment, built = manifest["environment"], manifest["outputs"]
    tools = ", ".join(x for x in (environment["python"], environment["uv"], environment["xelatex"]) if x)
    return "\n".join([
        "# Blueprint build verification", "",
        "<!-- Generated from manifest.json by tools/build_blueprint.py --build. -->", "",
        f"[manifest.json](manifest.json) holds the SHA-256 of {len(manifest['inputs'])} inputs: the blueprint sources, the "
        "generator, the hashed Python lock and the lakefile. `tools/build_blueprint.py --check` compares them with the "
        "working tree.", "",
        f"Tools: {tools}. The Python packages came from [requirements.txt](requirements.txt) with their hashes checked. "
        "The system supplied Python and TeX, which are recorded and not pinned.", "",
        "The package code ran with a fresh home directory, none of the caller's environment variables and a time limit. "
        + ("It had no network access. " if environment["network"] == "disabled" else
           "This system does not let an ordinary user disable the network, so network access was available to it. ")
        + "It could read files that the user can read.", "",
        "The build compared the generated pages with the inventory:", "", *(f"- {line}" for line in manifest["checks"]), "",
        f"Outputs: {built['web']['files']} site files with combined SHA-256 `{built['web']['sha256']}`. "
        + (f"PDF SHA-256 `{built['pdf']}`." if built["pdf"] else "The PDF was not built in this run."), "",
        "This build did not run Lean. [lean-audit.json](lean-audit.json) records the separate Lean run, and the generator "
        "checked its input digests. An approval or a question is shown as the ledgers and DECISIONS.md record it. The build "
        "does not judge the mathematics.", ""])


def check_manifest(root):
    """Compare the build record with the working tree. Returns lines to print."""
    path = root / MANIFEST
    rebuild = "Run tools/build_blueprint.py --build --pdf"
    require(path.is_file(), f"{MANIFEST} is missing. {rebuild}")
    manifest, current = json.loads(path.read_text()), inputs(root)
    changed = sorted(p for p in current.keys() | manifest["inputs"].keys() if current.get(p) != manifest["inputs"].get(p))
    require(not changed, f"the build record describes other versions of {', '.join(changed[:5])}. {rebuild}")
    require((root / VERIFICATION).is_file() and (root / VERIFICATION).read_text() == verification_markdown(manifest),
            f"{VERIFICATION} differs from {MANIFEST}")
    lines, built = [f"ok: the build record matches {len(current)} inputs"], outputs(root)
    for name in ("web", "pdf"):
        if built[name] is None:
            lines.append(f"not checked: no local {name} output")
        else:
            require(built[name] == manifest["outputs"][name], f"the local {name} output differs from the build record. {rebuild}")
            lines.append(f"ok: the local {name} output matches the build record")
    return lines


def check_release(root, project):
    """Check the linked files locally, then resolve their exact commits in the public repository."""
    library = project["audit"]["library_revision"]
    require(library, "the audited Lean sources are not committed, so the pages have no Lean links")
    lines = check_destinations(root, project)
    repo = REPOSITORY.removeprefix("https://github.com/").removesuffix("/blob")
    for revision in dict.fromkeys((SOURCE_REVISION, library)):
        url = f"https://api.github.com/repos/{repo}/git/commits/{revision}"
        request = Request(url, headers={"Accept": "application/vnd.github+json", "User-Agent": "thesis-blueprint"})
        try:
            with urlopen(request, timeout=30) as response:
                commit = json.load(response)
        except (OSError, ValueError) as exc:
            raise Problem(f"cannot resolve {revision} in {repo}: {exc}") from exc
        require(isinstance(commit, dict) and commit.get("sha") == revision,
                f"GitHub did not return the linked commit {revision} from {repo}")
        lines.append(f"ok: {repo} serves the linked commit {revision}")
    return lines
