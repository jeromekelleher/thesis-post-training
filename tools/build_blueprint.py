"""Generate the blueprint chapters, coverage report and draft errata, and build the site.

    uv run tools/build_blueprint.py            regenerate the committed files
    uv run tools/build_blueprint.py --check    fail if a committed file, a pin or the build record is stale
    uv run tools/build_blueprint.py --build    regenerate, then build and verify the website
    uv run tools/build_blueprint.py --build --pdf    also build the PDF
    uv run tools/build_blueprint.py --release  check that the linked revisions are on GitHub
"""
import argparse
import hashlib
import json
import re
import sys
from collections import Counter
from pathlib import Path

from audit_blueprint import RECORD, audit_problems
from blueprint_lean import Problem, lean_library, require, sha
from extract_inventory import CUSTOM, DEPENDENCIES, FORMAL, SOURCE_HASHES, SOURCE_REVISION
from pin_approvals import PILOT, PINS, check_pins, git

ROOT = Path(__file__).resolve().parents[1]
REPOSITORY = "https://github.com/jeromekelleher/thesis-post-training/blob"
CHAPTERS = {3: "Interpart Restricted Compositions", 4: "Generating Interpart Restricted Compositions",
            5: "Generating All Partitions"}
STATES = {
    "accepted": "Accepted", "unreviewed": "Unreviewed", "partial": "Partial",
    "bounded": "Bounded", "indexed": "Still indexed",
}
MEANINGS = {
    "accepted": "The author approved the reading. Every linked Lean statement elaborates to what it did at the approved revision. No question on the item awaits the author.",
    "unreviewed": "Lean declarations are linked. No current author approval covers the reading.",
    "partial": "The approval, the review or the Lean coverage extends to part of the item. The item says which.",
    "bounded": "A finite evaluation over a stated range. No general proof is claimed.",
    "indexed": "The source item is in the inventory with no Lean declaration linked.",
}
REVIEWS = "blueprint/reviews.json"
# What an approval is compared on, from strongest to weakest.
ELABORATED, SOURCE, INFORMAL = "elaborated statements", "Lean source text", "informal reading"
# (inventory status, effective review) pairs. An unknown pair stops the build.
CLASSIFY = {
    ("formalized", "approved"): "accepted", ("formalized", "unreviewed"): "unreviewed",
    ("formalized", "partial"): "partial", ("partial", "approved"): "partial",
    ("partial", "unreviewed"): "partial", ("partial", "partial"): "partial",
    ("finite check", None): "bounded", ("indexed", None): "indexed",
}
ENVIRONMENT = {
    "Definition": "definition", "Lemma": "lemma", "Theorem": "theorem", "Corollary": "corollary",
    "lineFrequencyLemma": "lemma", "twoLineFrequencyLemma": "lemma", "totalReadsTheorem": "theorem",
    "totalWritesTheorem": "theorem", "Algorithm": "algorithm", "TableRow": "tablerow",
    "WorkedExample": "workedexample", "Prose": "prose", "Equation": "sourceequation",
}
NAMES = {
    "definition": "Definition", "lemma": "Lemma", "theorem": "Theorem", "corollary": "Corollary",
    "algorithm": "Algorithm", "tablerow": "Table row", "workedexample": "Worked example",
    "prose": "Prose claim", "sourceequation": "Equation claim",
}
PROVED = {"lemma", "theorem", "corollary"}
UNICODE = {
    "σ": r"$\sigma$", "γ": r"$\gamma$", "≤": r"$\leq$", "≥": r"$\geq$", "−": "$-$", "×": r"$\times$",
    "∀": r"$\forall$", "∈": r"$\in$", "∑": r"$\sum$", "→": r"$\to$", "⌊": r"$\lfloor$", "ℤ": r"$\mathbb{Z}$",
    "⌋": r"$\rfloor$", "⌈": r"$\lceil$", "⌉": r"$\rceil$", "…": r"\ldots{}", "–": "--", "—": "---",
    "“": "``", "”": "''", "’": "'", "‘": "`", "′": r"$'$", "ö": r"\"o",
}
ESCAPES = {"\\": r"\textbackslash{}", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}",
           **{c: "\\" + c for c in "{}$&#_%"}}
REFERENCE = re.compile(r"\\([A-Za-z]*Ref|ref|eqref)\{([^}]+)\}")


# Inputs

def slug(key):
    """A label that survives LaTeX, CSS selectors and Graphviz. Inventory IDs use =, +, ' and /."""
    text = key.replace("=", "-eq-").replace("+", "-plus-").replace("'", "-prime")
    return re.sub(r"[^A-Za-z0-9_-]", "-", text)


def inside(root, path):
    """Resolve a path named in a JSON input. It has to stay in the repository."""
    full = (root / path).resolve()
    require(full.is_relative_to(root.resolve()), f"{path} is outside the repository")
    require(full.is_file(), f"{path} is missing")
    return full


def markdown_tables(text):
    """Read every Markdown table as a list of rows keyed by column heading."""
    rows, header = [], None
    for line in text.splitlines():
        if not line.lstrip().startswith("|"):
            header = None
            continue
        cells = [c.strip().replace(r"\|", "|") for c in re.split(r"(?<!\\)\|", line.strip()[1:].removesuffix("|"))]
        if header is None:
            header = cells
        elif not all(re.fullmatch(r":?-+:?", c) for c in cells):
            require(len(cells) == len(header), f"malformed table row: {line}")
            rows.append(dict(zip(header, cells)))
    return rows


def plan_candidates(text):
    """Return the introduction and the numbered candidates of the PLAN.md errata section."""
    match = re.search(r"^### Candidate errata[^\n]*\n(.*?)(?=^#{1,3} )", text, re.M | re.S)
    require(match, "PLAN.md has no 'Candidate errata' section")
    intro, *parts = re.split(r"^(\d+)\. ", match[1], flags=re.M)
    items = {int(n): re.sub(r"\s*\n\s*", " ", body).strip() for n, body in zip(parts[::2], parts[1::2])}
    require(items, "the PLAN.md errata section has no numbered items")
    require(len(items) == len(parts) // 2, "the PLAN.md errata section repeats an item number")
    return " ".join(intro.split()), items


def thesis_environments(root):
    """Scan the thesis for statement environments without using the extractor or its outliner.

    The names and label patterns come from thesis/definitions.tex. Returns the kind, last line and
    label of each environment, keyed by file and first line.
    """
    definitions = (root / "thesis/definitions.tex").read_text()
    labels = {name: None for name in re.findall(r"^\\newtheorem\{(\w+)\}", definitions, re.M)}
    labels["algorithm"] = None
    for match in re.finditer(r"^\\newenvironment\{(\w+)\}\[\d\](\[[^\n]*\])?\n\{\\begin\{(\w+)\}\\label\{([^}]*)\}",
                             definitions, re.M):
        if match[3] in labels:
            labels[match[1]] = (match[4], bool(match[2]))
    found = {}
    for stem in ("irc", "girc", "gap"):
        path = f"thesis/{stem}/{stem}.tex"
        lines = (root / path).read_text().splitlines()
        for number, line in enumerate(lines, 1):
            match = re.match(r"\s*\\begin\{(" + "|".join(labels) + r")\}", line)
            if not match:
                continue
            name = match[1]
            end = next(i for i in range(number, len(lines) + 1) if rf"\end{{{name}}}" in lines[i - 1])
            text = "\n".join(lines[number-1:end])
            if labels[name]:
                template, optional = labels[name]
                arguments, position = [], text.index("}") + 1
                if optional:
                    has = text[position:].lstrip().startswith("[")
                    group, position = read_group(text, position, "[", "]") if has else (None, position)
                    arguments.append(group)
                while len(arguments) < max(map(int, re.findall(r"#(\d)", template))):
                    group, position = read_group(text, position)
                    arguments.append(group)
                label = re.sub(r"#(\d)", lambda m: arguments[int(m[1]) - 1], template)
            else:
                label = next(iter(re.findall(r"\\label\{([^}]*)\}", text)), None)
            found[path, number] = (name, end, label)
    return found


def check_environments(root, items):
    """Compare the independent scan with the inventory. Returns the environments found."""
    environments = thesis_environments(root)
    places = {(r["file"], r["lines"][0]): r for r in items.values()}
    missing = sorted(environments.keys() - places.keys())
    require(not missing, f"thesis statements absent from the inventory: {missing}")
    for place, (name, end, label) in environments.items():
        row = places[place]
        require((row["kind"].lower(), row["lines"][1]) == (name.lower(), end),
                f"{row['id']} is a {row['kind']} ending at line {row['lines'][1]} in the inventory and a {name} ending at "
                f"line {end} in {place[0]}")
        # One definition has no label in the thesis, so the inventory names it.
        require(label is None or label == row["id"], f"{row['id']} has the label {label} in {place[0]}")
    statements = {p for p, r in places.items() if r["kind"] not in ("TableRow", "WorkedExample", "Prose", "Equation")}
    require(statements == environments.keys(), f"inventory statements absent from the scan: {statements - environments.keys()}")
    return environments


def load_evaluations(root, items):
    """Read the finite evaluations and check that each one supports the range it claims."""
    found = {}
    for path in sorted({r["bounded_evaluation"]["records"] for r in items.values() if "bounded_evaluation" in r}):
        for line in inside(root, path).read_text().splitlines():
            record = json.loads(line)
            place = path, record["family"]
            require(place not in found, f"{path} repeats the evaluation of {record['family']}")
            require(record["family"] in items, f"{path} names an unknown source ID {record['family']}")
            found[place] = record
    for key, row in items.items():
        evidence = row.get("bounded_evaluation")
        require(evidence or row["status"] != "finite check", f"{key} is a finite check with no bounded evaluation")
        if not evidence:
            continue
        record = found.get((evidence["records"], key))
        require(record and (record["first_n"], record["last_n"]) == (evidence["first_n"], evidence["last_n"]),
                f"{key} states an evaluation range that its record does not support")
        counts = record["counts"]
        require(record["kind"] == "bounded evaluation" and record["source_revision"] == SOURCE_REVISION
                and not {"error", "failure", "failures", "rejection"} & record.keys()
                and record.get("outcome", "equal") == "equal",
                f"the evaluation record of {key} does not report a successful check of the pinned source")
        require(len(counts) == record["last_n"] - record["first_n"] + 1
                and all(type(c) is int and c >= 0 for c in counts),
                f"the evaluation record of {key} does not give one count for every n in its range")
    return found


def expected_index(key, ledgers, pilot, evaluations):
    """Derive an index row's review fields from the ledgers and the extractor tables."""
    listed = {stem: ledger.get("author_review", {}).get("approved_targets", []) for stem, ledger in ledgers.items()}
    approved = any(key in targets for targets in listed.values()) or (
        key in pilot and pilot[key]["review"].startswith("Author approved"))
    pending = any(key in ledger["targets"] and key not in listed[stem] for stem, ledger in ledgers.items())
    coverage = None
    for target in [ledger["targets"].get(key, {}) for ledger in ledgers.values()] + [pilot.get(key, {})]:
        coverage = target.get("coverage", coverage)
    if any(key in ledger.get("completed_targets", []) for ledger in ledgers.values()):
        coverage = None
    status = "partial" if coverage else "formalized" if key in FORMAL else "indexed"
    if status == "indexed" and any(family == key for _, family in evaluations):
        status = "finite check"
    review = None
    if key in FORMAL:
        review = "partially approved" if approved and pending else "author approved" if approved else "unreviewed"
    return dict(status=status, statement_review=review, coverage=coverage, declarations=FORMAL.get(key, []),
                inspected_source_dependencies=DEPENDENCIES.get(key, []))


def compare_compiled(pin, audit):
    """Compare what the approved statements elaborated to with the audited library.

    Returns (names that changed, the reason why no comparison is possible).
    """
    if "compiled" not in pin:
        return [], f"No compiled build of revision {pin['lean_revision'][:7]} has been recorded for it"
    if audit is None:
        return [], "The present statements need a new run of tools/audit_blueprint.py"
    from package_extension import FILES, exact_extension
    previous = pin["compiled"]["inputs"]
    allowed = FILES if exact_extension(previous, audit["inputs"]) else {}
    if other := sorted(p for p, digest in previous.items() if p not in allowed and audit["inputs"].get(p) != digest):
        return [], f"The compiled evidence was made with another version of {', '.join(other)}"
    return [n for n, digest in pin["compiled"]["meanings"].items()
            if audit["declarations"].get(n, {}).get("meaning") != digest], None


def check_approval(pin, declarations, reading, coverage, decision, audit):
    """Compare what the author approved with the present text.

    Returns the level, the scope of the comparison, the reasons for any limit, and the names that
    the approval covers. "full" and "limited" approvals keep the reading approved. A "lapsed"
    approval counts for nothing. `audit` is None unless it describes the present sources.
    """
    def lapsed(reason):
        return dict(level="lapsed", scope=None, reasons=[reason], covered=set())
    if pin is None:
        return lapsed(f"The ledger lists an approval that {PINS} does not pin to a text.")
    if pin["outcome"] != "approved" or pin.get("decision_sha256") != (sha(decision) if decision else None):
        return lapsed("The recorded decision has changed since it was pinned.")
    if sha(reading) != pin["reading_sha256"]:
        return lapsed("The reading has changed since the approval.")
    pinned = {**pin.get("statements", {}), **pin.get("definitions", {})}
    changed = [n for n, digest in pinned.items() if declarations.get(n, {}).get("digest") != digest]
    if changed:
        return lapsed(f"Lean text has changed since the approval: {', '.join(changed)}.")
    reasons, scope = [], ELABORATED
    if pin["covers"] == "reading":
        scope = INFORMAL
        reasons.append("The ledger limits this approval to the informal reading and records no approval of the Lean statements.")
    else:
        changed, obstacle = compare_compiled(pin, audit)
        if changed:
            return lapsed(f"The text is the same, but Lean elaborates it differently since the approval: {', '.join(changed)}.")
        if obstacle:
            scope = SOURCE
            reasons.append(f"The approval is tied to the Lean source text only. {obstacle}.")
    if coverage != pin["coverage"]:
        reasons.append("The coverage note was changed after the approval.")
    return dict(level="limited" if reasons else "full", scope=scope, reasons=reasons, covered=set(pinned))


def load(root):
    """Read and cross-check every input."""
    def read(path):
        return json.loads(inside(root, path).read_text())

    inventory = read("inventory/chapters.json")
    items = {row["id"]: row for row in inventory["items"]}
    require(len(items) == len(inventory["items"]), "the inventory repeats a source ID")
    require(len({slug(k) for k in items}) == len(items), "two source IDs share a blueprint label")
    require(inventory["source_revision"] == SOURCE_REVISION, "the inventory pins another thesis revision")
    for path, expected in SOURCE_HASHES.items():
        require(sha((root / path).read_bytes()) == expected, f"{path} differs from the pinned thesis revision")
    sources = {p: (root / p).read_text().splitlines() for p in SOURCE_HASHES}

    ledgers = {}
    for path in sorted((root / "inventory").glob("*.json")):
        data = json.loads(path.read_text())
        if path.name != "chapters.json" and "targets" in data:
            ledgers[path.stem] = data
    results = read("inventory/results.json")
    pilot = {row["id"]: row for row in results["results"]}
    declarations, modules, _ = lean_library(
        lambda p: (root / p).read_text() if (root / p).is_file() else None)
    pins = {}
    for pin in read(PINS)["approvals"]:
        require((pin["batch"], pin["target"]) not in pins, f"{PINS} repeats {pin['batch']} {pin['target']}")
        pins[pin["batch"], pin["target"]] = pin
    audit = read(RECORD) if (root / RECORD).is_file() else None
    problems = audit_problems(audit, root)

    readings, used = {key: [] for key in items}, set()

    def add(batch, key, listed, reading, origin, coverage, decision=None):
        approval = None
        if listed:
            used.add((batch, key))
            approval = check_approval(pins.get((batch, key)), declarations, reading, coverage, decision,
                                      None if problems else audit)
        readings[key].append(dict(batch=batch, reading=reading, origin=origin, coverage=coverage, approval=approval,
                                  approved=bool(approval) and approval["level"] != "lapsed"))
    for key, row in pilot.items():
        require(key in items, f"results.json names an unknown source ID {key}")
        add(PILOT, key, row["review"].startswith("Author approved"), row["statement"], None, row.get("coverage"),
            row["review"])
    for stem, ledger in ledgers.items():
        approved = ledger.get("author_review", {}).get("approved_targets", [])
        for key in approved:
            require(key in ledger["targets"], f"{stem}.json approves {key}, which is not one of its targets")
        for key, target in ledger["targets"].items():
            require(key in items, f"{stem}.json names an unknown source ID {key}")
            add(stem, key, key in approved, target["reading"], target.get("proof_origin"), target.get("coverage"))

    evaluations = load_evaluations(root, items)
    records = {}
    for path in sorted((root / "datasets").glob("*/tasks.jsonl")) + sorted((root / "datasets").glob("*/pilot.jsonl")):
        for line in path.read_text().splitlines():
            record = json.loads(line)
            require(record["family"] in items, f"{path.relative_to(root)} names an unknown source ID {record['family']}")
            records.setdefault(record["family"], []).append((str(path.relative_to(root)), record["id"]))

    for key, row in items.items():
        row.setdefault("inspected_source_dependencies", [])
        for field, expected in expected_index(key, ledgers, pilot, evaluations).items():
            require(row.get(field) == expected,
                    f"{key} has {field} {row.get(field)!r} in chapters.json and {expected!r} in the batch ledgers and "
                    "extractor tables. Regenerate the index with tools/extract_inventory.py.")
        require(row["status"] != "partial" or row["coverage"], f"{key} is partial with no coverage text")
        row["slug"], row["environment"] = slug(key), ENVIRONMENT[row["kind"]]
        row["readings"], row["records"] = readings[key], records.get(key, [])
        for name in row["declarations"]:
            require(name in declarations, f"{key} links {name}, which no built Lean module declares")
            require(not declarations[name]["private"], f"{key} links the private declaration {name}")
        for target in row["inspected_source_dependencies"]:
            require(target in items, f"{key} depends on unknown source ID {target}")

    done, active = set(), []

    def visit(key):
        require(key not in active, "inspected dependencies form a cycle: " + " -> ".join(active + [key]))
        if key not in done:
            active.append(key)
            for target in items[key]["inspected_source_dependencies"]:
                visit(target)
            active.pop()
            done.add(key)
    for key in items:
        visit(key)

    plan = (root / "PLAN.md").read_text()
    intro, candidates = plan_candidates(plan)
    project = dict(
        root=root, items=items, sources=sources, ledgers=ledgers, declarations=declarations, modules=modules,
        environments=check_environments(root, items), plan=plan, plan_intro=intro, candidates=candidates,
        rows=markdown_tables((root / "DECISIONS.md").read_text()), annotations=read("errata/annotations.json"),
        results=results, pins=pins, audit=audit, audit_problems=problems,
        evaluations=evaluations, unused_pins=sorted(pins.keys() - used))
    if not project["audit_problems"]:
        compared = audit["bounded_comparison"]
        require((compared["rows"], compared["totals"]) ==
                (len(evaluations), sum(r["last_n"] - r["first_n"] + 1 for r in evaluations.values())),
                f"{RECORD} compared other finite totals than the evaluation records hold")
    project["questions"] = collect_questions(project)
    project["errata"] = collect_errata(project)
    for row in items.values():
        classify(project, row)
    return project


def classify(project, row):
    """Set the review state, the reasons for it, and whether the item may carry \\leanok."""
    key = row["id"]
    row["questions"] = [q for q in project["questions"]["open"] if key in q["items"]]
    # Closing a question is not a decision. Until a ledger holds one, the question still counts.
    row["unsettled"] = [q for q in project["questions"]["closed"] if key in q["items"] and not q["settled"]]
    row["errata"] = [e for e in project["errata"] if key in e["items"]]
    blocking = [q for q in row["questions"] + row["unsettled"] if key not in q["outside_approval"]]
    current = [r for r in row["readings"] if r["approved"]]
    covered = set().union(*(r["approval"]["covered"] for r in current))
    row["uncovered"] = [n for n in row["declarations"] if n not in covered]
    review = None
    if row["declarations"]:
        full = current and all(r["approved"] and r["approval"]["level"] == "full" for r in row["readings"])
        review = "unreviewed" if not current else "approved" if full and not row["uncovered"] and not blocking else "partial"
    pair = row["status"], review
    require(pair in CLASSIFY, f"{key} has an unknown inventory state {pair}")
    row["state"] = CLASSIFY[pair]

    withheld = []
    if row["declarations"]:
        if project["audit_problems"]:
            withheld.append("the Lean audit record does not describe the present sources")
        else:
            audited = project["audit"]["declarations"]
            allowed = set(project["audit"]["allowed_axioms"])
            for name in row["declarations"]:
                require(name in audited, f"{RECORD} does not contain {name}")
                require(set(audited[name]["axioms"]) <= allowed, f"{name} uses a disallowed axiom")
                require(audited[name]["line"] == project["declarations"][name]["line"],
                        f"{RECORD} places {name} at line {audited[name]['line']}, not {project['declarations'][name]['line']}")
            if row["environment"] != "definition" and all(audited[n]["kind"] != "theorem" for n in row["declarations"]):
                withheld.append("no linked declaration is a theorem")
        if any(e["level"][key] == "statement" and e["status"] == "proposed" for e in row["errata"]):
            withheld.append("no author decision settles a proposed correction to the printed statement")
    row["withheld"] = withheld
    row["leanok"] = row["state"] == "accepted" and not withheld


# Questions and draft errata

OUTCOMES = {  # The author's own verb in the quoted ledger text decides the outcome.
    "approved": re.compile(r"\bauthor (?:has )?(?:approved|confirmed)\b", re.I),
    "requested": re.compile(r"\bauthor (?:has )?requested\b", re.I),
    "rejected": re.compile(r"\bauthor (?:has )?(?:rejected|declined)\b", re.I),
}


def follow(value, path):
    for key in path:
        if isinstance(value, list):
            value = next((row for row in value if row.get("id") == key), None)
        else:
            value = value.get(key) if isinstance(value, dict) else None
    return value


def locate(project, entry):
    """Check the thesis lines and source IDs that an annotation gives."""
    places = []
    for place in entry.get("locations", []):
        first, last = place["lines"]
        require(place["file"] in project["sources"], f"annotation names unknown thesis file {place['file']}")
        text = "\n".join(project["sources"][place["file"]][first-1:last])
        require(place["contains"] in text, f"{place['file']}:{first}-{last} does not contain {place['contains']!r}")
        places.append(dict(file=place["file"], lines=[first, last], text=text))
    for key in entry.get("items", []):
        require(key in project["items"], f"annotation names unknown source ID {key}")
    return dict(locations=places, items=list(entry.get("items", [])))


def cited_decision(project, note, name):
    """The author decision that an annotation quotes from a ledger, with its outcome, or None."""
    decision = note.get("decision")
    if decision is None:
        return None
    value = follow(json.loads(inside(project["root"], decision["file"]).read_text()), decision["path"])
    require(decision["file"].startswith("inventory/"), f"the decision quoted for {name} is not in a ledger")
    require(value == decision["text"], f"{decision['file']} no longer contains the decision quoted for {name}")
    outcomes = [outcome for outcome, pattern in OUTCOMES.items() if pattern.search(value)]
    require(len(outcomes) == 1, f"the decision quoted for {name} has no single outcome: {outcomes}")
    return dict(decision, outcome=outcomes[0])


def collect_questions(project):
    """Attach the questions of DECISIONS.md to source items.

    A row names its items in two ways. Any source ID in backticks in the row counts. The
    `open_questions` table of errata/annotations.json adds items and thesis lines, keyed by the
    text of the Source cell. A question is closed when its row says `resolved` or is gone and the
    table still lists it. It is settled when the table also cites an approving ledger decision.
    """
    notes, rows = project["annotations"]["open_questions"], {}
    for row in [*project["rows"], *({"Source": s, "Status": "removed"} for s in notes
                                    if all(s != r.get("Source") for r in project["rows"]))]:
        source = row.get("Source")
        require(source, "a DECISIONS.md row has no Source cell")
        require(source not in rows, f"DECISIONS.md repeats the source {source}")
        status = (row.get("Status") or "open").lower()
        require(status in ("open", "resolved") or (status == "removed" and source in notes),
                f"DECISIONS.md gives {source} the unknown status {status}")
        note = notes.get(source, {})
        decision = cited_decision(project, note, source)
        question = dict(row=row, source=source, status=status, outside_approval=note.get("outside_approval", {}),
                        decision=decision, settled=decision is not None and decision["outcome"] == "approved",
                        **locate(project, note))
        for key in re.findall(r"`([^`]+)`", " ".join(row.values())):
            if key in project["items"] and key not in question["items"]:
                question["items"].append(key)
        for key, reason in question["outside_approval"].items():
            require(key in question["items"] and reason, f"{source} exempts {key} without naming it or giving a reason")
        rows[source] = question
    return dict(open=[q for q in rows.values() if q["status"] == "open"],
                closed=[q for q in rows.values() if q["status"] != "open"])


def passage(text, bounds, where):
    """The part of a text between two markers, each of which has to occur once."""
    start = text.find(bounds["from"])
    end = text.find(bounds["to"], start)
    require(start >= 0 and end >= 0 and text.count(bounds["from"]) == 1, f"{where} does not contain the marked passage once")
    return text[start:end + len(bounds["to"])]


def level(row, places):
    """Whether an erratum concerns the statement of an item, its proof, or neither."""
    found = {"statement" if p["lines"][0] <= row["lines"][1] else "proof" for p in places
             if p["file"] == row["file"] and p["lines"][1] >= row["lines"][0]
             and p["lines"][0] <= row.get("through_proof", row["lines"][1])}
    return "statement" if "statement" in found else "proof" if found else "elsewhere"


def collect_errata(project):
    """Join the PLAN.md candidates to their thesis lines, decisions and open questions."""
    notes, candidates = project["annotations"], project["candidates"]
    open_sources = {q["source"] for q in project["questions"]["open"]}
    entries, parts = [], {}
    for note in notes["entries"]:
        number = note.get("plan_item")
        if number is not None:
            same = [n for n, t in candidates.items() if note["text"] in t]
            require(number in candidates, f"annotation {note['id']} refers to PLAN.md candidate {number}, which is gone")
            require(number in same, f"PLAN.md candidate {number} no longer contains the text annotated as {note['id']}"
                    + (f". Candidate {same[0]} does" if same else ""))
            source, text = f"PLAN.md candidate {number}", note["text"]
            whole = note.get("part") is None
            require(not whole or text == candidates[number],
                    f"PLAN.md candidate {number} has changed since {note['id']} was annotated")
            parts.setdefault(number, []).append(text)
        elif erased := note.get("erased"):
            # A candidate that left PLAN.md stays on record, with the commit that still held it.
            number, plan = erased["plan_item"], git("show", f"{erased['revision']}:PLAN.md")
            require(plan and note["text"] in plan_candidates(plan)[1].get(number, ""),
                    f"PLAN.md at {erased['revision']} has no candidate {number} with the text of {note['id']}")
            require(all(note["text"] not in t for t in candidates.values()),
                    f"{note['id']} is recorded as erased and is still in PLAN.md")
            source, text, number = f"PLAN.md candidate {number} at commit {erased['revision'][:10]}", note["text"], None
        else:
            source = "PLAN.md, cost model"
            text = passage(" ".join(project["plan"].split()), note["plan_passage"], "PLAN.md")
            require(text == note["text"], f"the PLAN.md passage has changed since {note['id']} was annotated")
        entry = dict(id=note["id"], number=number, part=note.get("part"), kind=note["kind"], source=source, text=text,
                     status="proposed", decision=None, notice=None, rest=None, erased="erased" in note,
                     **locate(project, note))
        if decision := cited_decision(project, note, note["id"]):
            entry.update(status="proposed" if decision["outcome"] == "requested" else decision["outcome"], decision=decision)
        elif any(pattern.search(text) for pattern in OUTCOMES.values()):
            entry["notice"] = ("PLAN.md mentions an author decision. The entry stays proposed until "
                               "errata/annotations.json cites a batch ledger.")
        if question := note.get("open_question"):
            entry.update(question=question, question_open=question in open_sources)
        entries.append(entry)
    for number, text in candidates.items():
        if number not in parts:
            entries.append(dict(id=f"plan-{number}", number=number, part=None, kind="not yet classified",
                                source=f"PLAN.md candidate {number}", text=text, status="proposed",
                                decision=None, rest=None, erased=False, locations=[], items=[],
                                notice="No annotation locates this candidate in the thesis yet."))
    for entry in entries:
        if entry["part"]:
            rest = candidates[entry["number"]]
            for text in parts[entry["number"]]:
                rest = rest.replace(text, " […] ")
            entry["rest"] = re.sub(r"(?: ?\[…\])+", " […]", " ".join(rest.split())).strip()
        affected = [key for key, row in project["items"].items() if level(row, entry["locations"]) != "elsewhere"]
        entry["items"] = list(dict.fromkeys(entry["items"] + affected))
        entry["level"] = {k: level(project["items"][k], entry["locations"]) for k in entry["items"]}
    entries.sort(key=lambda e: (e["number"] is None, e["number"] or 0))
    require(len({e["id"] for e in entries}) == len(entries), "errata IDs repeat")
    return entries


def ledger_decisions(project):
    """Every free-text author decision stored in a ledger."""
    found = []
    for stem, ledger in project["ledgers"].items():
        for key, value in ledger.get("author_review", {}).items():
            if isinstance(value, str) and key not in ("date", "module_sha256", "reviewed_revision"):
                found.append((stem, key.replace("_", " "), value))
        for key, target in ledger["targets"].items():
            if "boundary_decision" in target:
                found.append((stem, f"{key}, boundary", target["boundary_decision"]))
    model = project["results"]["definition_review"]["ruleasc_cost_model"]
    found.append((PILOT, f"RuleAsc cost model, {model['status']}", model["decision"]))
    return sorted(found)


def cell(text):
    return text.replace("|", r"\|").replace("\n", " ")


def span(row):
    first, last = row["lines"]
    return f"{row['file']}:{first}" + (f"–{last}" if last != first else "")


def anchor(first, last):
    return f"#L{first}" + (f"-L{last}" if last != first else "")


def status_label(entry):
    if entry["status"] == "approved":
        return "Approved reading, open question" if entry.get("question_open") else "Approved reading"
    if entry["status"] == "rejected":
        return "Rejected by the author"
    if entry["erased"]:
        return "Erased from PLAN.md with no author decision"
    return "Proposed only, requested by the author" if entry["decision"] else "Proposed only"


def errata_markdown(project):
    entries, questions = project["errata"], project["questions"]
    tally = Counter(e["status"] for e in entries)

    def relink(text):
        return re.sub(r"\]\((?=(?:(?:thesis|lean|inventory|datasets|blueprint|errata)/|(?:DECISIONS|PLAN|LESSONS|README)\.md))", "](../", text)

    def quote(places):
        for place in places:
            yield from ["", f"Printed text, [{span(place)}](../{place['file']}{anchor(*place['lines'])}):",
                        "", "```latex", place["text"], "```"]

    def subjects(keys):
        names = ", ".join(f"`{k}` ({STATES[project['items'][k]['state']].lower()})" for k in keys)
        return ["", f"Source items: {names}."] if keys else []

    out = ["# Draft errata", "",
           "<!-- Generated by tools/build_blueprint.py. Edit the inputs, then regenerate. -->", "",
           "Collected from [PLAN.md](../PLAN.md), the [batch ledgers](../inventory) and "
           "[DECISIONS.md](../DECISIONS.md). Nothing here has been published as a correction.", "",
           "**Approved reading** means a batch ledger records the author's approval. The quoted decision sets its "
           "extent. **Proposed only** means no approval is cited, which includes wording that the author asked for and "
           "has not been recorded as approving. Formalizing a corrected statement in Lean leaves its status as proposed.", "",
           f"Note in PLAN.md: {relink(project['plan_intro'])}", "",
           f"{len(entries)} candidates: {tally['approved']} approved, {tally['proposed']} proposed only"
           + (f", {tally['rejected']} rejected" if tally["rejected"] else "") + ". "
           f"{len(questions['open'])} questions are open in DECISIONS.md.", "",
           "A rejected candidate stays in this list with the decision that rejected it. So does a candidate that was erased "
           "from PLAN.md, with the commit that still held it. An erasure settles nothing by itself.", "",
           "| Candidate | Where | Kind | Status |", "|---|---|---|---|"]
    for e in entries:
        where = "<br>".join(span(p) for p in e["locations"]) or "not located"
        out.append(f"| [{e['id']}](#{e['id']}) | {where} | {e['kind']} | {status_label(e)} |")
    out += ["", "## Candidates"]
    for e in entries:
        out += ["", f'<a id="{e["id"]}"></a>', "", f"### {e['id']}", "",
                f"**{status_label(e)}.** {e['kind'].capitalize()}. From {e['source']}"
                + (f", {e['part']}" if e["part"] else "") + "."]
        out += quote(e["locations"])
        if e["decision"]:
            d = e["decision"]
            out += ["", f"Author decision in [{d['file']}](../{d['file']}), {d['outcome']}: “{d['text']}” {d['scope']}"]
        else:
            out += ["", "Author decision: none recorded."]
        out += ["", "Candidate text in PLAN.md" + (". The decision above covers only what it states:" if e["decision"]
                                                    else ":"), "", "> " + relink(e["text"])]
        if e["rest"]:
            out += ["", "The same PLAN.md candidate also says the following, which belongs to other entries or to none "
                    "and carries no decision here:", "", "> " + relink(e["rest"])]
        if e["notice"]:
            out += ["", e["notice"]]
        if "question" in e:
            out += ["", f"DECISIONS.md still asks about “{e['question']}”." if e["question_open"] else
                    f"The DECISIONS.md question “{e['question']}” is no longer open there. Section “Questions that are "
                    "not open” says whether a ledger holds its outcome."]
        out += subjects(e["items"])
    out += ["", "## Open questions in DECISIONS.md", "",
            "Each reading below is in use by the formalization and awaits the author."]
    if not questions["open"]:
        out += ["", "No questions are open."]
    for q in questions["open"]:
        out += ["", f"### {q['source']}"]
        for heading, text in q["row"].items():
            if heading not in ("Source", "Status") and text:
                out += ["", f"**{heading}.** {relink(text)}"]
        out += quote(q["locations"])
        out += subjects(q["items"]) or ["", "**No source item is attached to this question**, so the blueprint cannot show it on "
                                        "one. Name the source IDs in backticks in the row, or add the Source cell to "
                                        "`open_questions` in errata/annotations.json."]
        out += [line for key, reason in q["outside_approval"].items()
                for line in ("", f"Marked as outside the approval of `{key}`: {reason}")]
    if questions["closed"]:
        out += ["", "## Questions that are not open", ""]
    for q in questions["closed"]:
        how = "is marked as resolved" if q["status"] == "resolved" else "is annotated and has no row in DECISIONS.md"
        if q["decision"]:
            d = q["decision"]
            how += f". Author decision in [{d['file']}](../{d['file']}), {d['outcome']}: “{d['text']}”"
        if not q["settled"]:
            held = [f"`{k}`" for k in q["items"] if k not in q["outside_approval"]]
            how += (". No approving ledger decision is cited, so it still counts against " + (", ".join(held) or "no item"))
        out.append(f"- “{q['source']}” {how}.")
    unread = [r for r in project["items"].values() if r["declarations"] and not r["readings"]]
    out += ["", "## Readings awaiting author review", "",
            "Readings with no current author approval.", "",
            "| Batch | Source item | Proposed reading | Note |", "|---|---|---|---|"]
    for key, row in project["items"].items():
        out += [f"| {r['batch']} | `{key}` | {cell(r['reading'])} | "
                + (cell(" ".join(r["approval"]["reasons"])) if r["approval"] else "") + " |"
                for r in row["readings"] if not r["approved"]]
    out += ["", f"A further {len(unread)} items link Lean declarations and have no reading in any ledger:", ""]
    out += [f"- `{r['id']}`" for r in unread]
    out += ["", "## Author decisions recorded in the ledgers", "", "| Batch | Subject | Decision |", "|---|---|---|"]
    out += [f"| {stem} | {cell(subject)} | {cell(text)} |" for stem, subject, text in ledger_decisions(project)]
    return "\n".join(out) + "\n"


# Blueprint LaTeX

def escape(text):
    return "".join(UNICODE.get(c) or ESCAPES.get(c, c) for c in text)


def tt(text):
    return r"\texttt{" + escape(text) + "}"


def markdown_tex(text):
    """Convert the inline Markdown used in PLAN.md and DECISIONS.md."""
    text = re.sub(r"\[([^\]]+)\]\([^)\s]+\)", r"\1", text)
    return "".join(tt(part) if i % 2 else escape(part.replace("**", "")) for i, part in enumerate(text.split("`")))


def href(revision, path, first, last, text):
    return rf"\href{{{REPOSITORY}/{revision}/{path}\{anchor(first, last)}}}{{{text}}}"


def read_group(text, position, opening="{", closing="}"):
    """Return the balanced group starting at the next non-space character, and its end."""
    while text[position].isspace():
        position += 1
    require(text[position] == opening, f"expected {opening} in {text[position:position+30]!r}")
    depth = 0
    for end in range(position, len(text)):
        depth += {opening: 1, closing: -1}.get(text[end], 0)
        if depth == 0:
            return text[position+1:end], end + 1
    raise Problem("unbalanced group in the thesis source")


def statement(project, row):
    """Return (title, body) with the thesis wording, with references pointing into the blueprint."""
    lines = project["sources"][row["file"]][row["lines"][0]-1:row["lines"][1]]
    text, title = "\n".join(lines), None
    if row["environment"] not in PROVED | {"definition"}:
        if row["kind"] == "WorkedExample":
            return None, "See the linked thesis passage."
        return None, "\\begin{verbatim}\n" + text + "\n\\end{verbatim}"
    if row["kind"] in CUSTOM:
        position = text.index("}") + 1
        objects = r"\sirc(n,m)"
        if text[position] == "[":
            objects, position = read_group(text, position, "[", "]")
        groups = []
        for _ in range({"lineFrequencyLemma": 4, "twoLineFrequencyLemma": 5}.get(row["kind"], 3)):
            group, position = read_group(text, position)
            groups.append(group)
        algorithm, arguments, value = rf"\algorithmRef{{{groups[0]}}}", groups[-2], groups[-1]
        if "Frequency" in row["kind"]:
            # The same sentences as the environments in thesis/definitions.tex.
            count = " + ".join(rf"\freq{{{name}}}({arguments})" for name in groups[1:-2])
            body = (f"The number of times line {tt(groups[1])} is executed during the execution of "
                    f"{algorithm} is given by ${count} = {value}$.")
        else:
            macro, noun, tail = (("trs", "read", "") if row["kind"] == "totalReadsTheorem"
                                 else ("tws", "write", ", excluding initialisation"))
            body = (rf"{algorithm} requires $\{macro}{{{groups[0]}}}({arguments}) = {value}$ {noun} "
                    f"operations to generate the set ${objects}${tail}.")
    else:
        body = re.sub(r"^\s*\\begin\{\w+\}\s*|\\end\{\w+\}\s*$", "", text)
        if body.startswith("["):
            title, end = read_group(body, 0, "[", "]")
            title, body = " ".join(title.split()), body[end:]
        body = re.sub(r"\\label\{[^}]*\}", "", body).strip()
        # Equation numbers belong to the thesis, where the surrounding displays are counted.
        body = re.sub(r"\\(begin|end)\{equation\}", r"\\\1{equation*}", body)

    def reference(match):
        command, target = match.groups()
        word = command[:-3].capitalize() + "~" if command.endswith("Ref") else ""
        return word + (rf"\ref{{{slug(target)}}}" if target in project["items"] else tt(target))
    return title, REFERENCE.sub(reference, body)


def thesis_macros(project, used):
    """Emit the thesis macros that the copied statements need, following their own definitions."""
    defined = {}
    for path in ("thesis/definitions.tex", *(p for p in SOURCE_HASHES if p != "thesis/definitions.tex")):
        text = "\n".join(re.sub(r"(?<!\\)%.*", "", line) for line in project["sources"][path])
        for match in re.finditer(r"\\newcommand\{?\\([A-Za-z]+)\}?((?:\[[^\]]*\])*)", text):
            body, end = read_group(text, match.end())
            defined.setdefault(match[1], (body, f"\\newcommand{{\\{match[1]}}}{match[2]}{{{body}}}"))
    common = (project["root"] / "blueprint/src/macros/common.tex").read_text()
    common += (project["root"] / "blueprint/src/macros/web.tex").read_text()
    overridden = set(re.findall(r"\\newcommand\{\\([A-Za-z]+)\}", common))
    needed, queue = set(), [used]
    while queue:
        for name in re.findall(r"\\([A-Za-z]+)", queue.pop()):
            if name in defined and name not in needed | overridden:
                needed.add(name)
                queue.append(defined[name][0])
    lines = ["% Generated by tools/build_blueprint.py from thesis/definitions.tex and the chapter files."]
    return "\n".join(lines + [defined[name][1] for name in defined if name in needed]) + "\n"


def names_tex(keys):
    return ", ".join(tt(k) for k in keys)


def detail(project, row):
    """Say exactly what the review state rests on."""
    state, parts = row["state"], []
    if state == "bounded":
        return "The evidence is a finite evaluation. No general proof is linked."
    if state == "indexed":
        return "No Lean declaration is linked and no proof is claimed."
    if state == "accepted":
        parts.append(f"The author approved the reading (batch {', '.join(r['batch'] for r in row['readings'])}). "
                     "The linked Lean statements elaborate to what they did at the approved revision.")
        if row["withheld"]:
            parts.append(f"The formalized mark is withheld because {' and '.join(row['withheld'])}.")
        return escape(" ".join(parts))
    if row.get("coverage"):
        parts.append(escape(f"Lean covers this part of the item: {row['coverage']}."))
    current = [r for r in row["readings"] if r["approved"]]
    for r in current:
        parts.append(escape(" ".join([f"The author approved the reading in batch {r['batch']}.", *r["approval"]["reasons"]])))
    if current and row["uncovered"] and any(r["approval"]["covered"] for r in current):
        parts.append(f"No approval covers {names_tex(row['uncovered'])}.")
    for r in row["readings"]:
        if not r["approved"]:
            parts.append(escape(f"Author review is pending in batch {r['batch']}."
                                + (" " + " ".join(r["approval"]["reasons"]) if r["approval"] else "")))
    if not row["readings"]:
        parts.append("Author review is pending. No batch ledger states a reading for this item.")
    if any(row["id"] not in q["outside_approval"] for q in row["questions"]):
        parts.append("An open question names this item.")
    if any(row["id"] not in q["outside_approval"] for q in row["unsettled"]):
        parts.append("A question on this item was closed, and no author decision is cited for it.")
    require(parts, f"{row['id']} is {state} with no explanation")
    return " ".join(parts)


def citations(project, row, target):
    """The thesis lines in the item or its proof that refer to another item by label."""
    first, last = row["lines"][0], row.get("through_proof", row["lines"][1])
    lines = project["sources"][row["file"]][first-1:last]
    return [first + i for i, line in enumerate(lines) if target in {m[2] for m in REFERENCE.finditer(line)}]


def split_candidates(project, row):
    """The uninspected references of an item, inside and outside the inventory."""
    rest = [x for x in row["candidate_refs"] if x not in row["inspected_source_dependencies"]]
    return [x for x in rest if x in project["items"]], [x for x in rest if x not in project["items"]]


def lean_url(project, name):
    """A link at the audited commit, or None when no commit holds the audited sources."""
    revision = project["audit"] and project["audit"]["library_revision"]
    d = project["declarations"][name]
    return f"{REPOSITORY}/{revision}/{d['file']}#L{d['line']}" if revision and not project["audit_problems"] else None


def item_tex(project, row):
    title, body = statement(project, row)
    env, key = row["environment"], row["id"]
    dependencies = row["inspected_source_dependencies"]
    internal, external = split_candidates(project, row)
    uses = [rf"\uses{{{', '.join(map(slug, dependencies))}}}"] if dependencies else []

    def name(k):
        return f"{NAMES[project['items'][k]['environment']]}~\\ref{{{slug(k)}}} ({tt(k)})"

    def line(heading, text):
        return rf"\par\noindent\textbf{{{heading}.}} {text}"

    def dependency(k):
        cited = citations(project, row, k)
        return name(k) + (f", cited at line{'s' if len(cited) > 1 else ''} {', '.join(map(str, cited))}" if cited
                          else ", not cited by label here")

    inspected = line("Inspected dependencies", "; ".join(map(dependency, dependencies)) + ".") if dependencies else None
    out = [rf"\begin{{{env}}}" + (f"[{title}]" if title else ""), rf"\label{{{row['slug']}}}"]
    if row["declarations"]:
        out.append(rf"\lean{{{', '.join(row['declarations'])}}}")
    # \leanok is leanblueprint's claim of a finished formalization. See classify() for the conditions.
    if row["leanok"]:
        out.append(r"\leanok")
    if env not in PROVED:
        out += uses
    if internal:
        out.append(rf"\candidates{{{', '.join(map(slug, internal))}}}")
    out.append(rf"\reviewstatus{{{row['state']}}}{{{detail(project, row)}}}")

    readings = []
    for r in row["readings"]:
        heading = "Approved reading" if r["approved"] else "Proposed reading"
        coverage = f" Coverage in this batch: {escape(r['coverage'])}." if r["coverage"] else ""
        readings.append(line(heading, escape(r["reading"]) + coverage + f" ({tt('inventory/' + r['batch'] + '.json')})"))
    errata = {"statement": [], "proof": [], "elsewhere": []}
    for e in row["errata"]:
        place = e["level"][key]
        text = f"{tt(e['id'])}, {status_label(e)[0].lower() + status_label(e)[1:]}. "
        if e["decision"]:
            text += f"Author decision: ``{escape(e['decision']['text'])}'' {escape(e['decision']['scope'])}"
        else:
            text += f"Candidate correction: {markdown_tex(e['text'])}"
        errata[place].append(line({"statement": "Draft erratum, printed statement", "proof": "Draft erratum, printed proof",
                                   "elsewhere": "Draft erratum, text outside this item"}[place], text))
    if errata["statement"]:
        # A reader should meet the corrected reading before the printed error.
        approved = any(e["status"] == "approved" for e in row["errata"] if e["level"][key] == "statement")
        proposed = any(e["status"] == "proposed" for e in row["errata"] if e["level"][key] == "statement")
        heading = "Printed text (contains an error)" if approved else (
            "Printed text (a correction is proposed)" if proposed else "Printed text (the proposed correction was declined)")
        out += errata["statement"] + readings + [line(heading, ""), body]
    else:
        out += [body] + readings
    first, last = row["lines"]
    out.append(line("Source", f"{tt(key)} at " + href(SOURCE_REVISION, row["file"], first, last,
                                                      tt(f"{row['file']}:{first}-{last}")) + "."))
    for q in row["questions"]:
        text = " ".join(f"{escape(heading)}: {markdown_tex(value)}" for heading, value in q["row"].items()
                        if heading not in ("Source", "Status") and value)
        if reason := q["outside_approval"].get(key):
            text += f" Marked as outside the approval: {escape(reason)}"
        out.append(line("Open question", f"{escape(q['source'])}. {text}"))
    out += [line("Closed question", f"{escape(q['source'])}. No approving ledger decision is cited.") for q in row["unsettled"]]
    if row["declarations"]:
        links = []
        for declared in row["declarations"]:
            d, url = project["declarations"][declared], lean_url(project, declared)
            shown = rf"\leansource{{{declared}}}{{{url.replace('#', chr(92) + '#')}}}" if url else tt(declared)
            links.append(f"{shown} ({d['kind']}, {tt(d['file'] + ':' + str(d['line']))})")
        out.append(line("Lean", ", ".join(links) + "."))
        if project["audit_problems"]:
            out.append(line("Lean audit", "The audit record does not describe the present sources."))
        else:
            rows = [project["audit"]["declarations"][n] for n in row["declarations"]]
            axioms = sorted({a for r in rows for a in r["axioms"]})
            out.append(line("Lean audit", f"Every linked name is in the audited build. Axioms used: "
                            f"{names_tex(axioms) if axioms else 'none'}."))
    if row["records"]:
        counts = Counter(path for path, _ in row["records"])
        out.append(line("Recorded tasks", ", ".join(f"{n} in {tt(p)}" for p, n in sorted(counts.items()))
                        + ". This build does not replay them."))
    if evidence := row.get("bounded_evaluation"):
        compared = ("The recorded Lean run found the two sides equal at every n in the range." if not project["audit_problems"]
                    else "The Lean audit record is out of date, so this comparison needs a new run.")
        out.append(line("Bounded evaluation", f"Counts for ${evidence['first_n']} \\leq n \\leq {evidence['last_n']}$ "
                        f"({tt(evidence['records'])}). {compared}"))
    if env not in PROVED and inspected:
        out.append(inspected)
    if internal:
        out.append(line("Candidate references, not inspected", ", ".join(map(name, internal)) + "."))
    if external:
        out.append(line("References outside the inventory", names_tex(external) + "."))
    out += errata["elsewhere"]
    out.append(rf"\end{{{env}}}")
    if env in PROVED:
        out += [r"\begin{proof}"] + ([r"\leanok"] if row["leanok"] else []) + uses
        if end := row.get("through_proof"):
            out.append("Thesis proof at " + href(SOURCE_REVISION, row["file"], last + 1, end,
                                                 tt(f"{row['file']}:{last + 1}-{end}")) + ".")
        else:
            out.append("The thesis proof is in the cited span.")
        out.append(inspected or "No dependencies have been recorded as inspected.")
        if not row["declarations"]:
            out.append("No Lean proof is linked.")
        out += errata["proof"]
        out += [line("Proof route", escape(r["origin"])) for r in row["readings"] if r["origin"]]
        out.append(r"\end{proof}")
    else:
        require(not errata["proof"], f"{key} has no proof for an erratum to concern")
    return "\n".join(out) + "\n"


def unmapped(project):
    return [q["source"] for q in project["questions"]["open"] if not q["items"]]


def content_tex(project):
    rows = sorted(project["items"].values(), key=lambda r: (r["chapter"], r["lines"][0], r["id"]))
    tally = Counter(r["state"] for r in rows)
    audit = project["audit"]
    if project["audit_problems"]:
        lean = ("The Lean audit record does not describe the present sources, so no item carries a formalized mark. "
                f"First difference: {escape(project['audit_problems'][0])}.")
    else:
        lean = (f"A separate Lean run built the library and audited {audit['declarations_audited']} declarations. "
                f"It resolved every linked name and found only the axioms {names_tex(audit['allowed_axioms'])}. "
                f"Its record, {tt(RECORD)}, holds the digest of every Lean input, and the generator checked "
                "those digests. Building these pages does not run Lean. ")
        lean += (f"Lean links point to commit {tt(audit['library_revision'])}." if audit["library_revision"] else
                 "The audited sources are not all committed, so Lean names carry no links.")
    lost = unmapped(project)
    out = ["% Generated by tools/build_blueprint.py. Edit the inputs, then regenerate.",
           r"\chapter*{Reading this blueprint}",
           f"This blueprint covers the {len(rows)} source items in {tt('inventory/chapters.json')}. Definitions, lemmas, "
           "theorems, corollaries, listings, table rows, prose claims and equations show the thesis text, including any "
           "printed errors. Worked examples link to the thesis passage. Where a draft erratum concerns the printed "
           "statement, the corrected reading comes first. Theorem, lemma, corollary and definition numbers agree with "
           "the thesis. Numbers on listings, table rows, examples and prose claims belong to this document. "
           f"The draft errata are in {tt('errata/ERRATA.md')} in the same repository.",
           "", r"\noindent\begin{tabular}{lrp{0.65\textwidth}}", r"State & Items & Meaning \\"]
    out += [rf"{STATES[s]} & {tally[s]} & {MEANINGS[s]} \\" for s in STATES]
    out += [r"\end{tabular}", "",
            f"Each approval is tied by digest to the text it covered and, where a build of the approved revision was "
            f"recovered, to what its Lean statements elaborated to ({tt(PINS)}). A change to the reading or to "
            "a covered Lean statement or definition returns the item to unreviewed. An approval tied to source text alone "
            "leaves the item partial.", "",
            f"{len(project['questions']['open'])} questions for the author are open in {tt('DECISIONS.md')}. "
            "Each one appears on the source items it names."
            + (" These name no item: " + "; ".join(map(escape, lost)) + "." if lost else ""), "",
            "The dependency graph contains the dependencies that the inventory records as inspected, and no "
            "others. They describe the source proofs. Each item gives the lines that cite the dependency. The inventory "
            "does not record who inspected an edge or when. The Lean proof of an item can take another route, "
            "which is described where the ledger records it. The candidate references page shows the uninspected "
            "references between source items. References to labels outside the inventory are listed on each item "
            "and have no node.", "", lean, "", r"\setcounter{chapter}{2}"]
    for chapter, title in CHAPTERS.items():
        out.append(rf"\chapter{{{title}}}" + "\n")
        out += [item_tex(project, r) for r in rows if r["chapter"] == chapter]
    return "\n".join(out)


# Coverage report

def coverage_markdown(project):
    items, rows = project["items"], project["items"].values()
    tally = Counter(r["state"] for r in rows)
    edges = [(r, k, citations(project, r, k)) for r in rows for k in r["inspected_source_dependencies"]]
    inspected = [r for r in rows if r["inspected_source_dependencies"]]
    linked = {name for r in rows for name in r["declarations"]}
    environments = project["environments"]
    external = {r["id"]: split_candidates(project, r)[1] for r in rows}
    out = ["# Blueprint coverage", "",
           "<!-- Generated by tools/build_blueprint.py. Edit the inputs, then regenerate. -->", "",
           f"All {len(rows)} source IDs in [chapters.json](../inventory/chapters.json) appear in the blueprint. "
           f"A separate scan of the three chapter files finds {len(environments)} statement "
           f"environments. Each one agrees with an inventory item in kind, first and last line, and label where it has one. "
           f"The other {len(rows) - len(environments)} items index table rows, examples, prose and an equation, whose "
           "spans were chosen by hand.", "",
           "| State | Items | Meaning |", "|---|---:|---|"]
    out += [f"| {STATES[s]} | {tally[s]} | {MEANINGS[s]} |" for s in STATES]
    out += ["", "| Chapter | " + " | ".join(STATES.values()) + " |", "|---|" + "---:|" * len(STATES)]
    for chapter in CHAPTERS:
        counts = Counter(r["state"] for r in rows if r["chapter"] == chapter)
        out.append(f"| {chapter} | " + " | ".join(str(counts[s]) for s in STATES) + " |")

    out += ["", "## Approvals", "",
            f"Each approval in a batch ledger is compared with its pin in [approvals.json](approvals.json), which holds "
            "digests of the text at the revision that the ledger names as reviewed, or else the commit that recorded the approval. "
            "The scope column says what the comparison with the present library rests on:", "",
            f"- **{ELABORATED}**: Lean compiled the modules of the approved revision. The types of the approved statements, and the "
            "types and bodies of every Thesis constant behind them, are those of the audited library. Lean and Mathlib "
            "constants are compared by name, under the same toolchain and package lock or the one extension of that lock "
            "recorded in `tools/package_extension.py`.",
            f"- **{SOURCE}**: only the text of the statements and of the named definitions agrees. Notation, included "
            "variables and instances could differ. Such an approval leaves its item partial.",
            f"- **{INFORMAL}**: the ledger records no review of the Lean statements.", "",
            "| Batch | Source item | Scope | Pinned at | Result |", "|---|---|---|---|---|"]
    for key, row in items.items():
        for r in row["readings"]:
            if r["approval"]:
                pin = project["pins"].get((r["batch"], key))
                at = (pin.get("lean_revision") or pin["recorded_in"])[:10] if pin else ""
                result = "agrees" if r["approval"]["level"] == "full" else " ".join(r["approval"]["reasons"])
                out.append(f"| {r['batch']} | `{key}` | {r['approval']['scope'] or 'none'} | {at} | {cell(result)} |")
    lost = sorted({(p["lean_revision"][:10], p["batch"]) for p in project["pins"].values()
                   if "lean_revision" in p and "compiled" not in p})
    out += ["", "Every pinned revision with Lean statements has been compiled again for this comparison." if not lost else
            "No compiled evidence has been recorded for these pinned revisions, so only their source text can be compared: "
            + ", ".join(f"`{revision}` ({batch})" for revision, batch in lost) + "."]
    limited = [r for r in rows if any(x["approved"] for x in r["readings"]) and r["state"] != "accepted"]
    out += ["", "Items with an approval that are not shown as accepted:", ""]
    for r in limited:
        why = [f"Lean covers part of the item: {r['coverage']}"] if r.get("coverage") else []
        why += [reason.rstrip(".") for x in r["readings"] if x["approved"] for reason in x["approval"]["reasons"]]
        why += [f"review is pending in batch {x['batch']}" for x in r["readings"] if not x["approved"]]
        if r["uncovered"] and any(x["approval"]["covered"] for x in r["readings"] if x["approved"]):
            why.append("no approval covers " + ", ".join(f"`{n}`" for n in r["uncovered"]))
        why += [f"open question “{q['source']}”" for q in r["questions"] if r["id"] not in q["outside_approval"]]
        why += [f"question “{q['source']}” closed with no cited decision" for q in r["unsettled"]
                if r["id"] not in q["outside_approval"]]
        out.append(f"- `{r['id']}`: " + "; ".join(why) + ".")
    if project["unused_pins"]:
        out += ["", "Pinned with no approval in the ledger, so without effect:", ""]
        out += [f"- {batch} `{key}`" for batch, key in project["unused_pins"]]

    out += ["", "## Lean audit", ""]
    if project["audit_problems"]:
        out += ["The Lean audit record does not describe the present sources. No item carries `\\leanok`, and no approval "
                "can be compared on elaborated statements.", ""]
        out += [f"- {p}" for p in project["audit_problems"]]
    else:
        a = project["audit"]
        out += [f"[lean-audit.json](lean-audit.json) records a run of {a['lean_version']}. It audited "
                f"{a['declarations_audited']} declarations and {len(a['declarations'])} source declarations, with only the axioms "
                f"{', '.join(f'`{x}`' for x in a['allowed_axioms'])}. The finite identity-table comparison covered "
                f"{a['bounded_comparison']['totals']} totals. "
                + (f"The sources are those of commit `{a['library_revision']}`." if a["library_revision"] else
                   "No commit holds these sources yet, so the pages give Lean names with no links.")]
    marked = [r for r in rows if r["leanok"]]
    out += ["", f"{len(marked)} of {tally['accepted']} accepted items carry `\\leanok`."]
    if unmarked := [r for r in rows if r["state"] == "accepted" and r["withheld"]]:
        out += [""] + [f"- `{r['id']}`: withheld because {' and '.join(r['withheld'])}." for r in unmarked]

    out += ["", "## Dependencies", "",
            f"{len(inspected)} items have inspected dependencies, giving {len(edges)} edges in the dependency graph. "
            f"The thesis cites {sum(bool(c) for *_, c in edges)} of them by label inside the item or its proof. "
            "The inventory records every edge as inspected. It does not say who inspected it, in which batch, or where in "
            "the source, and no ledger repeats the edges. Every other reference extracted from the thesis is a candidate.", "",
            "| Source item | Depends on | Cited at |", "|---|---|---|"]
    out += [f"| `{r['id']}` | `{k}` | " + (", ".join(f"[{n}](../{r['file']}#L{n})" for n in c) or "no label in the item")
            + " |" for r, k, c in edges]
    out += ["", f"{sum(map(len, external.values()))} references lead to labels outside the inventory, such as equations and "
            "listing lines. They are on no graph:", ""]
    out += [f"- `{k}`: " + ", ".join(f"`{x}`" for x in v) for k, v in external.items() if v]
    out += ["", "Linked theorems, lemmas and corollaries with no inspected dependencies:", ""]
    out += [f"- `{r['id']}`" for r in rows
            if r["declarations"] and r["environment"] in PROVED and not r["inspected_source_dependencies"]]
    out += ["", "## Lean modules with no inventory link", "",
            "The library builds these modules. No source item links to a declaration in them, so the blueprint "
            "claims nothing about them.", "", "| Module | Declarations |", "|---|---:|"]
    out += [f"| `{module}` | {len(names)} |" for module, names in sorted(project["modules"].items())
            if names and not linked & set(names)]
    out += ["", "## Source items", "",
            "The index column is the review field of chapters.json, which repeats the ledgers. The state also takes "
            "account of pins, open questions and coverage.", "",
            "| Source ID | Span | State | Index | Lean | Inspected | Candidate | Bounded |",
            "|---|---|---|---|---:|---:|---:|---|"]
    for key, r in items.items():
        bound = r.get("bounded_evaluation")
        out.append(f"| `{key}` | [{span(r)}](../{r['file']}{anchor(*r['lines'])}) | {STATES[r['state']]} | "
                   f"{r.get('statement_review', '')} | {len(r['declarations'])} | "
                   f"{len(r['inspected_source_dependencies'])} | {sum(map(len, split_candidates(project, r)))} | "
                   + (f"{bound['first_n']} ≤ n ≤ {bound['last_n']}" if bound else "") + " |")
    return "\n".join(out) + "\n"


def reviews_json(project):
    """The review state of every batch, for tools that label exported records."""
    batches = {}
    for key, row in project["items"].items():
        for r in row["readings"]:
            ledger = project["ledgers"].get(r["batch"], project["results"])
            batch = batches.setdefault(r["batch"], dict(
                ledger=f"inventory/{r['batch']}.json", ledger_review=ledger.get("statement_review"), split=ledger.get("split"),
                source_revision=ledger["source_revision"], formal_revision=ledger["formal_revision"], targets={}))
            pin, approval = project["pins"].get((r["batch"], key), {}), r["approval"]
            batch["targets"][key] = dict(
                outcome="pending" if approval is None else "lapsed" if approval["level"] == "lapsed" else "approved",
                scope=approval and approval["scope"], limits=approval["reasons"] if approval else [],
                reading_sha256=sha(r["reading"]), lean_revision=pin.get("lean_revision") if approval else None,
                recorded_in=pin.get("recorded_in") if approval else None,
                covers=sorted(approval["covered"]) if approval else [], item_state=row["state"])
    return json.dumps(dict(
        comment="Generated by tools/build_blueprint.py from the ledgers, approvals.json and the Lean audit. An outcome speaks "
                "for the reading and for the names under `covers`, compared on `scope`. Null and pending mean no author approval.",
        audit_is_current=not project["audit_problems"],
        library_revision=None if project["audit_problems"] else project["audit"]["library_revision"],
        batches=dict(sorted(batches.items()))), indent=2, ensure_ascii=False) + "\n"


def check_markdown_links(root, path, text):
    """Every relative link in a generated Markdown file has to lead to a file, and to an anchor in the same page."""
    text = re.sub(r"^```.*?^```", "", text, flags=re.M | re.S)
    anchors, lengths, base = set(re.findall(r'<a id="([^"]+)">', text)), {}, root.resolve()
    for target in sorted(set(re.findall(r"\]\(([^()\s]+)\)", text))):
        if re.match(r"[a-z][a-z0-9+.-]*:", target):
            continue
        name, _, fragment = target.partition("#")
        if name and name not in lengths:
            full = ((base / path).parent / name).resolve()
            require(full.is_relative_to(base) and full.exists(), f"{path} links to missing {target}")
            lengths[name] = len(full.read_text().splitlines()) if full.is_file() else 0
        if name and (line := re.fullmatch(r"L(\d+)(?:-L(\d+))?", fragment)):
            require(int(line[2] or line[1]) <= lengths[name], f"{path} links past the end of {target}")
        elif fragment:
            require(not name and fragment in anchors, f"{path} links to missing anchor {target}")


def check_history(root):
    """Nothing that a commit recorded as a question or a candidate erratum may vanish without a trace."""
    def versions(path):
        return [git("show", f"{commit}:{path}") for commit in (git("log", "--format=%H", "--", path) or "").split()]
    notes = json.loads((root / "errata/annotations.json").read_text())
    entries, questions = {e["id"] for e in notes["entries"]}, set(notes["open_questions"])
    numbers = {e["erased"]["plan_item"] for e in notes["entries"] if "erased" in e}
    numbers |= plan_candidates((root / "PLAN.md").read_text())[1].keys()
    questions |= {row.get("Source") for row in markdown_tables((root / "DECISIONS.md").read_text())}
    for old in filter(None, versions("errata/annotations.json")):
        old = json.loads(old)
        lost = sorted({e["id"] for e in old["entries"]} - entries) + sorted(set(old["open_questions"]) - questions)
        require(not lost, f"errata/annotations.json has lost {lost}. Restore the entry. An `erased` field records that "
                "PLAN.md dropped a candidate")
    for old in filter(None, versions("DECISIONS.md")):
        lost = sorted({row.get("Source") for row in markdown_tables(old)} - questions)
        require(not lost, f"DECISIONS.md has lost the questions {lost}. List them under open_questions in errata/annotations.json")
    for old in filter(None, versions("PLAN.md")):
        if "### Candidate errata" in old:
            lost = sorted(plan_candidates(old)[1].keys() - numbers)
            require(not lost, f"PLAN.md has lost the candidates {lost}. Add them to errata/annotations.json with an `erased` field")


def generate(root):
    """Return every generated file as a mapping from repository path to text."""
    project = load(root)
    content = content_tex(project)
    statements = "".join(statement(project, r)[1] for r in project["items"].values()
                         if r["environment"] in PROVED | {"definition"})
    files = {
        "blueprint/src/generated/content.tex": content,
        "blueprint/src/generated/macros.tex": thesis_macros(project, statements),
        "blueprint/COVERAGE.md": coverage_markdown(project),
        "errata/ERRATA.md": errata_markdown(project),
        REVIEWS: reviews_json(project),
    }
    for path, text in files.items():
        if path.endswith((".md", ".tex")):
            # Quoted source bytes stay in the pinned ledger. Omit invisible padding in the display.
            files[path] = re.sub(r"[ \t]+(?=\n|\Z)", "", text)
        if path.endswith(".md"):
            check_markdown_links(root, path, text)
    return project, files


def main():
    import blueprint_site as site

    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--build", action="store_true")
    mode.add_argument("--release", action="store_true")
    parser.add_argument("--pdf", action="store_true", help="with --build, also typeset the PDF")
    args = parser.parse_args()
    if args.pdf and not args.build:
        parser.error("--pdf requires --build")
    try:
        project, files = generate(ROOT)
        check_history(ROOT)
        stale = [p for p, text in files.items() if not (ROOT / p).is_file() or (ROOT / p).read_text() != text]
        if args.check or args.release:
            require(not stale, "stale files, run tools/build_blueprint.py: " + ", ".join(stale))
            require(not project["audit_problems"],
                    "run tools/audit_blueprint.py: " + "; ".join(project["audit_problems"][:3]))
            unpinned = check_pins(list(project["pins"].values()), project["audit"])
            require(not unpinned, "run tools/pin_approvals.py --add: no pin for " + ", ".join(" ".join(a[:2]) for a in unpinned))
            destinations = site.check_release if args.release else site.check_destinations
            lines = [f"ok: {len(project['pins'])} approval pins agree with git history and the Lean audit",
                     *destinations(ROOT, project), *site.check_manifest(ROOT)]
            print(f"ok: {len(files)} generated files match {len(project['items'])} source items", *lines, sep="\n")
            return
        for path in stale:
            (ROOT / path).parent.mkdir(parents=True, exist_ok=True)
            (ROOT / path).write_text(files[path])
        print(f"generated {len(files)} files from {len(project['items'])} source items")
        for problem in project["audit_problems"][:3]:
            print(f"warning: run tools/audit_blueprint.py, {problem}", file=sys.stderr)
        for source in unmapped(project):
            print(f"warning: the question “{source}” names no source item", file=sys.stderr)
        if args.build:
            print(*site.build(ROOT, project, args.pdf), "built blueprint/web/index.html", sep="\n")
    except Problem as problem:
        raise SystemExit(f"error: {problem}")


if __name__ == "__main__":
    main()
