"""Find proof tasks whose sources or contexts cross a dataset split.

Pilot and development tasks are published for prompting and training. Any other split is held out.
A crossing between published splits is documented. Everything else is an error, except that the
manifest may acknowledge a held-out declaration in one named task's context and give the reason.
"""
import json
import re

from pilot_snapshot import check
from validate_datasets import records

PUBLIC_SPLITS = {"pilot", "counting-development"}


def recorded_tasks(root, batch):
    """Load the tasks of every other batch, with the pilot's source spans in the batch format."""
    pilot = {row["id"]: row["source"]
             for row in json.loads((root / "inventory/results.json").read_text())["results"]}
    tasks = []
    for path in sorted((root / "datasets").glob("*/*.jsonl")):
        if path.name not in ("pilot.jsonl", "tasks.jsonl") or path.parent.name == batch:
            continue
        for task in records(path):
            if path.name == "pilot.jsonl":
                span = pilot[task["family"]]
                task["source"] = dict(path=span["path"], lines=[span["first_line"], span["last_line"]],
                                      text=task["informal"])
            check("." in task["declaration"], f"{path}: {task['declaration']} is not a qualified name")
            tasks.append(task)
    return tasks


def documented_exposures(ledger):
    """Return {(exposing task, exposed declaration, split): reason or None} from a manifest."""
    entries = {}
    for entry in ledger.get("split_exposures", []):
        check(entry["split"] in PUBLIC_SPLITS or entry.get("reason", "").strip(),
              f"exposure of {entry['exposes']} from held-out split {entry['split']} needs a reason")
        for task in entry["tasks"]:
            key = task, entry["exposes"], entry["split"]
            check(key not in entries, f"repeated split exposure: {key}")
            check(task != entry["exposes"], f"{task}: a task's own split cannot be waived")
            entries[key] = entry.get("reason")
    return entries


def same_passage(source, revision, task):
    if revision == task["source_revision"]:
        (lo, hi), (first, last) = source["lines"], task["source"]["lines"]
        return source["path"] == task["source"]["path"] and lo <= last and first <= hi
    # Line numbers differ between revisions, so compare the substantial lines themselves.
    old, new = ({line.strip() for line in text.split("\n") if len(line.strip()) >= 20}
                for text in (source["text"], task["source"]["text"]))
    return bool(old & new)


def source_overlaps(ledger, sources, recorded):
    """Return the published families that share a passage. `sources` lists (declaration, family, source)."""
    found, problems = set(), []
    for name, family, source in sources:
        for task in recorded:
            if task["split"] == ledger["split"]:
                continue
            if task["declaration"] == name:
                problems.append(f"{name} is already a task in split {task['split']}")
            elif task["family"] == family or same_passage(source, ledger["source_revision"], task):
                if {ledger["split"], task["split"]} <= PUBLIC_SPLITS:
                    found.add((family, task["family"], task["split"]))
                else:
                    problems.append(f"{name} and {task['id']} from split {task['split']} share a source passage")
    check(not problems, "\n".join(dict.fromkeys(problems)))
    return [dict(family=family, overlaps=other, split=split) for family, other, split in sorted(found)]


def split_exposures(ledger, visible, recorded):
    """Return manifest entries for every recorded task of another split in a new task's context."""
    splits = {}
    for task in recorded:
        if task["split"] != ledger["split"]:
            splits.setdefault(task["declaration"], set()).add(task["split"])
    documented = documented_exposures(ledger)
    found, problems = {}, []
    for task, names in visible.items():
        for name in names:
            for split in sorted(splits.get(name, ())):
                key = task, name, split
                if split in PUBLIC_SPLITS or key in documented:
                    found.setdefault((name, split, documented.get(key)), []).append(task)
                else:
                    problems.append(f"{task} exposes {name} from held-out split {split}")
    used = {(task, name, split) for (name, split, _), tasks in found.items() for task in tasks}
    problems += [f"unused split exposure: {key}" for key in documented if key not in used]
    check(not problems, "\n".join(problems))
    return [dict(exposes=name, split=split, tasks=tasks, **({"reason": reason} if reason else {}))
            for (name, split, reason), tasks in found.items()]


def spells_out(text, declaration):
    """A source declaring a.b.c contains each component, in a namespace or in the declaration."""
    return all(re.search(rf"(?<![\w'!?]){re.escape(part)}(?![\w'!?])", text) for part in declaration.split("."))


def check_recorded_contexts(ledger, names, recorded, context):
    """Reject held-out declarations that an earlier task of another split already shows.

    `context(task)` returns the project source texts in a recorded prompt and its imports. The
    test is conservative. A comment that spells out the qualified name also counts."""
    if ledger["split"] in PUBLIC_SPLITS:
        return
    problems = []
    for task in recorded:
        if task["split"] != ledger["split"]:
            texts = context(task)
            problems += [f"{task['id']} from split {task['split']} already exposes {name}"
                         for name in names if any(spells_out(text, name) for text in texts)]
    check(not problems, "\n".join(problems))
