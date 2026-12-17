"""Report an author approval only for the text which the author approved.

`blueprint/approvals.json` binds each approval to a batch, a Lean revision and digests of the
reading, the statements and the definitions behind them. This module checks every pin it uses
against the ledger at the commit which recorded the approval. It never adds an approval.
"""
import json
import re
from functools import cache

from blueprint_lean import lean_library
from derived_library import show
from pilot_snapshot import ROOT, check, sha

PINS = ROOT / "blueprint/approvals.json"
APPROVED, PENDING = "approved by thesis author", "pending author review"
DATED_DECISION = re.compile(r"(?:The )?[Aa]uthor (approved|rejected) [^\n]*? on (\d{4}-\d\d-\d\d)\.")


@cache
def declarations_at(revision):
    return lean_library(lambda path: show(revision, path), False)[0]


@cache
def approvals():
    """Load the pins which cover Lean statements, after comparing each one with git.

    The author saw only what the ledger listed at the reviewed revision, so that version of the
    ledger has to list the same reading, coverage and declarations as the pin. The present ledger
    has to list the approval still, or the author has withdrawn it."""
    check(PINS.is_file(), "missing blueprint/approvals.json, so no approval can be bound to a revision")
    found = []
    for pin in json.loads(PINS.read_text(encoding="utf-8"))["approvals"]:
        if "statements" not in pin:
            continue  # The pilot approvals cover an informal reading and no Lean text.
        where = f"approval of {pin['batch']} {pin['target']}"
        ledger = json.loads(show(pin["recorded_in"], f"inventory/{pin['batch']}.json") or "{}")
        review = ledger.get("author_review", {})
        check(pin["outcome"] == "approved" and pin["target"] in review.get("approved_targets", []),
              f"{where} is not in the ledger at {pin['recorded_in']}")
        present = json.loads((ROOT / f"inventory/{pin['batch']}.json").read_text(encoding="utf-8"))
        check(pin["target"] in (present.get("author_review") or {}).get("approved_targets", []), f"{where} was withdrawn")
        reviewed = review.get("reviewed_revisions", {}).get(pin["target"], review.get("reviewed_revision"))
        check(pin["lean_revision"] == (reviewed or pin["recorded_in"]), f"{where} names another Lean revision than the ledger")
        seen = json.loads(show(pin["lean_revision"], f"inventory/{pin['batch']}.json") or "{}")
        for version in (ledger, seen):
            target = version.get("targets", {}).get(pin["target"], {})
            check(sha(target.get("reading", "")) == pin["reading_sha256"], f"{where}: reading differs")
            check(target.get("coverage") == pin.get("coverage"), f"{where}: coverage differs")
        unlisted = sorted(name for name in pin["statements"] if not listed(name, seen, pin["target"]))
        check(not unlisted, f"{where}: the reviewed ledger does not list {unlisted}")
        check(covers(pin, pin["statements"], pin["lean_revision"]), f"{where}: pinned Lean text differs")
        found.append(pin)
    return found


def listed(name, ledger, family):
    """Older ledgers list short names, which belong to the target's own module."""
    target = ledger["targets"][family]
    extra = ledger.get("additional_current_theorems", []) if len(ledger["targets"]) == 1 else []
    names = [*target["declarations"], *target.get("current_evidence", []), *extra]
    return any(name == other or name.endswith("." + other) for other in names)


def covers(pin, names, revision):
    """Compare statements, and all definitions pinned with them, at one revision."""
    return set(names) <= pin["statements"].keys() and all(
        declarations_at(revision).get(name, {}).get("digest") == digest
        for name, digest in pin["definitions"].items() | {(name, pin["statements"][name]) for name in names})


def review(names, revision, batch=None, family=None, reading=None):
    """Give the review state of some declarations at a revision.

    A statement record passes its batch, family and reading, and only their own approval counts.
    The whole record is approved when every declaration is. Otherwise `pending` lists the rest."""
    granted, pending = [], []
    for name in names:
        pin = next((p for p in approvals()
                    if (batch is None or (p["batch"], p["target"], p["reading_sha256"]) == (batch, family, sha(reading)))
                    and covers(p, [name], revision)), None)
        if pin is None:
            pending.append(name)
        else:
            granted.append(dict(declaration=name, statement_sha256=pin["statements"][name], batch=pin["batch"],
                                target=pin["target"], reviewed_revision=pin["lean_revision"],
                                recorded_in=pin["recorded_in"],
                                **(dict(coverage=pin["coverage"]) if pin.get("coverage") else {})))
    return dict(status=PENDING if pending or not granted else APPROVED, approvals=granted, pending=pending)


def decision(entry):
    """Quote a cited ledger note. It counts as a decision only with an explicit author, status and date."""
    if "decision" not in entry:
        return dict(status=PENDING)
    path, keys = entry["decision"]
    value = json.loads((ROOT / path).read_text(encoding="utf-8"))
    for key in keys:
        check(isinstance(value, dict) and key in value, f"{entry['id']}: no decision at {path} {keys}")
        value = value[key]
    quoted = dict(ledger=path, path=keys, text=value)
    if isinstance(value, dict):
        explicit = {key: value.get(key) for key in ("author", "status", "date")}
        if all(isinstance(v, str) and v.strip() for v in explicit.values()) and \
                explicit["status"] in ("approved", "rejected") and re.fullmatch(r"\d{4}-\d\d-\d\d", explicit["date"]):
            return dict(status="author decision recorded", outcome=explicit["status"], date=explicit["date"], **quoted)
    else:
        check(isinstance(value, str) and value.strip(), f"{entry['id']}: empty note at {path} {keys}")
        if match := DATED_DECISION.match(value):
            return dict(status="author decision recorded", outcome=match[1], date=match[2], **quoted)
    return dict(status=PENDING, reason="the cited note has no explicit author, status and date", **quoted)
