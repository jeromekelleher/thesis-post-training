# Blueprint and draft errata

The blueprint lists every source item in [chapters.json](../inventory/chapters.json) with its
thesis wording, review state, Lean declarations and dependencies.

- [COVERAGE.md](COVERAGE.md) compares the blueprint with the source IDs and lists every approval,
  with the reason for any limit on it.
- [ERRATA.md](../errata/ERRATA.md) collects the draft errata and the open questions.
- [reviews.json](reviews.json) gives the review state of every batch and target in machine-readable
  form: the outcome, what it was compared on, the revision and the Lean names it covers.
- [VERIFICATION.md](VERIFICATION.md) records the last build and what it checked.

## Commands

Run these from the repository root. The first four need only Python and git.

```sh
uv run tools/build_blueprint.py                # regenerate the committed files
uv run tools/build_blueprint.py --check        # fail if a file, a pin, the Lean audit or the build record is stale
uv run blueprint/test_blueprint.py             # tests, with no network, Lean or LaTeX
uv run tools/pin_approvals.py                  # compare the approval pins with git history
uv run tools/audit_blueprint.py                # build and audit the Lean library
uv run tools/pin_approvals.py --compiled       # compile the approved revisions, see below
uv run tools/build_blueprint.py --build        # build and verify blueprint/web
uv run tools/build_blueprint.py --build --pdf  # also build the PDF
uv run tools/build_blueprint.py --release      # check that the linked commits are on GitHub
python3 -m http.server --directory blueprint/web
```

The audit and `--compiled` call Lean several times. If the compiler is shared, take the lock once by
running them from `lean/`, for example `lake env python3 ../tools/audit_blueprint.py`.

The site build needs uv and Python 3.12. The PDF also needs latexmk and XeLaTeX. Git ignores the
built site and PDF. The pages load MathJax from a CDN.

## Review states

| State | What it takes |
|---|---|
| Accepted | A current approval of the reading, linked Lean statements that elaborate to what they did at the approved revision, and no unsettled question |
| Unreviewed | Lean declarations are linked. No current approval covers the reading |
| Partial | The approval, the review or the Lean coverage extends to part of the item |
| Bounded | A finite evaluation with one count for every n in its range |
| Still indexed | No linked Lean declaration |

An approval counts only if [approvals.json](approvals.json) pins it. A pin holds digests of the
reading, the coverage note, the Lean statements that the ledger listed and the Thesis definitions
they use, all taken from git at the reviewed revision. An edit to any of these except the coverage
note returns the item to unreviewed. A changed coverage note, or a linked declaration that the ledger
did not list, leaves the item partial. The pilot ledger limits its three approvals to the informal
readings, so those items are partial too.

The text digests ignore comments and spacing, and they can miss notation, included variables and
instances. A pin therefore also holds `compiled` evidence. `pin_approvals.py --compiled` compiles the
Thesis modules behind the pin as they were at the approved revision, against packages at the versions
of its own lock. It digests the type of each approved statement together with the type and body of
every Thesis constant behind it. The Lean audit records the same digests for the present library. An
approval with no such evidence, or with evidence that cannot be compared, is labelled "Lean source
text" in COVERAGE.md and leaves its item partial. Lean and Mathlib constants are compared by name
only. The toolchain and package lock have to be equal, or differ by the one extension recorded in
`tools/package_extension.py`.

`\leanok` needs more than an accepted state. [lean-audit.json](lean-audit.json) has to describe the
present sources and contain every linked name with no axioms beyond `propext`, `Classical.choice`
and `Quot.sound`. Every item except a definition needs a linked theorem. A correction to the printed
statement has to be approved or rejected by a cited author decision. The pages show the mark as
"statement in Lean" and "proof in Lean", and the build compares both with the generator.

`--check` also compares every pin with git history, recomputes the definitions behind each statement
from the Lean audit, and confirms that the linked commits hold the audited files with each
declaration at the line that Lean reported.

The online release check asks GitHub whether the repository URL currently resolves both full
commit IDs. A commit from a public fork can resolve there while its pull request is open.
The report records availability at the time of verification.

The generator derives the review fields of chapters.json again from the ledgers and the tables in
`tools/extract_inventory.py`, and stops if they differ.

## After an input changes

- **Lean sources, toolchain or lock.** Run `tools/audit_blueprint.py`. Commit the sources first,
  since links point to the commit that holds them. The audit leaves them out otherwise.
- **Inventory or batch ledger.** Regenerate the index with `tools/extract_inventory.py`, then run
  `tools/build_blueprint.py --build --pdf`.
- **New author approval.** Record it in the batch ledger and commit. Then run
  `tools/pin_approvals.py --add`. It pins the `reviewed_revision` that the ledger names, or else the
  first commit that records the approval, and it never replaces a pin. Then run it with
  `--compiled`. If the author approves a changed text, map the target to the revision they read under
  `reviewed_revisions` in the ledger's `author_review`, and delete the old entry from approvals.json.
  A batch-wide `reviewed_revision` counts only for the targets approved together with it.
- **New question.** Add a row to DECISIONS.md. Name its source items either by writing their IDs in
  backticks in the row, or under `open_questions` in
  [annotations.json](../errata/annotations.json), keyed by the exact text of the Source cell. The
  question then appears on those items and keeps them from being accepted. A row that names no item
  produces a warning and is listed in the introduction and in ERRATA.md.
- **Question that does not concern the approved text.** Give the reason in `outside_approval` in
  annotations.json, under the source ID.
- **Answered question.** Record the answer in a batch ledger. Cite it as `decision` under
  `open_questions` in annotations.json, with `file`, `path` and the complete `text`. Then delete the
  row, or add a `Status` column that says `resolved`. Until an approving decision is cited, a closed
  question holds its items back as an open one does.
- **PLAN.md candidate.** Each annotation repeats the candidate text. The generator stops if that text
  changes or moves to another number, so that someone reads it again. New candidates start as
  proposed.
- **Candidate erased from PLAN.md.** Keep its annotation and replace `plan_item` by
  `"erased": {"revision": ..., "plan_item": ...}`, naming a commit whose PLAN.md holds the text. The
  erratum stays listed, and still withholds the mark unless a decision is cited. `--check` fails if
  a question or candidate that some commit recorded has disappeared.
- **Author decision on an erratum.** Add a `decision` to its entry with the ledger file, the path and
  the complete ledger text. The verb in that text sets the outcome. A request from the author
  stays proposed.

## Limits

- The inventory records dependencies as inspected and does not say by whom or where. COVERAGE.md
  gives the lines that cite each one, and marks those that the thesis does not cite by label.
- Python packages are locked by hash. Python, TeX and the operating system are recorded in
  [manifest.json](manifest.json) and not pinned. The build cuts off the network only where the
  system allows an ordinary user to do so, and VERIFICATION.md says which case applied. The packages
  can read the user's files.
- Two builds from the same inputs gave the same site digest. The PDF digest varied.
- No CI job runs these commands.
