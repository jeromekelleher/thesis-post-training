# Derived records

These files reuse the published proofs, ledgers and evidence. Proofs stay in each batch's
`tasks.jsonl`. The records quote only short statements and the thesis lines they concern.

| File | Contents |
|---|---|
| `numeric/items.jsonl` | 60 questions with one integer answer |
| `statement/derived.jsonl` | Thesis text paired with the Lean statements of each ledger target |
| `critic/derived.jsonl` | Flawed claims with a witness, a Lean refutation and the faithful statement |
| `augmentation/derived.jsonl` | Specializations, generalizations, worked instances, alternative proofs and subgoal exercises |
| `verified_program/derived.jsonl` | Listings with their Lean implementation, correctness and cost theorems |
| `evaluation/evidence_index.jsonl` | How each recorded attempt, review and compiler ledger ended |

`numeric/manifest.json` and `evaluation/derived_manifest.json` pin the Lean modules used, their
digests, the commit which holds them (`formal_revision`), the commit of every other export input
(`inputs_revision`) and the digest of each output. Replay uses the working tree while it matches
the pinned modules, and otherwise rebuilds the pinned commit.

## Regenerate

Commit the Lean modules, ledgers, approval pins, task files, evidence and generator code first.
The export refuses uncommitted inputs. Both tools verify the new records in Lean before they write
anything, and neither needs the other's output to be committed.

```sh
uv run tools/numeric_items.py --export
uv run tools/derived_records.py --export
uv run tools/validate_datasets.py
```

Export again after changing any of these inputs.

## Validate

`tools/validate_datasets.py` runs `tools/corpus.py`. It checks every file without Lean, then runs
each batch's replay tool, one at a time. Only a run which ends with `COMPLETE` validates the corpus.

- `tools/corpus.py --structure-only` and `--only NAME ...` end with `PARTIAL`. Their exit code
  covers only the checks which ran.
- Every file in the table, both manifests and `tasks.jsonl` for each ledger must exist. No replay
  is skipped because its file is missing. Unknown files under `datasets/` are errors.
- `tools/corpus.py --jobs N` runs several replays at once. Each can use a CPU and several gigabytes.
- `tools/test_corpus.py` holds the regression tests.

The replayed code is trusted. It comes from this repository's history, and Lean can run programs
while it elaborates. The checks find drift and mistakes. They are no sandbox for proofs from an
untrusted source.

## Numeric questions

The restrictions are x+d, x+d+[condition], rx and ⌊γx⌋+1 for rational γ. Each (σ, n, m) carries a
single question, because related quantities such as C and 2C−1 reveal each other. Totals start at
26, where most rows of the published identity table have ended. For its longer rows, the export
checks that no published count is an item's answer or the count behind it. Questions ask for the
number of compositions, the number of terminal compositions, the length of the least composition,
or the reads and charged writes of RuleGen and AccelGen.

Python finds each answer by listing the compositions and running a transcription of the algorithm.
Lean then evaluates `verifier.evaluate`, which is the verified counter or the logged run, and
checks `verifier.claim` as a theorem with the standard axioms. The claim concerns the mathematical
count or the actual run. `verifier.proof` is not complete alone. `numeric_items.lean_source` supplies
the facts it uses about σ and a step-bounded enumeration which the kernel can evaluate, proved equal
to the one in the library. `numeric_items.reward(item, response)` scores a bare decimal integer.

The nine minimum-length questions span seven distinct answers. The verifier records cross-split
exposures from its imported library separately from the prompt.

Give a solver only the `prompt` field. The answer and the verifier belong to the scorer.

## Splits and exposure

Every record follows the split of its source family, and an unregistered family is an error. The
Alladi questions and the feasibility generalization therefore stay in `pilot`. The splits `pilot`
and `counting-development` are both published, so neither is held out. Evidence may also be
`provenance-only`, which keeps it out of prompting and training.

`exposes` lists the families of another split which a record shows through its quotations, question
sources, context or imports. A split named in `HELD_OUT` in `tools/split_registry.py` makes any such
crossing an error. The test goes by declaration and family. It also rejects a context which states
the target in the same words under another name, but not an equivalent theorem in other words.
The initial worked-example export included `Thesis.Examples.partitions_five`, whose exact answer
was already imported as `Thesis.PartitionTheory.ascending_five`. The current proof tasks omit it.
The earlier export remains in Git at `6f62481`, and the regression check rejects its saved context.
The Lean declaration remains linked to its thesis passage.

Evidence rows state their split, and the opening request does so for an authoring stream. Files from
before that rule are listed by digest in `split_registry.py` and cannot change without stating one.

`exposure` is `public-development` for every record with a committed answer or proof. These records
cannot measure unaided performance. `blind` marks only past attempts in the evidence index, where a
model without tools received a fixed target. `BLIND_ATTEMPTS` in `tools/derived_catalog.py` names
each batch's attempt by file, line and digest, and the pilot's attempts are matched by prompt digest.
No retry or review inherits their outcome. The thesis and Mathlib are public, so prior exposure
remains possible even there.

## Review and evidence status

`review.status` is `approved by thesis author` only if `blueprint/approvals.json` pins an approval
for every declaration that the record cites, with the same statements and definitions. A statement
record also needs the same batch, target and reading. `approvals` lists what was approved and any
limit on its coverage, and `pending` names the rest.

`decision.status` reports a decision only if the cited ledger note gives an author, an outcome and a
date. Other notes are quoted and stay pending. A Lean check or a model review changes neither status.

A statement record names the published task behind each declaration. Without one, `task` is null and
`proofs.status` says so.

The evidence index keeps rejected attempts, empty responses and provider errors apart. A provider
error is never a rejection. `outcome: response recorded` means a model review exists and implies no
verdict.

A critic record's `witness_check` says how the witness was confirmed. `repair.evidence` is `proved`
only for a theorem. For the Göllnitz row, the repaired formula has a finite check only. A record with
`expected: annotation` corrects wording or an index and has no Lean refutation. It cites the ledger
note which describes the correction.

An augmentation's `evidence` says whether Lean proves the stated relation. An editorial link joins
declarations which are each proved, while the relation between them is a curator's judgement.

A subgoal exercise stores the position of a `have` proof in a published completion. Replace that
range with `sorry` to obtain the exercise. The removed text is the answer.

RuleAsc has no derived program record because its record is already in the pilot.
`tools/derived_catalog.py` holds the curated links.
