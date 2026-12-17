# Thesis post-training

The Lean project formalizes the mathematics, generators and operation counts in Chapters 3–5
of *Encoding Partitions as Ascending Compositions*. The [chapter inventory](inventory/chapters.json)
links each source passage to its formal result or bounded check. [DECISIONS.md](DECISIONS.md)
collects the readings awaiting the author. [LESSONS.md](LESSONS.md) reports proof origins,
independent checks and the available cost measurements.

## Build the thesis

Use elan and the committed Lake manifest. Mathlib and FormalPapers are pinned by commit.
The two Rogers–Ramanujan rows use the latter's partition-cardinality theorems. The project
audits transitive axioms across the compiled library. The cache preparation command fetches
the Mathlib modules needed by the thesis and builds the external partition theorems.

~~~sh
python3 tools/prepare_cache.py
cd lean
lake build Thesis
lake env lean -DwarningAsError=true CheckThesis.lean
lake env lean -DwarningAsError=true CheckRogersRamanujan.lean
~~~

## Evidence and replay

The [blueprint coverage report](blueprint/COVERAGE.md) distinguishes author review from proof
coverage. The [draft errata](errata/ERRATA.md) link the source passages, counterexamples,
repairs and decisions. The [dataset guide](datasets/DERIVED.md) describes the proof tasks,
numeric questions, program records and public review traces.

From the repository root, run the complete corpus validator after building the library.
It replays the records against their pinned contexts. To rebuild the HTML and PDF, use the
rendering dependencies in the [blueprint guide](blueprint/README.md).

~~~sh
python3 tools/validate_datasets.py
python3 tools/build_blueprint.py --build --pdf
python3 tools/build_blueprint.py --check
~~~

## Reproduce the pilot

Use uv, Python 3.10+ and elan with `lean` and `lake` on PATH. From the repository root:

```sh
cd lean
lake exe cache get Mathlib.Combinatorics.Enumerative.Partition.Basic \
  Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
lake build Thesis.Algorithms.RuleAscLog Thesis.IRC.Alladi
cd ..
uv run tools/check_pilot.py
uv run tools/validate_datasets.py --pilot-only
uv run tools/validate_datasets.py --check-current
```

Lake uses the committed Lean 4.36.0 toolchain and Mathlib lock. The finite checks compare
Lean's interpreter to an independent enumeration, including all 155 marks in the original
RuleAsc write tape. Dataset replay runs Lean on each task's saved context and checks its
expected outcome and axiom dependencies. No model credentials are required for replay.

The [dataset format](datasets/SCHEMA.md) describes the records and historical attempts.
Run `uv run tools/export_pilot.py` to regenerate the curated JSONL. The [project plan](PLAN.md)
covers the full thesis.

To collect a **new** model attempt, `uv run tools/attempt_pilot.py feasible.proof` writes a
JSON record to stdout. This optional command uses the signed-in Claude Code account. The
historical attempts are already included in the offline validation above.


The historical validator builds the pilot's pinned Thesis modules in a temporary project.
A digest-checked source archive supports squash merges and shallow clones. Locked third-party
packages can share the local Lake cache. Each submitted proof compiles into a fresh module.
A second Lean process imports it and checks the transitive axioms directly. The separate
`--check-current` command compares the named definition bodies and theorem signatures
in the working tree with the proposed baseline for direct author review.

For a machine-only proof attempt, run `uv run tools/attempt_pilot.py ruleasc.block_writes > attempt.jsonl`.
Run `uv run tools/validate_datasets.py --attempts attempt.jsonl` to verify its classification.
The default capture uses a hint-free context. Pass `--historical` on an original target
to repeat its exact published prompt. The archived proof-mode experiment can be run from
`lean/` with `lake env lean spikes/InnerLoop.lean`.

## IRC counting and RecGen

The [chapter inventory](inventory/chapters.json) indexes 98 statement environments and 25
additional targets. The [batch manifest](inventory/counting.json) links the source claims,
frozen definitions and statement-review status. Lean proves both Chapter 3 recurrences
and verifies the sequence of visits emitted by the Chapter 4 RecGen listing.

After the Lake build above, run the independent finite checks and replay from the repository root.

```sh
uv run tools/check_counting.py
uv run tools/replay_counting.py
uv run tools/replay_counting.py --check-current
```

To reproduce the inventory, pass the path to `scripts/tex_outline.py` from formal-papers
commit `6fbdced1be1cb1154052f19f5ca64052e32dc819` to
`uv run tools/extract_inventory.py PATH --check`. The extractor verifies both the outliner
and thesis sources before comparing the generated inventory.

## RecGen constant amortised time

Theorem 4.3 charges one unit per invocation, including the root. For C admissible
compositions, Lean proves the event trace has exactly C entries. Generation starts with
an available array. Initialising it, constructing the Lean control tree and consuming the
output carry no charge. Erasing the entry and guard events provably recovers the earlier
interpreter's visits and final array. A separate Python transcription checks where those
events occur in the printed listing on 1,366 finite inputs, including nonmonotone early
exits. The author approved this scope. [Lean cost convention](lean/Thesis/Algorithms/RecGenCost.lean)
and [review decisions](inventory/recgen-cost.json).

After building Lean, compare full traces to the Python listing and replay the four proofs
and the fresh attempt against pinned imports.

```sh
uv run tools/check_recgen_cost.py
uv run tools/replay_recgen_cost.py --check-current
```

## Chapter 3 Tabulate

Tabulate fills a triangular array one row at a time. Lean proves that every read succeeds,
that row n contains exactly n entries, and that looking up column m returns Cσ(n,m) for
1 ≤ m ≤ n. This includes positive restrictions that decrease. Coordinates outside the
triangle are absent, and N=0 gives an empty table. [Implementation and correctness proof](lean/Thesis/Algorithms/Tabulate.lean) · [Author-approved statement](inventory/tabulate.json)

For all six restrictions, the checker independently enumerates compositions from cut
patterns through n=12. It also compares cells through N=50 with the Chapter 3 sum over
first parts, which belongs to the same recurrence family as Tabulate.

After the Lake build, check the executable tables and replay the proof records.

```sh
uv run tools/check_tabulate.py
uv run tools/replay_algorithm.py tabulate --check-current
```

## Chapter 4 LexMin

LexMin fills an array from left to right to construct the least admissible composition
of n with first part at least m. Lean verifies the greedy recurrence and its iterative
implementation for positive, nondecreasing restrictions on positive parts. Every least
element under the corrected order in erratum 4 equals the recurrence value. The exhaustive
reference minimum also applies when the restriction decreases. [Implementation and proof](lean/Thesis/Algorithms/LexMin.lean)

After the Lake build, compare the listing with cut-pattern enumeration and replay the
proofs against their pinned source contexts.

```sh
uv run tools/check_lexmin.py
uv run tools/replay_algorithm.py lexmin --check-current
```

## Shared enumeration lemmas

The enumeration branch, empty and stop lemmas moved from RecGen to
[Thesis.IRC.EnumerationSteps](lean/Thesis/IRC/EnumerationSteps.lean). The
[migration record](inventory/migrations/enumeration-steps.json) pins the digests of each
changed file before and after the move. Batch manifests keep their historical digests.
`--check-current` verifies the recorded source changes and the exact package-lock extension
for the two Rogers–Ramanujan rows. It audits the current module against its imports and
compares the compiled declarations with the earlier ones. To compare the whole library, run

```sh
uv run tools/test_source_migration.py
uv run tools/source_migration.py
```
