# Pilot records

Each line of `<kind>/pilot.jsonl` is one JSON object. JSONL files use UTF-8. The six records
share stable IDs and three source families. The `pilot` split keeps every derivative with
its source. The two revision fields identify the historical thesis and formalization.

| Field | Meaning |
|---|---|
| `id`, `kind`, `family`, `split` | Record identity, replay mode and evaluation grouping. |
| `source_revision`, `informal` | Source commit and verbatim LaTeX at the inventory span. The separate `reviewed_target` gives the agreed mathematical reading. The repaired row also has an `alignment` note. |
| `formal_revision`, `context` | Lean commit, source path, number of prefix lines, and SHA-256 of those lines including line endings. The inventory also pins source files, toolchain and dependency lock. |
| `declaration`, `statement`, `completion` | Qualified target name, exact theorem header and proof term. A proof consumer receives only the prefix and the statement followed by `:=`. |
| `expected` | Success criterion for the finished proof or for the rejection/repair sequence. |

Proofs elaborate in fresh processes. Tactic records also replay the named step and compare both
goal snapshots. Compiler repairs include the rejected proof term and the observed diagnostic.
Critic records contain the counterexample values and link to the proof of the repair. The program
record embeds the listing, complete Lean module sources, toolchain, dependency lock,
termination, visit and cost proofs. Its machine-only subtask includes the definition-only
prompt and the reference proof. The historical top-level completion is the cost corollary.
The validator audits supporting declarations in a separate process from the consumer proof.

`evaluation/capture.json` preserves the actual failed feasibility edit and compiler observation.
`evaluation/fresh_attempts.jsonl` preserves the exact isolated prompts, returned proof terms,
outcomes, model settings, timings and reported costs. The first attempts preceded migration to
Lean's module header. The inventory pins those exact historical prompts by digest. Replay checks the target against the frozen declaration.
`evaluation/authoring_attempts.jsonl` records two unsuccessful external authoring sessions as
tool-event summaries. These summaries contribute to the cost denominator.


`evaluation/machine_attempt.jsonl` holds the separate definition-only program attempt.
New attempts store the model as a string, full usage, exact prompt, candidate, normalized
client version, measured latency and cost, and the observed acceptance and diagnostic.
A successful historical row's omitted diagnostic denotes the empty string. The validator
reclassifies each compiler result. The three original prompts retain their original hashes.

The historical source ZIP contains the pinned Lean inputs for offline replay when Git no
longer retains the original commit. Whole-file hashes authenticate the archive. Current
definition-review hashes cover named declaration bodies and target signatures.

## Counting and RecGen records

`counting/tasks.jsonl` contains thirteen historical completions for four source claims. Each completion
includes its leading whitespace. Append the separator ` :=` and then the completion to
the stored declaration header in its exact prefix. All derivatives share the
`counting-development` split. Review decisions and definition hashes are in
`inventory/counting.json`. Run `uv run tools/replay_counting.py --export` to regenerate
the records, or omit the flag to check their contents and transitive axioms in fresh
Lean processes.

`counting/evidence/authoring.jsonl` stores each provider's submitted prompt, proposed module,
duration, token usage and reported price. `compiler.jsonl` records the compiler input as a
character splice against the preceding submission for that module, both hashes, timestamp,
elapsed seconds, exit code and diagnostics. Replay checks the first snapshot against the
model proposal, the final snapshot against the source file, and each portable rejection
against Lean. A missing compiled import is recorded as an environment observation.

The counting task field `proof_role` describes the completion as a proof, lemma assembly or
base case given its prefix. Use `uv run tools/replay_counting.py --check-current` to check
the named definitions and signatures in the working tree, including the shared-array
implementation. Historical replay retains the original interpreter and compiler evidence.
To collect an additional tool-free authoring proposal with a signed-in Claude Code account,
run `uv run tools/capture_counting.py TARGET < prompt.txt >> new-attempts.jsonl`. A failed
provider call records its outcome and any reported usage before returning an error.

## RecGen cost records

`recgen-cost/tasks.jsonl` uses the counting proof format and development split. It contains
four completions from Theorem 4.3. The manifest in `inventory/recgen-cost.json` records the
pre-edit commit, formal revision, historical source hashes, author decisions and fresh-attempt
outcome. The final compiler snapshot preserves the new module even after a squash merge.
Replay builds only the two imported modules and their dependencies before submitting each
completion in a separate Lean process. The fresh attempt uses its exact recorded prompt, including the hint in the theorem docstring.
Run `uv run tools/replay_recgen_cost.py` for historical replay, add `--check-current` to
verify the reviewed module hash and dependencies and audit its current theorems. Use
`--export` to regenerate the four historical completions with the updated reading.

## Tabulate records

`tabulate/tasks.jsonl` contains the inner-loop induction, outer-loop induction and
out-of-domain lookup proof for one Chapter 3 algorithm. Its manifest pins the compiler
inputs and author decision. The shared algorithm replay tool checks the original failed
submission and the three accepted completions in their pre-declaration contexts. Use
`uv run tools/replay_algorithm.py tabulate --export` to regenerate them.

For algorithm batches, `fresh_attempt.accepted` is the outcome under the pinned strict
compiler policy. A rejected attempt carries a `rejection.kind`. For
`warnings_as_errors`, replay compiles the identical submission again with ordinary warning
severity, audits the resulting theorem, and compares the emitted warning messages with
`rejection.warnings`. Tabulate records both deprecated lemma names. The pilot attempt
format also supports this field. Its RuleAsc machine attempt has `proof_check_failed`
because the proof check also fails with ordinary warnings. Older pilot attempts can be
replayed from their original diagnostics.

## LexMin records

The LexMin module supplies proof records for three source items, the definition of the
minimum, the recurrence theorem and the iterative correctness theorem. Each record points
to its own thesis span. The fresh attempt at `greedy_first` used a pre-declaration context
with a guard-binder warning. Its manifest pins that original prefix by digest, and replay
recovers it from the first compiler submission. The accepted completions use the final
prefixes. Run `uv run tools/replay_algorithm.py lexmin --export` to regenerate the records.

For proof completions use `uv run tools/capture_counting.py --proof TARGET < prompt.txt`.
Before contacting the provider, capture elaborates the supplied module and statement with
a temporary proof hole. The strict compiler must report exactly the hole at the named
target. Capture records the successful check in `context_preflight`. The check runs
automatically for prompts ending in `:=`. Use `--preflight-only` to run it locally.
The LexMin historical prompt predates this check. Its original compiler input remains
part of the evidence for its rejection.

The standalone LexMin listing is a fourth inventory target. Its `loop` and `run` definitions
and the two uniqueness theorems are included in the current-module audit. Seven historical
completions still map to the other three source items.

## Source migrations

`inventory/migrations/enumeration-steps.json` records one compatibility change to the current
sources. `files` maps each path to its SHA-256 before and after, with a null `before` for the
new module. `before_revision` is the commit holding the earlier sources. `renamed` pairs each
old theorem with the new one of the same type, and `reproved` lists every theorem whose proof
term changed. The record approves nothing on the author's behalf. Historical replays ignore it
and use the digests and revisions in their own manifests.

## RuleGen buffer records

`rulegen-buffer/tasks.jsonl` contains four supporting proofs for a single iteration
of the Chapter 4 listing. The source family is `alg-rule-gen` in the counting
development split. The compiler ledger reconstructs the edits, including the
rejected submissions and the original proof with the worst-case space bound. The revised
proof of the exact bound incorporates the proof supplied in the PR review. This batch
has `fresh_attempt: null` because it has no separate tool-free prover submission. Run
`uv run tools/replay_algorithm.py rulegen-buffer --check-current` to rebuild the
pinned imports, replay the completions and audit the current module. The full
generator correctness theorem has its own inventory entry.

## Lexicographic successor records

`lexsucc/tasks.jsonl` contains nine proof completions for the successor definition,
the penultimate-part lemma, the succession theorem and the RuleGen listing.
The singleton record cites the remark following the definition. The reference
function uses the mathematical minimum. The greedy specialization belongs to
the succession theorem and the buffer step belongs to the listing. The
`proof_role` field identifies the two prefix inductions and the five proofs
that assemble earlier lemmas. The uniqueness and corrected order proofs are
included in the current-module audit. The first two compiler submissions used the LexMin import
at `initial_context_revision`. The final two submissions import the RuleGen module
from the merged PR #8 at `pre_edit_revision`. All four snapshots are reconstructible
from the compiler ledger. This batch has no independent tool-free attempt.
Run `uv run tools/replay_algorithm.py lexsucc --check-current` to replay and audit it.

## RuleGen correctness records

`rulegen/tasks.jsonl` contains five proof completions for Theorem 4.7. The
initialization, single-step and termination records point to the corresponding
parts of the printed proof. The span for `trace_suffix` includes both branches
of the rank induction. Its successor branch is also the source for the
`advance_next` record. The manifest also links the executable entry point
to Algorithm 4.3. The compiler ledger records the initial recursive trace and
the subsequent accumulator implementation with two explicit seed writes. This
development batch has no separate tool-free first-attempt measurement.

Run `uv run tools/replay_algorithm.py rulegen --check-current` to replay and
audit the proofs. After `lake build` in `lean/`, run
`uv run tools/check_rulegen_buffer.py` from the repository root to compare
the complete visit sequences and the underlying array steps with an independent
enumeration.

The RuleGen cost batch keeps tool-free adversarial reviews in
`datasets/rulegen-cost/evidence/reviews.jsonl`. The prompt and response are the
public texts exchanged with the reviewer, with model, CLI version, duration
and reported cost. These are development records for the RuleGen source family.
The compiler ledger separately labels strict replay of saved authoring inputs.

The terminal, accelerated and partition-mathematics authoring streams retain
public actions and source edits in execution order. Each tool result references
its call by step number. Compiler output is filtered to diagnostics and build
outcomes. The review JSONL records separately preserve the prompt and public
response. An empty provider response is recorded as an unsuccessful review.

## Public cross-family review sessions

The continuation's `evidence/reviews.jsonl` files retain the prompt as presented
to the reviewer, its public response, the model identifier, elapsed time and
the provider's reported list cost. Authoring traces retain public tool actions,
file edits, selected compiler diagnostics and the final response. These files
exclude private reasoning and provider session credentials. A review may cover
several source families and reveal their solutions. Such material is provenance
for a public development corpus and cannot serve as blind evaluation input.

`partition-algorithms/evidence/ruledesc-compiler.jsonl` reconstructs four
failed RuleDesc summation proofs by applying each stored edit in order.
`python3 tools/check_partition_repairs.py` re-elaborates them against the
imports pinned by the partition-algorithms ledger and checks the expected
diagnostic. The completed proofs of the sum and the transition are separate
items in that ledger.
