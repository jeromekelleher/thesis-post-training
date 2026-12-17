# Plan: Post-training data from "Encoding Partitions As Ascending Compositions" (Kelleher, 2005)

## Context

The goal is to turn the formal content of the PhD thesis (`thesis/`) into Lean 4 / Mathlib
formalizations with complete proofs, and to collect everything produced along the way as
mathematical post-training data. The point is **to learn how mathematical post-training data is
made, using a domain the author knows well**. New results are not the aim. Decisions so far:

- **Scope:** all three layers: (a) the pure mathematics, (b) correctness of the algorithms,
  (c) exact read/write operation counts.
- **Prover:** Claude Code agents working in this repo against Mathlib with compiler feedback. Their
  full trajectories, including failures, are kept as data.
- **Consumer:** a learning exercise first. Use simple JSONL with provenance, and treat a written
  "lessons learned" as a first-class output. Defer HF packaging and licensing.

The thesis suits this well. Chapters 3–5 (`irc/irc.tex`, `girc/girc.tex`, `gap/gap.tex`)
contain 98 items across the following environments: 19 definitions, 22 theorems, 12 lemmas, 7 corollaries,
14 line-frequency lemmas (one combines two lines), 12 read/write-count theorems and 12 algorithms. The mathematics uses finite
combinatorics, induction and floors. The proof effort for program invariants and exact costs is still unknown. The author can also
judge whether a formalization is faithful, which is the hardest step in autoformalization
pipelines. Chapters 1, 2 and 6 (`intro`, `litrev`, `cfw`) and the empirical timing tables are out of
scope for formalization.

**First milestone.** Take the feasibility theorem, an identity-table repair and RuleAsc through
author review, proof, record extraction and replay by a fresh consumer. Use the measured cost
per accepted source result to choose the next batch. The full three-layer inventory stays in scope.

## State of the art this plan draws on (as of late 2026)

- **Pipelines are formalize, then filter by compiler, then check semantics.** Examples: Lean Workbook, Numina-ATF,
  StepFun-Formalizer and CriticLean/FineLean. Compilation is cheap. Checking that a formalization is
  *faithful* is the bottleneck, so the author reviews each batch before its proofs enter the dataset.
- **Several kinds of data, not only statement→proof pairs.** These include autoformalization pairs, informal↔formal
  proof alignment, tactic-state/next-tactic pairs, compiler-error→repair pairs, critic data
  (faithful vs. misformalized) and RL items with verifiable rewards.
- **Verified code is a separate genre** (VERINA, CLEVER). Each item is a spec, an implementation and a
  correctness proof. Agentic provers now come close to saturating the proof part, so the
  *specification* is where the value lies. Layers (b) and (c) here fall into this genre.
- **Blueprints** (`leanblueprint`) link LaTeX statements to Lean declarations with a
  dependency graph. The thesis is LaTeX already, so this fits naturally.
- **Prior Lean work to reuse:** Mathlib `Nat.Partition`, `Composition` (with card = 2^(n−1)), `List.Lex`,
  and Euler's distinct-equals-odd theorem in Mathlib `Archive/Wiedijk100Theorems/Partition`.
  For Rogers–Ramanujan, compare the PaperLib statements below with the Lau–Lee–Ono development (arXiv 2607.01544).
- **Contamination:** the thesis and the derived paper (Kelleher & O'Sullivan, arXiv 2009) are
  public. Use fresh attempts on held-out families to assess record usability. Report possible prior
  exposure, including to published library proofs, alongside any accuracy measurement.

## Reuse from DeepMind Formal Papers

The reference snapshot is `6fbdced1be1cb1154052f19f5ca64052e32dc819`. The root repository
contains PaperLib and tooling. The period repositories contain standalone paper packages.
Keep a single thesis Lake package. Match the Lean and Mathlib versions when importing PaperLib
(the snapshot uses v4.36.0 for both), commit the dependency lock, and fetch cached builds.
[Package configuration](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1c/lakefile.toml)

| Resource | Application to the thesis |
|---|---|
| TeX outliner | Run the pinned tool on each chapter file explicitly. The top-level scan missed chapters 3–5. Separate scans found 72 items. Extend extraction for the 13 `lineFrequencyLemma`, one `twoLineFrequencyLemma`, 6 `totalReadsTheorem` and 6 `totalWritesTheorem` environments, expanding their generated labels from `thesis/definitions.tex`. Use the resulting 98 environments as a coverage check and add table rows or claims in prose separately. [Outliner](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1c/scripts/tex_outline.py) |
| Part multiplicities | Specialize `Nat.Partition.partCountSum_eq_sum_card_partition` at part size 1 and reindex to obtain the total number of ones, ∑_{j<n} p(j). Transport it across the ascending-composition equivalence. Record this as a library specialization. [Lean theorem](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1c/PaperLib/Combinatorics/Partition/PartMultiplicity.lean#L400) |
| Rogers–Ramanujan | Bridge ascending lists with σ(x) = x+2 to `Nat.Partition.IsGapTwo` via `isGapTwo_iff_sort_getElem` on descending sorted parts. For the second row, also transport the minimum-part bound of 2. Then apply `card_rogersRamanujan_first` and `card_rogersRamanujan_second`. The declarations were inspected in source. Build the bridge and audit its dependencies before marking either row proved. [Lean module](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1c/PaperLib/NumberTheory/QSeries/RogersRamanujanPartitions.lean) |
| Metadata and audits | Adapt the source-to-declaration annotations and the compiled declaration comparison to preserve reviewed statements. Audit transitive axioms per exported theorem. PaperLib's default audit accepts tagged axiom-backed megatheorems, so apply the thesis allowlist under Verification. [Annotations](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1c/annotations/PaperLib/Combinatorics/Partition/PartMultiplicity.jsonl) · [KernelCheck](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1c/scripts/KernelCheck.lean) · [Axiom audit](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1c/scripts/Axioms.lean) |

## Inventory of formal content

`inventory/chapters.json` indexes all 98 statement environments and 25 additional source targets.
It records source spans, tiers, candidate references and links to existing Lean declarations.
Each batch ledger pins its reviewed or proposed reading, source revision and definition hashes.
The pilot uses `inventory/results.json` and the counting batch uses `inventory/counting.json`.
Keep the review decision and active review time with the batch. The blueprint, errata view
and dataset mappings can use the chapter index's stable source IDs.

| Group | Thesis items (labels) | Tier |
|---|---|---|
| IRC basics (Ch3) | def-composition, def-interpart-restriction, def-sirc/nirc, C(n,m), feasible initial part; lem-n-feasible, lem-x-feasible-forward/backward, the-feasible-initial-parts, the-sirc-bijection, lem-conditional-restriction-functions-nondecreasing | easy |
| Enumeration (Ch3) | the-nirc-sum, the-nirc (2-term recurrence), alg-tabulate (DP = recurrence); worked examples (σ = 1, x, x+1, x+2, GG, Schur, rx); OEIS table values | easy–med |
| Generation theory (Ch4) | lex order def, lexmin, lexsucc; the-contiguity-of-feasible-initial-parts, cor-nondecreasing-n-feasible, lem-a_k-1-can-be-increased, the-lexsucc, the-lexmin | medium |
| Terminal theory (Ch4) | def-terminal/nonterminal; lem-nonterminal-lexmin-two-parts, the-nonterminal-lexsucc, the-ntirc | medium |
| General algorithms (Ch4) | RecGen, LexMin, RuleGen, LexMin′, AccelGen: correctness theorems, lem-lexmin-terminal-nonterminal; line-freq lemmas; reads/writes (2C, 2C−1, 2T, 2C−1); CAT | hard |
| Partition identities (Ch5) | the-nac-iter, the-ntac-iter, floor lemmas, lem-ascending-tail-ones, the-ntac / cor-ntac (T = p(n)−p(n−2)), cor-nnac (#{2x>y} = p(n−2)); the-ak-pn (Σ⌊(x+y)/(x+1)⌋ identity + odd-sum corollary); "#1s in all partitions = Σ_{j<n} p(j)"; Ruskey lem-ti-alg-rec-desc-ndcf; p(n−1) < p(n) | medium |
| Partition algorithms (Ch5) | RecAsc, RuleAsc and the optimized AccelAsc (compare each listing with its general generator), RecDesc (Ruskey), RuleDesc, AccelDesc (Zoghbi–Stojmenović): invocation counts p(n)+p(n−1), reads/writes (e.g. Σp(x)−n, 2p(n)−p(n−2)−2, p(n)+p(n−2)−2); eqn-sum-pn-m-n′ | hard |
| Out of scope / stretch | Asymptotic corollaries (O(n^{−1/6}), Hardy–Ramanujan / Odlyzko); timing tables; identity table (Rogers–Ramanujan, Göllnitz–Gordon, Schur, Alladi): full proofs are a stretch goal, finite checks for n ≤ N are in scope | stretch |

**Tabulate complexity.** The verified listing executes N(N−1)/2 inner iterations and stores
N(N+1)/2 count cells. For positive N this gives a quadratic time bound when evaluating σ,
adding counts and indexing an array have a fixed per-iteration budget. The space bound
counts cells. [Lean proof](lean/Thesis/Algorithms/TabulateCost.lean) · [Thesis, lines 1078–1081](thesis/irc/irc.tex#L1078-L1081)

**RuleGen correctness.** `Thesis.RuleGen.advance_refines` verifies a single iteration on the
existing buffer. The two reads select the last live pair and the inner loop overwrites it
with the greedy suffix. Room for the resulting live prefix suffices, including in the
three-cell example for RuleGen(7,1). Under monotonicity, `advance_minimum` proves
that the suffix is the lexicographic minimum. Theorem 4.4, equation (4.1), p. 83,
quantifies over every σ from positive integers to positive integers (Definition 3.2,
p. 46). `Thesis.LexSucc.successor_correct` proves that abstract succession rule, and
`advance_successor` proves that the fixed-buffer step realizes it under monotonicity.
Theorem 4.7, p. 89, is formalized by `Thesis.RuleGen.correct`. The seed uses the
author's `max(2,n)` physical cells and produces the minimum on its first iteration.
The loop then follows the ordered enumeration through the final visit [n].
The logged execution proves the exact decrement and increment frequencies, 2C reads and
2C−1 charged writes for C visits. The two setup writes are recorded separately.
[Lean proof](lean/Thesis/Algorithms/RuleGenCost.lean) · [RuleGen analysis](thesis/girc/girc.tex#L1030-L1086)
The enumeration branch, empty and stop lemmas are in `Thesis.IRC.EnumerationSteps`.
LexMin and the listing machine import them without a generator, and `Thesis.RecGen` keeps
its earlier names. [Migration record](inventory/migrations/enumeration-steps.json)

### Candidate errata and review evidence

Keep the original text, proposed reading and author decision. A false statement can yield a
counterexample record. A bad cross-reference or a gap in a proof needs a different annotation.

1. Ch3 identity table (Alladi, σ = x+6+[x even]): the formula `C(n,2) − C(n,1) + C(n,3)` should be `C(n,1) − C(n,2) + C(n,3)`.
   For the Göllnitz row the candidate is `C(n,2) − C(n,3) + C(n,4)`. At n=1 for Alladi and n=2
   for Göllnitz, the printed expressions evaluate to −1 over the integers and the target counts
   are 1. Independent enumeration matched both proposed repairs for 1 ≤ n ≤ 25. Reproduce the
   witnesses in Lean and distinguish the proof of the counting-expression repair from the full
   partition identity in the cited literature.
2. Multiplicative restriction σ(x) = ⌈γx⌉ + [⌈γ⌉ = γ] fails for non-integer rational γ when γx ∈ ℤ
   (γ = 3/2, x = 2). The correct form is σ(x) = ⌊γx⌋ + 1.
3. In the Göllnitz–Gordon feasibility example, the "or x = n" case is dropped.
4. The author approved the following correction to Definition 4.1. The first differing index may be the last
   common position, so the bound should be `t ≤ min(k,l)`. Recursion on the tails also
   requires equal heads. For example, [1,2] precedes [3] among unrestricted compositions
   of 3. LexMin uses this reading through Lean's `List.Lex (<)`. Positive parts prevent
   a proper-prefix tie at equal total. `Thesis.LexSucc.lt_iff_first_difference` proves
   equivalence with the corrected indexed definition for compositions of the same total.
5. Lemma 4.1, proof, p. 82. The author approved correcting the printed witness
   from `a_{k−1} + a_{k+1}` to `a_{k−1} + a_k`. The input ends at `a_k`, and the
   corrected sum merges the last two parts as used later in the proof. [Thesis proof](thesis/girc/girc.tex#L604-L616)
6. lem-nonterminal-lexmin-two-parts: `M(m,m)` should be `M(n,m)`.
7. cor-alg-rec-desc-cat: `1 + p(n)/p(n−1)` should be `1 + p(n−1)/p(n)`.
8. lem-mx-leq-n…: the inequality `n/m ≤ ⌊n/m⌋` is the wrong way round.
9. RuleDesc listing: `d_q` should be `d_k`. the-ntac-iter's proof cites itself instead of the-ntirc.
10. Proof gaps (the statements are probably fine): the-ntirc only argues about 2-part compositions. The
    induction ranges in the-ntac are `3 < n'` (it should be `≤`), with implicit side conditions.
11. Theorem 3.4 prints the two-term step for m ≤ n. The author confirmed the step for positive m < n, with the separate diagonal value C(n,n)=1. At m=n the two recursive terms both vanish.
12. Theorem 4.3, proof, lines 507–509 of `girc.tex`. The author approved clarifying “The cost of each invocation of RecGen is constant”. Count each invocation once. An invocation can run several iterations, and each successful iteration can be charged to the child it starts. This gives constant amortised generation work per output.

## Lean design decisions

- **Project.** Use a pinned Lake project in `lean/` with modules under `Thesis/IRC`,
  `Thesis/Generation`, `Thesis/Algorithms` and `Thesis/Partitions`. Import PaperLib modules where
  a reviewed bridge needs them.
- **Core encoding.** Represent a composition of positive n as a nonempty list of positive naturals
  summing to n. Use σ : ℕ → ℕ with `∀ x, 0 < x → 0 < σ x`, adding monotonicity on positive
  inputs where required. This admits σ = id. Define `IsIRC` by adjacent-part inequalities.
  Prove that membership in the computable `ircs σ n m` is equivalent to `IsIRC` together
  with a first part at least m, using list pattern matching for the head condition. Check
  singletons, m=n, m>n and both monotone and nonmonotone restrictions where admissible.
- **Partitions.** For positive n, bridge ascending compositions to `Nat.Partition n` and unrestricted
  compositions to `Composition n`. Use `List.Lex (· < ·)` for ordering. Define p on integer
  indices by zero below zero and the Mathlib partition cardinality otherwise, including p(0)=1.
  Coerce n to ℤ *before* subtracting 2 in p(n−2). Review T(1)=1 and T(2)=1 with the author.
- **Generators.** Specify the exact lexicographically ordered, duplicate-free visit sequence.
  Prove the functional generator produces it. Model the imperative listing with its array, live
  prefix, locals, program counter and visit events. For a fuelled run, distinguish halting from
  exhaustion and prove a sufficient fuel bound for every admissible input. Prove valid array
  indices and that the visits of the halted run equal the specification.
- **Cost model.** Label array read/write events by source instruction and phase. Keep initialization
  in the raw trace and project to the operations charged by the theorem. Local-variable updates
  and observing a visit are uncharged. Derive totals from events and line frequencies. State the
  constant-cost assumption on evaluating σ when deriving constant amortised time.
  RuleAsc at n=12 is the calibration case. Its tape contains 155 write marks, including two
  initialization writes. The theorem gives 2p(12)−1 = 153 charged writes. The figure prints 154.
  Record all three observations and review the caption discrepancy.
  [Tape](thesis/graphics/algorithm-traces/rule-asc-w.tex) · [Listing, theorem and figure](thesis/gap/gap.tex)
- **Specializations.** Reuse general correctness via equality of visit sequences. AccelAsc caches y
  across iterations, reducing AccelGen's 2T reads to T. Prove the optimized listing's costs on
  its own events. Model the descending listings independently.
- **Finite checks.** Compare executable statements with independent enumeration on small inputs and
  record witnesses for failed claims. Use bounded samples of σ for quantified statements. Scale
  exhaustive cases to the number of outputs, especially for unrestricted compositions.

## Data products

Use one JSONL schema per kind. Each record carries a stable ID, source-family ID, approved
statement revision, exact source/dependency revisions, allowed context, expected outcome and a
reference to the evidence needed to replay it.

1. **Autoformalization pairs:** informal statement (thesis LaTeX + required definitions) → Lean statement.
   Up to three variants per item: verbatim, cleaned and corrected.
2. **Proof items:** Lean statement + imports/context → complete proof, aligned with the thesis's informal proof
   (this supports both proof translation and proving).
3. **Tactic-level data:** (goal state, tactic, next state) extracted from the finished proofs with a tracing
   tool (LeanDojo-v2, Pantograph or `lean-training-data`; tested against the pinned toolchain in the pilot).
4. **Agent trajectories:** cleaned Claude Code sessions (from `~/.claude/projects/...` transcripts,
   with paths and emails scrubbed), with compiler-error → repair pairs extracted.
5. **Critic / statement-repair data:** record the flawed statement, domain-valid witness,
   proposed repair and its proof status. Export a repaired proof item once proved. Pair deliberate
   near-miss misformalizations with faithful ones.
6. **Verified-program items (VERINA-style):** pseudocode listing → Lean spec, implementation, correctness
   proof and op-count proof.
7. **Verifiable-answer RL items:** parametric computational questions (e.g. C_σ(n,m), T_σ(n,m),
   op counts for given σ, n), with answers checked by Lean `#eval`. Generated across σ families
   (x+d, x+d+[cond], rx, ⌊γx⌋+1) and deduplicated for diversity, so they do not become bulk filler.
8. **Augmentations:** specializations and generalizations, decomposition of big proofs into sorry-filled subgoal
   exercises, and *alternative proofs*. Examples: direct bijective proofs of the p(n−2) and Σ⌊(x+y)/(x+1)⌋ identities
   alongside the thesis's algorithmic proofs.

Capture replay inputs from the **first session**. Save the pre-edit commit and a reconstructible
patch or file snapshot for uncommitted changes, the Lake manifest and toolchain, file prefix and
imports, model/tool versions and configuration, tool actions, diagnostics and outcomes. Keep
failed and discarded attempts linked to the source ID. Scrub paths, credentials and unrelated
transcript content in derived records, then replay the scrubbed versions.

| Consumer task | Replay criterion |
|---|---|
| Formalization and proof | Elaborate against approved definitions. Check statement fidelity against its reviewed revision. Supply only the pre-declaration context for proving, excluding the target, solution aliases and later declarations that give the answer. Check the completed proof's transitive axioms. |
| Tactic or compiler repair | Reconstruct the exact pre-step file and goals. Run the tactic and compare resulting goals, or reproduce the recorded error and then check the repaired edit. A diagnostic-only example passes when it reproduces its expected failure. |
| Critic or subgoal exercise | Check the witness satisfies the hypotheses and refutes the original conclusion. For annotation-only issues use the author decision. Keep exercise holes in the prompt and independently verify a completed answer. |
| Program or computational answer | Replay the program proof and measured event projection, or recompute the expected numeric answer from the verified evaluator. Compare selected small cases to an independent enumerator. |

Group variants, alternative proofs, tactic steps, repairs, trajectories and generated siblings by
source family before assigning splits. Keep held-out answers out of prover inputs and retrieval.
Report unique accepted source results as well as derived record counts. Use the pilot to estimate
yield and cost before projecting totals for the thesis.

## Repo layout (new top-level dirs, leaving `thesis/` untouched)

```
PLAN.md  LESSONS.md
inventory/chapters.json       # chapter inventory and source IDs
inventory/results.json        # reviewed pilot ledger
inventory/counting.json       # counting batch targets and definition hashes
errata/ERRATA.md
blueprint/                    # leanblueprint, built from thesis LaTeX + \lean{} tags
lean/                         # Lake project `Thesis`
tools/                        # uv-run Python: tex extraction, dataset builders, validators
datasets/<kind>/*.jsonl  datasets/SCHEMA.md
```

## Phases

0. **Set up the pilot.** Pin Lean, Mathlib and the tools used for the pilot. Check available disk,
   fetch build caches, enable goal-state access and exercise the transcript capture and replay path
   on a small proof. Review σ's domain, nonempty compositions, p at negative indices and the cost
   convention with Jerome. Freeze the approved statements and definitions for the first batch.
1. **Deliver three pilot results.**
   - Prove `the-feasible-initial-parts`, including the singleton case, and replay a statement/proof
     pair and a tactic step.
   - Use the Alladi row for a critic and repair pair. Prove the printed formula fails at n=1.
     Prove that removing compositions whose first part is 2 yields the repaired expression for
     the restricted objects. Check separately the identification with distinct odd partitions.
   - Verify RuleAsc's visits and termination, then prove the exact bound of 2p(n)−1 charged writes. Compare the hand-written
     state machine and `Std.Do`/`mvcgen` on a representative loop before scaling. Reconcile the
     n=12 tape with the charged writes and export a verified-program item.
   - Have a fresh prover attempt the pilot items with only the allowed context. Measure first-pass
     success, independent replay success, review minutes, agent cost and discarded attempts per
     accepted source result. Fix capture or modeling failures, then choose the next batch from
     these measurements.
2. **Inventory and review in batches.** Complete the chapter-level extraction and review candidate
   dependencies. For each batch Jerome checks definitions, statements, boundary examples and
   divergences against the thesis. Lock the approved versions. Changes to a reviewed definition
   or statement reopen review of the affected dependents. Extract and replay each batch as it lands.
3. **Follow proof dependencies.** Complete Chapter 3 enumeration and Chapter 4 generation theory.
   Develop LexMin, RecGen, RuleGen, LexMin′ and AccelGen with correctness and cost proofs, then
   justify their relationship to the ascending listings. Use the RuleAsc inner-loop frequency lemma
   before the thesis proof of `the-ak-pn`. Interleave Chapter 5 terminal identities, the count of
   ones, Ruskey's recurrence and the descending generators according to the reviewed graph.
   Differential-test visit sequences and operation counts with an independent Python implementation.
4. **Identity extensions.** After the partition bridge is available, attempt both Rogers–Ramanujan
   rows via PaperLib and Euler's distinct/odd identity via Mathlib. Keep finite evidence and
   universal proofs separately identified. The other table identities and the open question
   around eqn-sum-pn-m-n′ are stretch work. Asymptotics and empirical timings stay out of scope.
5. **Consolidate and write up.** Rebuild the datasets, errata and blueprint from the inventory.
   In `LESSONS.md`, compare pilot and later batches by source-result yield, rejected statements,
   first-pass and replay success, review time, agent cost, and proof origin. Record which changes
   improved the pipeline and where the evidence is specific to this thesis.

On the planned 4-core, 15 GB VM, use at most two simultaneous Lean workers, each in its own
worktree. Merge inventory updates by stable source ID.

## Verification

- A clean checkout of the pinned Lake project builds. Compare exported statements and the public
  definitions they use with their author-approved baseline, including definition bodies. Run
  `#print axioms` or its programmatic equivalent on each complete proof. Accept only `propext`,
  `Classical.choice` and `Quot.sound` among transitive axioms. Reject `sorryAx`, native evaluation
  axioms and PaperLib megatheorem axioms in that export.
- Every in-scope item has the evidence appropriate to its kind, including approved definitions,
  completed proofs, or an explicitly bounded finite check for a table row. List open, deferred and
  out-of-scope items with reasons. The blueprint shows actual coverage and reviewed dependencies.
- A halted run emits exactly the expected visits. Its charged events agree with an independent
  implementation through n=25 for partition generators. For unrestricted compositions, record
  smaller exhaustive ranges and use counting checks at larger n. Include the n=12 tape reconciliation.
- `uv run tools/validate_datasets.py` checks schemas, split integrity and permitted imports, then
  replays each record from its saved context against its expected outcome. Rebuild the blueprint
  and compare its source IDs and proof status with the inventory.
