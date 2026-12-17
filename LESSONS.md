# Phases 0 and 1

The author approved (1) the boundary and charging conventions and (2) the three informal
target statements, reporting less than one active minute for those decisions together.
On 2026-12-15 the author confirmed the RuleAsc charging model after walking through the transition from [1,3] to [2,2]. The pilot produced six curated
records from three source results.

| Task | What the fresh process had to prove | First submission | Reported cost of this call (total authoring cost unknown) |
|---|---|---|---|
| Feasible initial parts | Construct both directions from the definitions, including the singleton case. | Accepted | $0.014980 |
| Alladi repair | Combine finite sets after the supplied `two_iff_head` lemma establishes where part 2 can occur. | Accepted | $0.020114 |
| RuleAsc charged writes | Combine the supplied visit count and block write balance. A hand-selected interface excerpt named the relevant imported lemmas. | Accepted | $0.010378 |
| RuleAsc block writes, review follow-up | Discover and prove the write/visit invariant from the machine and trace definitions. No solution lemmas or hand-selected interface excerpt were supplied. | Rejected | $0.018954 |

## What the experiments measured

The original three successes comprise **one definition-only proof and two lemma-composition
tasks**. The RuleAsc hint was selected with knowledge of the answer. The fourth, separate
attempt used induction on the event traversal. Its proof used deprecated tactic lemmas and
a simplification made no progress under the pinned compiler. The recorded rejection replays.
These results measure completion given a specific context. They provide no estimate of the
success rate for building an unseen generator and proving its correctness end to end.

The original three fresh calls cost $0.045472 at the CLI's reported list price. Two discarded
RuleAsc authoring sessions cost $1.0485752 combined. Including the follow-up call brings
the recorded subtotal to $1.1130012. Codex authoring costs and per-result active author
minutes were unavailable. All four prompts and compiler outcomes are retained separately
from the reference proofs. Every derivative remains in its source family's pilot split.

## What the checks established

- A Python partition enumerator and the interpreter agreed on every ordered visit through
  n=25. The Python listing and Lean also agreed on every write index and visit boundary. At
  n=12, the archived tape has exactly 155 matching marks. The first two initialize the array,
  leaving 153 charged writes for 77 visits. The figure's printed total is 154.
- Under Alladi's gap rule the repaired counting expression agrees with an independently computed
  distinct-odd subset count for 1 ≤ n ≤ 25. The Mathlib-based Lean evaluator was also checked
  through n=10. The proof establishes the counting-expression repair for all n. The literature's
  distinct-odd partition identity remains a separate theorem.
- The isolated `spikes/InnerLoop.lean` experiment compares two proofs of an index/write
  balance invariant. It uses the deprecated Std.Do proof mode on a toy loop. It establishes
  neither a fuel bound nor a comparison with current `Std.WP.vcgen` on RuleAsc.
- The RuleAsc interpreter takes loop-body steps. The source-labelled log records both
  reads (index and value), both charged writes, cursor increments and decrements, visits,
  and the initialization phase. Erasing the extra observations provably recovers the original
  run. For positive n, Lean proves 2p(n) reads, p(n) decrements and p(n)−1 increments.
  The independent transcription compares the entire tagged log through n=25.
- The original failed feasibility proof needed positivity of σ(x) for its two-part witness.
  The generalized theorem splits off x=n first and only needs positive x. For positive n,
  the Alladi membership bridge identifies Mathlib's composition rows with the same IsIRC
  predicate used in feasibility.
- The array model retains the live prefix. A transition to the next iteration can read only the
  last two live parts. Charged write indices are bounded by the size of the generated partition.
  The proof concerns the thesis listing at this abstraction level.
- Each complete proof is checked against the three standard Lean axioms. The only external Lean
  library required by this batch is Mathlib and its locked dependencies. PaperLib's partition
  identities remain candidates for later batches.

**Batch chosen after the pilot.** Prove the fundamental bijection and the Chapter 3 enumeration recurrence, then
reuse them to verify RecGen. These targets extend the feasibility proof and supply an independent
counting implementation. Capture cost telemetry from the start of each proof-authoring attempt.

## IRC counting and RecGen

One bijection supplies both the first-part decomposition and an executable list of all
admissible compositions. Proving membership against the original adjacency predicate and proving
strict ordering let the counter use natural-number addition while the mathematical statements
use finite-set cardinalities. The two-term step needs `m < n`. At `m = n` the only composition
is `[n]`. Substituting the diagonal into the printed step would give 1 on the left and 0 on the
right. The author confirmed the strict-step reading. The thesis derives the two-term recurrence
from the summation. Lean derives the summation from the two-term step. `C_eq_card` identifies
the executable count with the cardinality of any finite set characterized by `Bounded` for
positive m and positive restrictions.

RecGen has a stronger hypothesis than the counter. With σ(1)=10 and σ(x)=1 otherwise, the
compositions of 3 are [2,1] and [3]. The first guard fails, so the listing visits only [3]. For
positive nondecreasing restrictions, Lean proves that the singleton is the only remaining visit
when the guard fails. The original interpreter carried the prefix and remaining cells
separately. In the review revision, `runArray` writes one indexed array and reads its live
prefix at visits. The refinement proof recovers the original prefix and returned suffix after
every call. It establishes sufficient storage and exact visits for all positive bounds m≤n. The
numeric counter evaluates the recurrence directly. At the end of that batch, the bottom-up Tabulate listing and
the RecGen amortised-cost theorem were still indexed targets.

The independent cut-pattern oracle checked 385 counts and 264 ordered visit sequences through
n=11. It covered the unrestricted, ascending, distinct, Alladi and nonmonotone restrictions,
including diagonal and above-diagonal counts. Thirteen historical completions come from four
source results. Seven include a proof construction or induction, four assemble lemmas already in
the supplied prefix, and two evaluate base cases. All records share a development split because
their proof contexts overlap.

All four first authoring proposals, including shared helper construction, were captured before
compiler feedback. Claude Code reported $0.269612 in total at list price, including $0.083398
for the shared enumerator. The prompts supplied the representations, recursion, termination
measures, target statements and proof guidance. The subtotal measures those four provider calls.
Formal design, prompt writing, integration, repair and later review work have no recorded cost.
The set equality `fundamental_image` was added after the model proposals. There were 13 recorded
compiler submissions, six rejections and 94.742 seconds of cumulative process time for those
submissions. Two rejections came from missing compiled imports. The four remaining rejections
reproduce on the final dependency set. These measurements exclude dependency builds, finite
checks and replay. Author review time for this batch has not been measured.

## RecGen constant amortised time (Theorem 4.3)

A single invocation can run the loop many times. The aggregate count gives the thesis bound.
For every successful test, the listing writes a part, calls a child, then increments the
candidate on return. Resuming the caller's loop adds no entry. Each invocation eventually
fails its guard, writes its last part and visits one composition. With C admissible
compositions, Lean proves there are C entries, C−1 successful tests and C failed tests.
The count includes the initial call. When m=n there is one call, no successful tests and
one visit. For ascending parts with n=6 and m=2, the four visits are [2,2,2], [2,4],
[3,3] and [6]. They take four entries and seven guard evaluations.

The author's cost is one unit per invocation, starting with an available array. In Lean,
`invocation_cost` proves that `work 1 0 0` equals C. The weighted variant assigns E, S
and F to entries, successful iterations and failed guards. Its exact cost plus S is
(E + S + F) × C. For this variant each guard's charge covers its evaluation of σ,
and S includes the evaluation in the child-call arguments. These charges assume bounded
arithmetic, array access and evaluation of σ. Initialising the n-cell buffer, building the
Step tree, storing traces and consuming the output carry no charge. On the diagonal an
implementation that charges initialisation must also account for setting up n cells.

Lean proves that erasing the entry and guard events recovers the reviewed array interpreter,
including its final buffer or exhaustion. Event placement against the printed listing was
checked by a separate transcription on 1,366 inputs. The check covers unrestricted
compositions through n=11 and ascending, distinct, Alladi and nonmonotone restrictions
through n=25. For σ(1)=10 and σ(x)=1 otherwise, the run at (12,1) has 13 entries, 12
passed guards and 13 failed guards. The counter gives 146 admissible compositions.
The author accepted the finite check for this correspondence.

One fresh, tool-free submission proved the loop-count invariant from the measured machine,
output projection and statement on its first attempt. The theorem docstring supplied the hint
that a loop continuation inherits one entry from its caller. Its 16.083-second call had a reported
list price of $0.026628. The other three proof records cover erasure, exact counts for the
full execution and Theorem 4.3. All four share one source family and the earlier counting
development split. Three development compiler submissions took 29.154 seconds in total.
The one rejection occurred during integration, after the fresh proof had compiled. Design,
integration and replay costs and author review time are unmeasured. The author approved the invocation cost and requested the wording
clarification in the errata list.

## Chapter 3 Tabulate

The diagonal assignment starts row n with 1. Appending each new value stores the row in
the order n, …, 1, so mathematical column m is at physical offset n−m. The inner-loop
invariant describes exactly the suffix already written. When the guard passes, positivity
puts σ(m) inside row n−m. When it fails, the omitted term is zero by the above-diagonal
count theorem. This proves both branches for nonmonotone restrictions as well. The outer
induction shows that appending a row preserves every previously computed cell.

The author approved correctness for every positive restriction, the triangular domain and
the empty extension at N=0. The thesis also discusses time and space on lines 1078–1081.
The inventory tracks that complexity claim separately as `tabulate-complexity`.
For all six restrictions, exhaustive cut patterns give an independent enumeration
through n=12. The larger check through N=50 evaluates the Chapter 3 first-part sum,
a second formulation of the same recurrence family. It also reproduces the printed distance-two sequence
with minimum first part 2 through n=20.

Three proof records share one listing and development split. The fresh attempt completes
the inner induction given the reversed layout, the suffix invariant, the statement and
three recurrence lemma signatures. The outer induction applies that result row by row.
The boundary lemma applies to lookup on any table, including one built by hand.

Lean 4.36 rejected the first attempt because the project treats deprecated lemma names as errors. With warnings enabled at ordinary severity, the
same submission emits just those warnings and passes the axiom audit. The manifest records
both the strict rejection and its cause. Replacing the two names sufficed for the inner induction.
A later rejected edit concerned the last-row lookup in the outer proof. The reported price
of the single tool-free call was $0.035592 for 18.776 seconds. Five recorded compiler
submissions took 53.034 seconds in total. Integration cost and author review time are
unmeasured.

## Chapter 4 LexMin

For 1 ≤ m ≤ n the singleton [n] always belongs to the bounded set. This gives a
reference minimum for every positive restriction, via the first element of the verified
sorted enumeration. When σ is nondecreasing, the existing RecGen stopping lemma says
that a failed guard leaves only [n]. When the guard passes, prefixing m to the least
admissible tail gives the first element of the enumeration. Equality in the guard takes
that branch. For σ(x)=x+1, LexMin(5,2) returns [2,3] and LexMin(10,2) returns [2,3,5].

The listing keeps the written prefix in an array. Its length is the zero-based index of
the next write. The proof works with an arbitrary existing prefix and bounds the remaining
number of writes by x+y. On a successful guard, the listing writes the old x and subtracts
the newly assigned x from y. Positivity suffices for this loop to implement the recurrence.
For the thesis's nonmonotone restriction at (13,3), the listing and recurrence return [13],
whereas the reference minimum is [5,8]. Through n=13, exhaustive comparison finds seven
disagreements in 91 inputs for that restriction, including one at (13,2) where the first
choice agrees and the tail diverges.

A separate transcription of the listing matches the Lean execution on 1,950 inputs
through n=25. Exhaustive cut-pattern enumeration checks 546 reference minima through
n=13 across six restrictions, including 455 comparisons with the greedy algorithm under
its monotonicity hypothesis. The proof records share the counting development split. The minimum uses the
corrected first-difference order in erratum 4. Uniqueness follows because two distinct
minima would each strictly precede the other.
The fresh proof attempt received the recurrence and two relevant enumeration lemma
signatures. It failed even with ordinary warning severity because it used unqualified
names from the RecGen namespace. The repair qualified those names, updated two deprecated
rewrites and fixed a guard-binder warning in the supplied context. The original prompt
could not pass the strict compiler even with a correct completion. Qualifying only the
two names makes the original proof pass with ordinary warnings. Future proof captures
compile the exact prompt context before contacting the provider. Supply imported lemma
signatures with names that resolve verbatim inside the submitted namespace. The tool-free call
took 12.142 seconds at a reported list price of $0.023426. Five compiler submissions,
including three rejections, took 41.874 seconds. Design, integration and author review
time are unmeasured.

## RuleGen buffer

For unrestricted compositions of 5, the step from [1,1,1,1,1] to [1,1,1,2]
leaves the physical array [1,1,1,2,1]. Comparing only visits would miss an
implementation that erased the last cell. The buffer proof therefore compares the
live prefix with LexMin and the unused suffix with the same positions in the
incoming array. The proof needs positivity of σ. Monotonicity enters later when
identifying the greedy result as the mathematical minimum.

The executable check compares every physical cell against a recursive enumeration
of unrestricted compositions through n=10 and ascending and distinct partitions
through n=25, for every positive first-part bound up to n. It matched 17,253 visits
in 705 runs, including 6,702 reductions in live length measured from the preceding
state (including the two-cell seed). At n=1 the seed itself needs two physical cells.
In the thesis figure for RuleGen(7,1) with σ(x)=x+1, a three-cell buffer suffices.
The test reproduces all five visited array states, ending at [7,4,4] with one live
part. This example exposed the overly strong space assumption in the first proof.
The revised induction reserves one cell for each part of the greedy suffix and
proves the exact new live length. Under monotonicity, `advance_minimum` identifies
the written suffix with the lexicographic minimum.

The four proof records share one partially covered source item. This preparatory
batch records the compiler edits and has no independent first-attempt measurement.

### Lean 4.36 pitfalls from the compiler ledger

- `prefix` is a syntax keyword. Use a name such as `front` for the earlier parts.
- Use `dite_eq_right` for a false dependent conditional. The pinned compiler flags
  `dif_neg` as deprecated and the project treats that warning as an error.

## Lexicographic succession

The proof compares the replacement with every admissible composition larger than the
input. A competitor can first differ before the last pair, in which case the unchanged
front settles the comparison. If it shares the front, its next part must exceed the
old penultimate part a. Keeping a would require a tail larger than the singleton [z]
with the same total z. The mathematical minimum among suffixes starting at a+1 or
higher therefore gives the immediate successor. The argument also preserves a bound
on the first part of the whole composition.

For σ(2)=10 and σ(x)=1 elsewhere, the immediate successor of [1,3] is [3,1].
The greedy suffix for total 4 and lower bound 2 is [4]. This small case exercises
the distinction in the thesis between the abstract succession theorem and its
monotone implementation. Comparing every result with independently sorted cut
patterns through n=12 checked 11,093 successors and 312 terminal singletons
across four restrictions and all positive first-part bounds up to n. The greedy suffix
disagreed on 429 of the 2,525 successors for this restriction and agreed on every
successor for the three nondecreasing restrictions. The nine historical proof records
cover four source items. No separate tool-free attempt was measured.

## RuleGen correctness

Theorem 4.7 proves termination by following the ranks of the compositions.
In Lean, induction on the list of remaining visits gives the same argument.
The first iteration writes the greedy minimum. At each later iteration the
head of the remaining list is the unique immediate successor. When the list
is empty, the current composition must be [n], since every other admissible
composition has a successor. Its live length is one, so the listing exits.

The executable loop calls the fixed-buffer step and accumulates the live
prefix at each visit. The ordered reference enumeration appears only in the
proof. Positivity bounds the length of each output by n, while the seed needs
two writes even at n=1. With the approved capacity of `max(2,n)`, the complete
traces matched 17,253 independently enumerated visits on 705 inputs.

## RuleGen costs

The counted loop records the index and value of each array operand. Replaying
the writes reconstructs the output buffer, including unchanged-value writes.
The last write's position is one past the inner writes, and the cursor balance
gives one fewer increment than decrement across a complete run. An independent
enumerator reconstructed every operand for 17,253 visits in 705 runs. Two
tool-free reviews led to a public erasure proof, operand replay, an explicit
setup-inclusive total, and a test where the restriction is nonmonotone. A third
review found no further issue in the code it received. Four isolated source
completions passed the axiom audit, and strict replay reproduced three rejected
compiler submissions. The recorded compiler timings measure replay of the
saved authoring snapshots.

## Terminal and nonterminal compositions

The recurrence proof handles compositions of length at least three by bounding
the sum of the first three parts. The thesis explicitly considers only the
two-part case. Applying the displayed recurrence at a base case would give
two terminal compositions for unrestricted (n,m) = (2,1), where there is
only one. The finite-set definitions also recover the 5 terminal and 10
nonterminal distinct partitions in the thesis figure for n = 12.

The terminal batch contributes five isolated source completions, and the
feasibility and generation definitions contribute seven. Their reviews remain
pending with the author. The terminal authoring trace stores public tool
actions, edits and compiler outcomes. Its proof records retain the attempted
kernel decision on the partitions of 12 and the explicit enumeration that
replaced it.

## Chapter 3 identity table

For each of the thirteen rows, the Lean evaluator compares the signed restriction
count with a list of ascending partitions filtered by residue and multiplicity.
A separate coin-change calculation matched all 365 positive totals. Eleven
rows run through 25. The two signed repairs run through 45 to include
four-part cases. The first incorrect values are −1 at n = 1 for Alladi and
n = 2 for the last Göllnitz row, where both congruence counts are 1.

## Accelerated generation and the Chapter 5 identities

LexMin′ records its actual return line. AccelGen separates the two visit lines
and compares their ordered outputs with the terminal and nonterminal filters.
The kernel proof gives 2T reads and 2C−1 charged writes. The 396 independent
small runs exercised all positive first-part bounds through 11 and six
restrictions, including a step function.

The Chapter 5 floor-sum identity has a direct induction on the enumeration
recurrence. The terminal-count proof also passes through the Chapter 4
recurrence. At n = 4 the two tail sums each equal one; the printed intermediate
expression gives zero for both. Preserving that witness distinguishes an
incorrect intermediate calculation from the valid equality of the sums.

The RuleDesc result connects the partition sum to two observations of the
listing. Its global proof counts trailing ones in bounded partitions. A
separate transition lemma identifies the summand with the number of copies
inserted in that step. The new live length minus the old live length, plus the
number of trailing ones, gives that same summand. The recorded compiler edits
include four unsuccessful submissions for these proofs.

RecDesc required a different kind of source repair. Independent enumeration
detects a stale cell in the printed run at n = 6. A transcription of the
printed listing and a transcription with the leaf restoration share control
flow, so the invocation theorem applies to both. A correct count alone cannot
certify that the values handed to the visitor are partitions.

For Chapter 5 the differential checker compared 55,769 visits across the
printed and repaired recursive descending runs, RecAsc, RuleDesc, AccelAsc
and AccelDesc, for positive totals through 25. A coin-change calculation
supplied partition numbers, and the independent partition lists determined
visit order, terminality and cursor frequencies. The checker compared charged
and setup-inclusive writes separately. AccelDesc's singleton fault was also
exercised on three buffer sizes.

At n = 12, counting the archived circle marks independently reconciles the
printed figures with the executors. Each entry below is a read/write pair.
The write column for the tape includes initialization.

| Generator | Figure caption | Marks in the archived tape | Charged by the theorems |
|---|---:|---:|---:|
| RuleAsc | 154 / 154 | 154 / 155 | 154 / 153 |
| RuleDesc | 271 / 271 | 259 / 271 | 259 / 270 |
| AccelAsc | 35 / 154 | 35 / 154 | 35 / 153 |
| AccelDesc | 77 / 119 | 110 / 129 | 110 / 117 |

The eight counts of marks agree with the physical totals in the formal
executors. The caption totals come from the two figures in Chapter 5.
[Archived tapes](thesis/graphics/algorithm-traces) · [Succession rule figure](thesis/gap/gap.tex#L1752) · [Accelerated figure](thesis/gap/gap.tex#L2921)

## From the three pilot results to the chapter inventory

The chapter inventory has 123 source IDs. At the start of this continuation, 28 had a formal
result, one had a partial result and 94 had only an index entry. There are now 112 formalized
items, eight with bounded checks and three with partial results. These counts use source IDs.
A helper, an alternative proof or another evaluation of the same identity does not increase
the source count. The new readings are pending author review.

| Measurement | Pilot | Subsequent chapter work |
|---|---|---|
| Source yield | Three author-approved source results and six curated records | Every previously index-only item now has evidence. The continuation received no new author approvals. |
| First submission | Three of three original prompts accepted, including two that supplied proof lemmas. A separate RuleAsc invariant prompt was rejected. | The development sessions include library search, compiler feedback and earlier lemmas. Only separately identified fresh attempts support a first-submission measurement. A pooled first-pass rate is unavailable. |
| Failed submissions | One fresh RuleAsc invariant attempt has a reproduced rejection. Two discarded authoring sessions have cost telemetry. | The RuleDesc summation alone has four rejected edits that can be replayed. The stale RecDesc leaf at total six and the AccelDesc singleton fault are counterexamples to printed listings. Neither is a compiler rejection. |
| Human time | Under one active minute for the initial conventions and three readings together | Active author time was not recorded. The grouped decisions remain open. |
| Proof origin | Definition-based induction, a set-count repair and composition of verified program lemmas | Direct induction for the floor sum, transition and operand proofs for generators, Mathlib for Euler’s equality, and FormalPapers for both Rogers–Ramanujan identities. |

The two Rogers–Ramanujan rows use the thesis's own list counters, including their zero-total
behavior. Lean identifies the gap predicate with FormalPapers’ predicate on ordinary partitions,
then specializes the two imported cardinality theorems. Their guarded axiom checks return
only `propext`, `Classical.choice` and `Quot.sound`. The Alladi and Göllnitz signed repairs
still leave the universal residue-class equalities open. The third partial item is RecDesc's
average invocation count. Its exact ratio and strict bound are formalized, while its asymptotic
error estimate is outside the plan.

The normal Lake package built the Rogers–Ramanujan dependency with its upstream warning
settings. The full library audit covered 3,941 thesis declarations. A separate optional run
of the standalone `leanchecker` program terminated with a segmentation fault before producing
a result. The retained evidence records the successful Lean builds and axiom checks and the
failed standalone run separately.

## Replay yield and cost of the continuation

The 17 batch proof-task files contain 193 completions for 101 distinct source IDs. A source
can contribute a main theorem and several supporting lemmas. The original six pilot records
are separate. Of the 43 proofs in the first worked-example export, all replayed, but one
question imported a theorem with exactly its own statement. The final export keeps the other
42. The regression check rejects the retired prompt, and the original submission remains
available in commit `6f62481`.

| Derived record | Count | Verification |
|---|---:|---|
| Numeric question | 60 | Independent enumeration, Lean evaluation and a kernel-checked claim about the count, minimum or listing |
| Statement | 104 | Source reading linked to its declarations and review scope |
| Critic | 20 | Counterexample, correction or recorded decision, with the kind of evidence stated per item |
| Augmentation | 30 | Includes 21 subgoal exercises checked both with a hole and with a verified completion |
| Verified program | 11 | Listings run in Lean, in addition to the pilot's RuleAsc record |
| Evidence index | 85 | Classification of published attempts, reviews and compiler ledgers |

The numeric generator initially produced the right numbers under evaluation but could not
prove them by reducing the library's well-founded recursion. A structurally recursive
enumerator and a proof of its equality to the original enumeration made the numeric claims
checkable by the kernel. The tests also change an answer and a claim independently and check
that each is rejected. In the nine questions about the length of a minimum composition, the
answers now take seven distinct values.

The CLI reported **$112.7165143** across the 38 numbered review requests and 21 public
authoring or review streams added since `a132d93`. Each session's final cumulative price
is counted once. Ten streams or calls ended with a provider error. One other call returned a
tool request without a verdict, and a follow-up supplied the review. This subtotal excludes
coordinator usage, VM time and author effort. Proofs from these development sessions had
access to earlier results, so the subtotal does not estimate a cost per blind success.

The blueprint distinguishes proof coverage from acceptance of a reading. Nine source items
meet its full acceptance criteria, and eight of those also carry a linked-proof mark. All
15 historical approvals that covered Lean statements were recompiled. Fourteen still match
the current statement and definition digests. The other three of the 18 historical approvals
cover readings only. [Coverage and approval scope](blueprint/COVERAGE.md)

The complete default validator ran in a clean checkout at `1b7fada`. It checked 528
records in 32 files with zero structural errors, and all 25 replay groups passed.
The corpus and blueprint regression suites passed 62 and 108 tests, respectively.
