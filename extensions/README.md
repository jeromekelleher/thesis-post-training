# Extensions

Results that go beyond the thesis, as a standalone Lean project. It depends on Mathlib and not
on `../lean`.

Theorem 5.6 of the thesis sums ⌊(x+y)/(x+1)⌋ over the partitions of n, where y is the largest
part and x the second largest. Here it follows from a bijection, which applies to every class of
compositions with a suitable interpart restriction σ.

## Results

Apply the succession rule to a composition l, stop after j of the parts it inserts, and add up
what is left. As l and j vary, this gives every composition in the class except [n] exactly once.

| Result | Declaration |
|---|---|
| The bijection, with its inverse `unfill` | `fillEquiv` |
| It is onto for all n and m exactly when σ(x) ≤ σ(x+1) + 1 | `surjective_iff_dipsByOne` |
| With every inserted part kept, the map is the lexicographic successor (σ nondecreasing) | `fill_isSuccessor` |
| The rule writes 2C(n, m) - 1 parts in total, including the first composition | `sum_written` |
| The general form of Theorem 5.6 | `sum_written_pairs` |

For a class with C(n) members, 2C(n) = 1 + ∑ L(x, y), with x = 0 for a single part:

| Class | σ(x) | L(x, y) | Declaration |
|---|---|---|---|
| All partitions | x | ⌊(x+y)/(x+1)⌋ | `partitions_sum` |
| Distinct parts | x+1 | ⌊(√((2x+1)² + 8(x+y)) - (2x+1))/2⌋ | `distinct_sum` |
| Rogers–Ramanujan | x+2 | ⌊(√(x² + 4(x+y)) - x)/2⌋ | `rogersRamanujan_sum` |
| 2-Hickerson | 2x | ⌊log₂(⌊(x+y)/(x+1)⌋ + 1)⌋ | `hickerson_sum` |

`partitions_pred` is the form p(n) = 1 + ∑ ⌊(y-1)/(x+1)⌋. `table_sum` gives the general identity
for the restrictions in all thirteen rows of the Chapter 3 identity table.

The total 2C - 1 is particular to interpart restrictions. The ten partitions of 10 into odd
parts need 25 writes, not 19, because merging two odd parts leaves the class.

### The tree and terminal compositions

Call l the parent of every composition it gives. This makes the class a rooted tree with root
[n], in which l has μ(l) children, so ∑ μ(l) = C(n, m) - 1 counts its edges. The leaves are as
numerous as the terminal compositions of Definition 4.5, which answers the question left open
after Theorem 4.11 of how T relates to C.

| Result | Declaration |
|---|---|
| The class is a tree, and l has μ(l) children | `graph_isTree`, `card_children` |
| T(n, m) is the number of leaves | `T_eq_leaves` |
| T(n) counts the compositions with y ≤ σ(x+1) | `T_eq_card_last_two` |
| T(n, m) = C(n, m) - C(n-r-1, m) for σ(x) = rx + d | `T_affine` |

### Generating functions

F_m(z) = ∑ z^(number of parts) q^(sum), over the compositions in the class with first part at
least m, including the empty one. Write F for F_1. The thesis leaves the generating function of a
general class open.

| Result | Declaration |
|---|---|
| F_m = F_{m+1} + z q^m F_{σ(m)}, and the coefficients of F_m(1) are C(n, m) | `gf_step`, `C_eq_sum_count` |
| det(1 - zT) F = det(1 + zU) modulo q^(M+1), with T, U the M × M matrices of steps that keep and break the rule | `det_mul_gf` |
| F_σ(z) F_σ*(-z) = 1 for nondecreasing σ, where σ*(y) is the least x with σ(x) > y | `gf_mul_dual` |
| σ** = σ for nondecreasing σ with positive values | `dual_dual` |
| The closed form for σ(x) = rx + d | `affine_coeff` |
| F(1) = ∏ 1/(1 - q^(1 + r + ⋯ + r^(j-1))) over j ≥ 1, for σ(x) = rx | `hickerson_product` |
| The continued fraction for F_m / F_{m+1} | `ratio_mul_prod` |
| If σ is nondecreasing, σ(x) ≥ x and σ(p) = p, then F_m (1 - zq^p) is F_{p+1} times the polynomial for parts below p | `gf_fixed` |
| If σ is nondecreasing and x < σ(x), then F(z) = ∏ (1 + z r_k), where r_k is an integer power series q^(σ^k(1)) (1 + O(q)) | `formal_product` |
| (1 - q)(F(1) - 1) = q + ∑ W_a q^(S(a+1, j) - a) over a ≥ 0 and j ≥ 2 | `successor_identity` |

In the last row W_a is the series for the words that end in a, W_0 = 1, and S(c, j) is the sum
c + σ(c) + ⋯ with j terms. It holds for any σ with positive values, and it is the generating
function of the succession rule.

The duality exchanges σ(x) = x with σ(x) = x + 1 (`dual_id`), which is Euler's pair of products for
partitions and distinct partitions. It exchanges all compositions (σ = 1) with single parts
(σ = ∞, `dual_one`).

### Euler products

Fix 0 < q < 1 and a nondecreasing σ, with values in ℕ∞ (the value ∞ allows no next part). Let
f_k be the sum of q^n over the compositions of n with k parts.

| Result | Declaration |
|---|---|
| There are summable α, β ≥ 0 with (∑ f_k z^k) ∏ (1 - β_i z) = ∏ (1 + α_i z), where the sum converges absolutely | `euler_product_count` |
| If x < σ(x) for all x, then ∑ f_k z^k = ∏ (1 + α_i z) for all z | `euler_product_of_lt` |
| If σ(x) ≤ x for all x, then the right-hand side is 1 | `euler_product_of_le` |
| With finitely many letters and x < σ(x), the zeros are real and negative | `aeval_poly_ne_zero` |

For partitions and distinct partitions the α_i and β_i are the powers of q. In general they are not,
and these theorems only show that they exist.

## Layout

- `note.tex`, `note.pdf`: how the model fits the classical theory of partitions, with short proofs
  and a table of the Lean names. It also covers results that are not formalised, and says which.
- `Extensions/SuccessorBijection.lean`: the bijection and the general identities
- `Extensions/SuccessorSums.lean`: the closed forms for each class
- `Extensions/SuccessorTree.lean`: the tree
- `Extensions/TerminalCount.lean`: terminal compositions and leaves
- `Extensions/WeightedWords.lean`: determinant form and duality on a finite alphabet, for any weights
- `Extensions/GeneratingFunction.lean`: the generating function as a formal power series
- `Extensions/FormalFactors.lean`: one formal factor for each term of the greedy chain
- `Extensions/SuccessorSeries.lean`: the generating function of the succession rule
- `Extensions/RealRooted.lean`: the generating polynomial of a strict class has only real zeros
- `Extensions/EulerProduct.lean`: the infinite products
- `Extensions/Background/`: definitions and lemmas copied from `../lean` at commit c2d415c on
  the branch `batch/thesis-continuation`, with the root namespace renamed. Each section names its
  source file. Later changes in `../lean` are not picked up.

## Build

```sh
cd extensions
lake exe cache get
lake build
lake env lean CheckExtensions.lean
```

The last command checks that only Lean's standard axioms are used.

To rebuild the note, run `latexmk -pdf note.tex`.
