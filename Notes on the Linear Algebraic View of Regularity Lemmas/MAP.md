# Correspondence to the pinned paper

All page numbers below are printed page numbers. In [the versioned PDF](https://arxiv.org/pdf/2505.18740v2) the cover is followed by printed page 1. The extracted statement locations are recorded in `source.json`. The elaborated Lean declarations and the definitions used to interpret them can be inspected in `evidence/statements.txt`.

Throughout, ε is a strictly positive real number. Write R(ε) for ⌊1/ε²⌋, L(0) = 0, L(i+1) = L(i) + f(L(i)), and T(0) = 1, T(i+1) = 2^T(i). Thus T(h) has h twos. The expressions R and L are `Notes.rounds` and `Notes.steps`. The source gives a natural-indexed recurrence with a real index in the bounds. Flooring that index is valid because the number of updates is strictly below 1/ε². For ε greater than 1 the zero-step case applies. All upper bounds are uniform in the dimensions.

## Matrices and arbitrary atom sets

A is an arbitrary finite real matrix, possibly rectangular or of zero dimension. B denotes the output, D = A − B the residual, and F the Frobenius norm. Rank is mathlib's matrix rank over ℝ. Write P(k,D) and C(k,D) for maximum Frobenius length of a line projection onto a direction of rank and cutrank at most k, respectively. Every row in this table includes the stated error at most εF(A).

| Result | Page | Lean declaration | Size and controlled error |
| --- | --- | --- | --- |
| 1 | 2 | `Notes.theorem1`, `Spectral.theorem1` | rank(B) < 1/ε². P(1,D) and the largest singular value |
| 2 | 3 | `Notes.theorem2`, `Spectral.theorem2` | For every positive integer k, rank(B) < k/ε². P(k,D) and the square root of the sum of the first k squared singular values |
| 3 | 4 | `Notes.theorem3`, `Spectral.theorem3` | For every f from ℕ to ℕ there are k ≤ L(R(ε)) and B of rank ≤ k. P(f(k),D) and the corresponding singular-value expression. The paper requires nondecreasing f and this proof allows all f |
| 4 | 6 | `Notes.theorem4` | cutrank(B) < 1/ε². C(1,D) |
| 5 | 6 | `Notes.theorem5`, `Fidelity.top_cut_as_tests` | For every positive integer k, cutrank(B) < k/ε². C(k,D). The printed integer quantifier requires the repair below |
| 6 | 6 | `Notes.theorem6` | For every f from ℕ to ℕ there are k ≤ L(R(ε)) and B of cutrank ≤ k. C(f(k),D) |
| 12 | 15 | `Notes.theorem12` | Any real inner product space, arbitrary subset of atoms, any input vector and any f. Some k ≤ L(R(ε)) permits a combination of at most k atoms. The supremum for f(k) atoms on the residual is at most ε times the input norm. No completeness, dimension or spanning hypothesis |

* `Geometry.values` represents a projected vector Q by the equation ⟨D,Q⟩ = ⟨Q,Q⟩ and membership in the budget. This is orthogonality of the residual to Q. The vector Q = 0 is always allowed. `Fidelity.all_directions` proves the independent test against every permissible M using |⟨M,D⟩| ≤ t‖M‖ for a nonnegative threshold t. The absolute value in §4.2 agrees with the nonnegative length of the projection. For a negative one-entry matrix the projection has positive length.
* `FiniteMax.norm_frob`, `FiniteMax.rank_max` and `FiniteMax.cut_max` establish the norm identification and attainment of both finite suprema. `Spectral.spectral_test` constructs a rank-k-or-less projection with exactly the required singular-value mass, including zero padding beyond the domain dimension. Each spectral theorem uses the witness from the corresponding projection theorem.
* A cut direction is the 0/1 indicator of S × T. Empty sides only contribute the zero vector. The inductive `Cost` predicate counts additive leaves with arbitrary real coefficients. `Fidelity.cost_iff` proves equivalence to a list of length at most k. `Fidelity.singletons` proves the mn upper bound. `Fidelity.rank_iff` proves that `Cut k B` is equivalent to minimum cutrank at most k. For a nonspanning atom set the predicate can be false for every k, as intended.
* Theorem 5 as printed permits k = 0. This would require a nonnegative cutrank strictly below zero. `Fidelity.zero_impossible` proves the obstruction. Positivity exactly recovers the nontrivial range. Theorems 3, 6 and 12 still allow f(k) = 0 and k = 0.
* Theorem 12 uses the atom norm from the preceding paragraph of the paper, interpreting the square glyph there as the generic atom restriction.

## Finite graphs

G is a finite simple undirected graph with n vertices. The ordered count sums the adjacency indicator over S × T. Each internal edge of S ∩ T contributes twice, as in the paper's matrix multiplication. `Fidelity.ordered_edges` proves equality with a filtered Cartesian product count. Partitions are finite sets of pairwise disjoint nonempty sets covering all vertices. All sums over pairs include both orders and diagonal pairs.

For U,V write d(U,V) for the minimum over real c of the maximum of abs(e(S,T) − c · card(S) · card(T)) over S ⊆ U and T ⊆ V. See `Notes.disc`, `Notes.minimum` and `Notes.worst`. Both extrema are attained, including on empty blocks. A pair is irregular exactly when d(U,V) > ε · card(U) · card(V).

| Result | Page | Lean declaration | Quantifiers and bound |
| --- | --- | --- | --- |
| 7 | 8 | `Notes.theorem7`, `Fidelity.graph_estimator` | n > 0. A partition with ≤ 4^(1/ε²) parts and one real c per ordered block pair. For all S,T the absolute error against the sum of c(U,V) · card(U ∩ S) · card(V ∩ T) is strictly below εn² |
| 8 | 9 | `Notes.lemma8` | Any collection of k disjoint subsets, any matrix A and any B constant on those ordered blocks. The sum of d is ≤ n C(k²,A−B). No cover or nonemptiness needed. Take A equal to the adjacency matrix for the paper |
| 9 | 10 | `Notes.theorem9` | Every graph, including n = 0. Partition size ≤ T(4R(ε)). Sum of d ≤ εn² |
| 10 | 11 | `Notes.theorem10` | n > 0. Partition size ≤ T(4R(ε²)). Total area over irregular pairs < εn² |
| 11 | 12 | `Notes.theorem11` | n > 0. Positive k and common size d. Pairwise disjoint equal-sized parts with k ≤ T(5R(ε²/4)+1). Their complement has size < εn. At most εk² ordered pairs among those k parts are irregular |

The strict signs in 7, 10 and 11 are impossible at n = 0. The left sides are nonnegative and the thresholds would be zero. No lower bound on n beyond positivity occurs. In 11 the exceptional set may be empty. `Fidelity.exceptional_complement` characterizes it pointwise. The height in 11 equals 5⌊16/ε⁴⌋+1, hence is ≤ 81/ε⁴ for 0 < ε ≤ 1.

## Graphons

Theorem 13 on printed page 15 is `Notes.ContinuousCase.theorem13`. Its input is a measurable real-valued function on the unit square, everywhere in [0,1]. The theorem covers symmetric graphons and even drops symmetry. The unit interval and its square use mathlib's measurable spaces and Lebesgue volume. The cells and test subsets are measurable. The finite partition covers the whole interval pointwise and all cells are nonempty. Cardinality is at most T(4R(ε)). The sum of discrepancies over ordered pairs is at most ε. Each discrepancy uses the integral over S × T and the product of the two volumes. `Notes.ContinuousCase.graphon_extrema` proves that each supremum is a greatest element and the infimum is a least element. The stronger `Completion.theorem13` permits an almost everywhere measurable input with range conditions only almost everywhere, and arbitrary Lebesgue null-measurable test subsets. It proves both the bound and literal extrema under these conventions. Its partition still consists of measurable sets covering pointwise.
