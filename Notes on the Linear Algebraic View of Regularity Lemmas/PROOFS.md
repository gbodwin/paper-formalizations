# Proof guide and repairs

## The common approximation step

For a residual D and a permitted direction M, use the projection Q = ⟨M,D⟩ M / ⟨M,M⟩. The zero direction gives zero. The condition ⟨D,Q⟩ = ⟨Q,Q⟩ includes every such projection. Conversely, a nonzero Q satisfying this condition is the projection on its own line. All budgets are closed under real scaling. `Geometry.test` proves the correlation inequality even at zero. `Geometry.pyth` establishes the exact reduction of squared residual.

The proof by contradiction in `Geometry.greedy` maintains a strict potential inequality after every positive number i of updates. If the required bound fails at a scheduled budget, some projection has length strictly above ε times the original norm. This follows from the defining property of a supremum. Add that projection and subtract its squared length from the potential. The inequality would contradict nonnegativity after R(ε)+1 steps. The initial state is treated separately, so a zero input does not lead to cancellation by zero.

The schedule at step i is L(i). Query f(L(i)) and bound the next cost by L(i+1). This matters when f can decrease. Plugging the actual cost into f and then replacing that cost with an upper bound would require monotonicity. The scheduled budget proves exactly the existential conclusion, where B can have cost strictly less than k. Constant f equal to the desired top-k parameter directly gives cost at most ik with i < 1/ε². No inequality bounding a general top-k cut norm by √k times the first cut norm is assumed.

For ordinary rank, `linear` uses the inclusion of the range of a sum in the sum of the ranges, and subadditivity of finite dimension. For cutrank and general atoms, `Cost.add` concatenates decompositions. `Fidelity.cost_iff` supplies the explicit list equivalence. `FiniteMax.cut_iff` independently identifies each finite cutrank budget as a finite union of spans. This gives closedness. The linear budget is closed by lower semicontinuity of rank. Orthogonality confines the projected vectors to a compact ball and the Frobenius norm attains its maximum there.

In `Spectral.spectral_test`, T is the residual matrix acting on Euclidean space. Take an orthonormal eigenbasis of T* T in decreasing eigenvalue order. Sum the outer products (T vᵢ) vᵢᵀ for the first min(k,dimension) eigenvectors. The matrix has rank ≤ k, its inner product with the residual equals its own squared Frobenius norm, and this common value is the sum of the first k squared singular values. This proves the direction needed to obtain all three singular-value conclusions. The reverse inequality is unnecessary here.

## From matrices to partitions

`labels` assigns two membership bits per rectangle, pairing label types on addition. A decomposition with j leaves produces at most 4^j labels. `refine_cut` keeps only nonempty fibers and chooses a representative to define each coefficient. The order or minimality of the decomposition has no effect on the cardinality bound. `representation` partitions both sums and obtains the actual estimator.

For Theorem 7 the matrix bound is weak (≤), whereas the desired graph bound is strict. A nonempty simple graph has a zero diagonal, so the Frobenius norm of its adjacency matrix is strictly below n. Multiplying by the positive n and ε supplies strictness. Empty test sets require no normalization. This also yields a strict version of Theorem 9 for nonempty graphs and simplifies the empty-irregular-family case in Theorem 10.

For Lemma 8, choose a worst subrectangle for each fixed coefficient supplied by B. Give its indicator the sign of its residual sum. These signed indicators have disjoint support for distinct ordered block pairs, including on diagonal blocks. Their sum M costs at most k² and has entries bounded in magnitude by one. Thus the discrepancy sum is bounded by ⟨M,A−B⟩ ≤ n C(k²,A−B). This proof handles empty rectangles and zero discrepancies without dividing by their areas. In the finite minimum proof, a single entry bound shows every improving coefficient lies in a compact interval.

## Tower and equal sizes

The common demand function is f(j) = (m 4^j)². At a scheduled step with u = m 4^j the next value is u 4^(u²). The elementary inequality `growth` bounds this by T applied for four more levels starting from u. Thus m ≤ T(a) gives m 4^L(i) ≤ T(a+4i). The discrepancy version uses m = 1. The irregular-area version applies it at ε² and uses the sum of all discrepancies to dominate ε times the area of the irregular pairs.

For the exceptional-set version the matrix tolerance is ε²/4. Put r = ⌊16/ε⁴⌋, m = r+2, K = 4^k and d = ⌊n/(mK)⌋ + 1. Choose a largest disjoint packing of d-element sets lying inside the common refinement blocks. Each block leaves fewer than d vertices, so the complement has size at most K(d−1) ≤ n/m < εn. The packing has at most mK members. It covers at least n/2 vertices because m ≥ 2. In particular its size q is positive and qd ≥ n/2. Lemma 8 now gives

    ε · (# irregular pairs) · d² ≤ total discrepancy ≤ (ε²/4)n² ≤ ε²q²d².

Cancel positive factors. The factor 1/4 absorbs the loss from the exceptional set. The plus-one choice of d covers all small n, so neither divisibility nor a separate size hypothesis is needed. The tower starts from m ≤ T(r+1), yielding height 5r+1.

## The graphon result and its extrema

`Measurable` treats rectangle indicators in real L² on the unit square. Each scalar combination has a common measurable refinement, built from intersections of fibers. On every refined block all subrectangle integrals are proportional to their area. The coefficients can therefore be used in the discrepancy definition. For finitely many disjoint test rectangles the sum of their signed indicators has squared norm equal to the area of their union, at most one. `Orthogonal.sum_sup_le` and `orthogonal` pass the uniform estimate to the sum of individual suprema. The L² norm of the graphon is at most one. This proves the stated tower bound without any external graphon regularity result.

The literal min/max interpretation is justified separately. `objective_minimum` proves that the objective as a function of c is 1-Lipschitz and attains its minimum on a sufficiently large compact interval. A zero-area block is treated directly. For the maximum, fix a block and a residual R in L².

1. Slice the rectangle integral in one coordinate. Each resulting set function is modular under unions and intersections. Its variation between nested sets is bounded by ‖R‖ times the square root of their area difference. Tail intersections of successively better measurable sets give a maximizer for any such function (`Selection` and `Profiles`).
2. Start with a sequence of rectangles approaching the signed supremum. Along an ultrafilter refining the tail filter, the sliced set functions have pointwise limits. Every finite sum of rectangle indicators has uniform convergence along the same ultrafilter because it separates into finitely many products of bounded one-variable quantities. Theorem 12 approximates R by such sums in the norm tested on all rectangles. The pointwise limit is therefore uniform, and it inherits the modularity and continuity bounds (`Limit`).
3. Maximize the limiting slice in its first coordinate, then maximize the original integral in its second coordinate at that choice. Uniformity guarantees the attained value is at least the limiting supremum. Apply the argument to R and −R to obtain the maximum absolute value (`Attainment`).
4. `Completion` clips a measurable representative of an almost everywhere bounded input to [0,1]. Every null-measurable test set has a measurable subset equal almost everywhere. Product rectangles, integrals and both volume factors are preserved. This transfers the discrepancy bound and the two attainment results to the completed convention.

No hypothesis asserts the existence of the approximant, the graph partition, the attaining rectangle, an optimizing oracle or a regularity lemma. The proofs use standard results from the pinned library on ordered fields, compactness, finite-dimensional linear algebra, the spectral theorem, unit interval measure, product measure, integration, L² and filters. The cited historical results in the paper contribute no extra axioms.
