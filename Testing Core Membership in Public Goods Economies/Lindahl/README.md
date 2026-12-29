# Lindahl prices and action caps

[Combined statement map and current scope](../README.md) · Lindahl


Lean supplement to Greg Bodwin, [Testing Core Membership in Public Goods Economies, arXiv 1705.01570v1](https://arxiv.org/pdf/1705.01570v1). This is a standalone addendum to the reviewed v7 development. The public companion and earlier archives are unchanged.

**Reviewed conclusion.** Under the cube adaptation of the September 2013 working paper's tax definition, the unrestricted radial criterion restated in Bodwin v1 Theorem 15 gives a false positive at zero. At the upper cap the printed forward derivative is undefined. Interpreting it via a smooth ambient extension yields a false negative in the capped market. These are distinct issues. The separate working paper restricts its theorem to nonzero profiles on the orthant. This review makes no assertion about the exact text of the two-page EC item.

Start with **FIDELITY.md** for the independent mathematical review, its source distinctions and the effect on Theorems 2/16. The proof sources are unchanged.

**Proved repair.** Let the nonempty finite economy satisfy v1's continuity, concavity, strict spillovers and unit-cube range assumptions. Let a be feasible, **nonzero**, with **every aᵢ < 1**, and suppose the utility components have ambient derivatives Lᵢ at a. Then a is a Lindahl outcome under the tax formula below on the cube if and only if Lᵢ(a)=0 for every i. Some actions may be zero. This condition is equivalent to vanishing right difference quotients along the radial ray in the sense of limits. No external equilibrium theorem is assumed.

With differentiable ambient utility extensions, these properties are also equivalent to v7's first-order certification of core membership. This means stability in the given economy and in every globally differentiable admissible economy agreeing in utility levels and first derivatives at a. At strictly interior profiles the tested economy needs derivatives only at a. The paper leaves the meaning of local information informal. These conclusions use the stated first-order interpretation.

## Source distinction

Bodwin v1, §2.2, L240–269, imposes the closed action and payoff cubes. L470–479 discusses forward directional derivatives and their boundary restrictions. L529–540 attributes a zero radial derivative criterion to [15] and treats the market identification as a black box. The reference L862–863 is Matthew Elliott and Benjamin Golub, *A Network Approach to Public Goods*, EC 2013, pp. 377–378. [Caltech's record](https://authors.library.caltech.edu/records/3bn3s-e1e64) identifies [DOI 10.1145/2482540.2482556](https://doi.org/10.1145/2482540.2482556). The submitted EC PDF was unavailable through the reader. Its text is not assumed identical to the longer paper.

For the actual market formula and theorem scope this supplement pins the same authors' [September 12, 2013 working paper](https://economics.yale.edu/sites/default/files/golub-130918.pdf), §2.1–2.2, Definition 6 (§4.2), Theorem 2 and Remark 4 (§5.2), and Definition 12 (§7.3). The working paper uses nonnegative effort with no upper bound, real-valued concave continuously differentiable utilities, strictly negative own derivatives, nonnegative cross derivatives, connected benefits and bounded opportunities for strict proportional improvement. Theorem 2 explicitly concerns **nonzero** profiles. Remark 4 treats zero separately. These are substantial scope differences. The counterexamples below do not refute that theorem.

The reader-specific SHA-256 pins for the two sources are in `source.json` and `reference.json`. The latter hashes the five dated working-paper passages by labeled lines. No binary PDF digest, verification of every result of the cited work, or identification of an unspecified market beyond these definitions is claimed.

## The budget and the proof

Write D for the feasible set. Under Definition 6, agents share one price matrix P. For each i, a must be affordable and must maximize i's utility among all affordable x in D. The budget at x is

    Σ_{j≠i} Pᵢⱼ xⱼ ≤ xᵢ Σ_{j≠i} Pⱼᵢ.

The right side depends on the proposed effort xᵢ. The diagonal is unused. No extra sign or normalization constraint on P is introduced. Complete the diagonal by subtracting each column sum from the corresponding diagonal entry. The resulting columns sum to zero, and affordability becomes nonpositive row expenditure. Summing expenditures at a forces each to vanish. Conversely, evaluate each balanced linear expenditure on the coordinate vectors to recover a matrix. This proves the full-domain bridge, independent of any smoothness.

When there is room to scale up, both small increases and decreases along the ray remain affordable. Optimality forces each radial derivative to vanish. Conversely, if the radial derivatives vanish, a zero coordinate would contradict strict positive spillovers from scaling up the other efforts. Indeed the derivative in that direction is at least a strictly positive finite secant slope. Thus a is interior. The v7 separation proof now applies. A simultaneous positive first-order gain is excluded by taking the largest ratio of the direction to a coordinate of a. Separating the open lower image of the derivative map from zero gives a linear functional annihilating its range. Strict cross effects force each weight positive. Scaling each gradient by its weight produces balanced prices. Concavity makes each affordable choice no better than a.

To relate certification to prices, certification implies weak efficiency and nonnegative radial components. If one were strictly positive, add a small amount of that agent's own effort to the radial direction. The owner's derivative stays positive by continuity in the direction, and every other agent now gains strictly. Small steps are feasible below the upper caps. This contradicts weak efficiency.

**Unbounded alternatives.** If a utility F on the entire nonnegative orthant is componentwise concave there and agrees with the economy on the cube, the two markets are equivalent at every profile below the upper caps. Any affordable improving purchase outside the cube yields a small affordable improvement on the segment from a towards it. That segment initially stays in the cube even when a has zero coordinates. Thus the repaired equivalence also holds for the actual orthant budget whenever this extension premise holds. The v1 model supplies no such extension by definition. No extension is needed for the cube theorem.

## Boundary checks

For two agents let j denote the other agent. Use on both domains

    Uᵢ(x) = (3 + 4xⱼ − xᵢ − xᵢ²)/7.

The utilities are concave, continuously differentiable, and cube-valued on the cube. On the orthant the own slope is −(1+2xᵢ)/7 and the other slope is 4/7. If scaling by s>1 strictly improves both agents, the larger effort m satisfies 3m>(s+1)m², hence m<3/2. So bounded improvements also hold.

* At (1,1), equal reciprocal unit taxes give xⱼ≤xᵢ. On the cube this implies Uᵢ(x)≤(3+3xᵢ−xᵢ²)/7≤5/7, attained at (1,1). Yet each ambient radial derivative is 1/7. On the orthant (3/2,3/2) is affordable for any prices that make (1,1) affordable and strictly improves both agents. The same profile therefore fails the orthant market test.
* At (0,0), the derivative applied to the zero vector vanishes. Both agents gain at (1,1). Balanced budgets cannot exclude this joint improvement for both agents, so zero fails the cube market test.
* The earlier smooth three-agent corner example has vanishing ambient radial derivatives and a valid first-order core certificate at (1,1,1). The new market bridge transfers its no-budget theorem to the original off-diagonal tax formula. Thus the converse from certification to tax support also fails at the top, even excluding zero. This example belongs to v1's class, with some cross derivatives vanishing at the cap.

The exclusions of zero and upper caps give a uniform repair. Individual boundary outcomes may still satisfy particular equivalences.

## Lean map

All new project theorems are in `PublicGoods.Market` or its `Example` namespace.

| File | Main results |
|---|---|
| TaxMarket.lean | `affordable`, `Lindahl`, `tax_iff_posted`, `tax_iff_budget`. Definition 6, Definition 12, and the explicit expenditure formulation. |
| Scaling.lean | `inside_of_radial`, `tax_iff_radial`, `radial_of_weak`, `tax_iff_certified`, `tax_iff_local`. No equilibrium theorem as an argument. |
| Orthant.lean | `localize`, `orthant_iff_radial`, `orthant_iff_certified`. Explicit orthant alternatives with an agreement and concavity hypothesis. |
| MarketBoundary.lean | `derivative`, `continuous_derivative`, `concavity`, `game`, `costly`, `bounded_scaling`, `capped_market`, `cap_violates_radial`, `origin_not_market`, `orthant_not_market`, `certified_without_tax`. |
| Fidelity.lean | `Direct.theorem15_repaired` uses the right difference quotient and tests every strictly preferred real profile against its income. `Direct.endpoints` checks the example under this restatement. This specification uses the same proofs and kernel. |

The older theorem `Economy.theorem16` remains as the implication for an abstract unspecified Lindahl predicate. The new concrete equivalences do not assume its identification premise. The supplement does not alter any claim about solver time or implementation.

## Reproduction

Use Lean 4.34.0 and the included Lake lockfile with mathlib commit `5ed2965256430c3649e86755f9576b54eca72435`. After provisioning the pinned packages and their compiled libraries, run `bash verify.sh`. With network access a cache for the imports can be requested with

    lake exe cache get Mathlib.Analysis.Convex.Function Mathlib.Analysis.LocallyConvex.Separation Mathlib.Analysis.Calculus.LineDeriv.Basic Mathlib.Analysis.Calculus.Deriv.Inv Mathlib.Topology.Connected.PathConnected Mathlib.Analysis.Normed.Module.FiniteDimension Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp
