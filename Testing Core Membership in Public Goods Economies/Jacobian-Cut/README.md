# Theorem 17 and a direct primal deletion test

[Combined statement map and current scope](../README.md) · Jacobian-Cut


The later [logarithmic deletion proof](../Log-Deletion/README.md) resolves the general exact-oracle question left open at this stage.

Mathematical checkpoint · Greg Bodwin, Testing Core Membership in Public Goods Economies · arXiv 1705.01570v1

**The full Theorem 17 remains open in this verification.** The proposed Jacobian approach does produce a safe primal LP at differentiable selected points. The original hypotheses permit a unique interior optimizer where the full normalized set of segment reductions is nonconvex and the natural convex directional substitute is empty. This identifies a problem with that route even with exact directional optimization. It says nothing negative about unrelated algorithms.

## Reading the computational claim

Theorem 3 and the discussion at reader lines 143–163 reserve the implementation of an exact convex programming oracle. Lines 207–212 allow constant-time utility queries without a finite utility representation. Theorem 17 (578–580) counts O(n) convex problems and O(n) additional real-RAM time. The pseudocode (787–822) uses optimizing vectors, componentwise comparisons and an argmin. I found no specification of primal versus dual answers, dense transfer versus random access, tie selection, output index extraction, or the cost of supplying projected inputs. The point-evaluation lower bound in the earlier work does not refute the printed oracle theorem.

The v7 price method proves mathematical progress with one safe elimination or more per unsuccessful round. Its efficient controller uses a precise interface with multipliers, masks and access by reference. A small descriptor can refer to an array only if the optimizer accepts that representation. If each full answer is copied, even m-vector copies over m = n down to 1 cost n(n+1)/2 scalar transfers. The analogous sum for full price matrices is n(n+1)(2n+1)/6. These are examples of costs for explicit copying, never lower bounds on an unspecified optimizer. A primal LP can avoid the price output where the Jacobian exists. Explicitly assembling or reading every Jacobian entry would reintroduce the dense cost. Exact linear additional time therefore still needs an algorithm with explicit input, answer and update accounting. No additional RAM convention is imposed here.

## A source-faithful repair of Lemmas 18–21

Use a current projected economy E, the restricted original cap c, and the restricted original full payoff target t. Externalities give E.u(c) ≤ t. Any optimizer x of Program 3 with nonpositive minimum surplus satisfies E.u(x) ≤ t and admits no simultaneous strict improvement in [0,x]. Every surviving deviation b lies below x and has a strict gain over E.u(x) at every positive coordinate. The imported lemmas 18 and 19 prove this using a small coordinate increase and the join x ∨ b. The cap is essential to the former argument. Full projected Pareto efficiency is unnecessary. The prior Selection supplement rules out the conjunction of the literal efficiency and sign claims after every possible first deletion in one example.

Define S(x) as the reductions v with 0 ≤ v ≤ x and E.u(x − rv) ≤ E.u(x) for every real r in [0,1]. A zero coordinate of x is already safe to delete. Otherwise S(x) contains a vector hitting at least one cap vᵢ = xᵢ. The existence proof uses the previously checked separation and flow argument. Every hit of every vector in S(x) is safe. The segment lies in the dominated set, so Lemma 11 puts every surviving blocking action below x − v. This covers zero-action coalition members via support, with the separate zero-outcome pretest retained.

If each projected utility has a Fréchet derivative Lᵢ at x, the set S(x) is exactly

    0 ≤ v ≤ x,     Lᵢ(v) ≥ 0 for all i.

Necessity follows from the right slope along −v. Sufficiency follows from concavity and the supporting linear bound. Maximize the sum of vᵢ under these linear constraints. The optimum exists and is positive by the hit witness. Every optimizer hits a cap, since otherwise scaling up slightly increases the objective. All hits are safe for every surviving deviation. The proof needs no spectral theorem or price output from the optimizer. The separation argument appears only in the existence proof. At a closed-cube boundary the formal derivative hypothesis is an ambient Fréchet derivative for the given extension. This is a conditional result. The §2.2 assumptions alone do not grant such derivatives.

The source-program normalization is avoided by putting v in the cap box and maximizing its sum. The selected segment ends at its first zero by construction. All remaining coordinates are controlled in this LP, so neither a separate tight block nor greatest-maximizer selection is needed.

## The obstruction at an actual initial optimizer

Use indices 0,1,2 and a = (1/2,1/2,1/2). Write s = y − a and u(y) = (50 + M(s))/100 componentwise, with

    M₀(s) = min(−15s₀ + 20s₁ + s₂,
                −15s₀ + s₁ + 20s₂,
                −40s₀ + 20s₁ + s₂)
    M₁(s) = 10s₀ − 10s₁ + s₂
    M₂(s) = 10s₀ + s₁ − 10s₂.

The formal economy satisfies the range, continuity, concavity and positive externality assumptions. M(s) ≥ 0 implies s = 0 by the linear inequalities. Thus a is Pareto efficient and uniquely optimizes Program 3 both on the original box and on the whole cube. Every agent is tight, so restricting to tight agents does not resolve this case. The one-sided derivative Dᵥu(a) equals M(v)/100 for every v.

The reductions v = (1/2,1/2,0) and w = (1/2,0,1/2) both lie in S(a) and have unit sum. For m = (v+w)/2 the downward derivative D₋ₘu₀(a) is 9/400 > 0. The normalized segment set is therefore nonconvex. An affine projection of a convex feasible set could not equal that entire set. The natural convex sufficient test Dᵥu(a) ≥ 0 has only the zero solution and so cannot select a normalized reduction. This failure occurs at the unique interior first optimum with no utility query restriction.

The example does not preclude optimizing over a sufficient convex subset, or using a different invariant or nonlinear decoding. In particular, a counterexample to convexity of the whole reduction set does not disprove the existence of a suitable selection. The remaining mathematical task is to produce such selections for every nonsmooth and boundary case from the stipulated exact convex programs with fully accounted linear additional work. The earlier price-certificate result verifies a proposed price by one ordinary primal optimization but does not find one in boundedly many such calls.

## Lean map

* PublicGoods/PrimalCut.lean contains ray_hit, ray_safe, HasJet.ray_eq, jac_convex and jac_hits.
* PublicGoods/CornerTest.lean checks the full utility assumptions and actual one-sided derivatives.
* PublicGoods/Nonconvex.lean checks rigidity, first, ray_iff, ends, fails, nonconvex and upward.
* Fidelity.lean states PublicGoods.Direct.jacobian_cut and PublicGoods.Direct.obstruction.
*
