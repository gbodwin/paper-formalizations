# Can a proposed price be checked?

[Combined statement map and current scope](../README.md) · Price-Certificates


The later [logarithmic deletion proof](../Log-Deletion/README.md) resolves the general exact-oracle question left open at this stage.

Testing Core Membership in Public Goods Economies · Greg Bodwin · arXiv 1705.01570v1 · Lean supplement

**One exact primal optimization suffices to check a proposed price matrix.** If it fails the support test, the maximizer gives a separating inequality. Finite utility samples alone cannot certify even one price in general. This remains true when the unique primal solutions, the candidate outcome and its core status are already known.

## What the paper assumes

Theorem 3 and the discussion on page 4 (reader lines 143–163) explicitly reserve the implementation of the necessary convex programming oracle. The access paragraph on page 5 (207–212) allows constant-time black-box utility queries, without assuming a finite representation. Theorem 17 on page 10 (578–580) counts O(n) convex programs and O(n) additional real-RAM time. The paper describes the approximate setting separately in §4.4 and Appendix B.

The supporting-price problem belongs to the corrected v7 deletion procedure. The printed Algorithm 1 uses a directional program instead. This supplement checks exactly the multiplier in v7's finite row program. It neither assumes a dual answer is free with a primal solution nor treats implementing exact convex optimization as a requirement of the printed theorem.

## A finite real certificate with one primal check

In an m-agent projection let x lie in the closed cube. A row array Y consists of m action profiles with 0 ≤ Yᵢ ≤ x. Define the m² margins by

    Mᵢᵢ(Y) = uᵢ(Yᵢ) − uᵢ(x)
    Mᵢⱼ(Y) = Yⱼⱼ − Yᵢⱼ    for i ≠ j.

The row program maximizes z subject to z ≤ Mᵢⱼ(Y) for every pair. When no profile in [0,x] strictly benefits every agent relative to x, the array with all rows x and z = 0 is optimal. The v7 separation proof supplies a normalized multiplier.

A candidate w consists of m² real weights. Reject negative entries or total mass different from one. For every remaining candidate solve the ordinary primal problem

    maximize   F(w,Y) = ∑ᵢⱼ wᵢⱼ Mᵢⱼ(Y)
    subject to 0 ≤ Yᵢⱼ ≤ xⱼ.

The objective is continuous and concave in Y. A compact box guarantees attainment, including with zero cap coordinates. The repeated-x array has score zero. The maximum is zero exactly for a valid normalized multiplier. For a positive maximum at Y*, the inequality F(v,Y*) ≤ 0 holds for all valid v and fails at w. This gives a separation test without computing gradients. The original universal support condition survives only in the specification of correctness. The submitted optimization has m² real variables, simple coordinate bounds and an objective evaluated directly from utilities and arithmetic.

In Lean, `PublicGoods.Economy.asPrice` converts the matrix to a linear functional. `asPrice_eta` recovers any functional from its entries. `checkPrice_iff` proves exact acceptance for every candidate, `checkPrice_exists` supplies existence on required inputs, and `PriceTest.lean` proves the separating inequality in `separate`. This checker is a mathematical operation with exact real comparisons and an exact primal optimizer. There is no finite bit-length conclusion for arbitrary real entries.

## Why finite point evidence cannot replace that check

Use two agents numbered 0 and 1, a = (1/2,1/2), t = y₁ − y₀ and 0 ≤ d ≤ 1/2. The baseline has d = 0. Define

    A_d(t) = min(dt, d² − 2dt)    when |t| ≤ d
             −t²                  otherwise

    u₀(y) = 1/2 + (6t + A_d(t) − (y₀ − 1/2)²)/16
    u₁(y) = 1/2 − t/16.

All these economies satisfy the original closed-cube assumptions (§2.2). The arc has an affine upper support at every point and joins continuously at both ends. The term 6t + A_d(t) is strictly increasing on [−1,1]. Hence both agents strictly benefit when the other increases their action. The proofs include utility bounds and concavity over the full cube.

The following facts hold for every d. The interior outcome a is Pareto efficient and in the core, both reference utilities equal 1/2, and weak domination forces y = a. For every cap c ≥ a in the cube the original-target gain maximizer is uniquely a. The row program has a unique optimal pair, with both rows a and z = 0. To see uniqueness, take the diagonal of any array with all margins nonnegative. It dominates each row coordinatewise while fixing the corresponding agent's action. The diagonal thus weakly dominates a in utility and must be a. Strict externalities then force each row to coincide with the diagonal.

For any finite set S of queried profiles, choose positive d at most 1/2 and no larger than every nonzero |t| observed. All utilities at S agree exactly with the baseline. Yet the two sets of supporting prices are disjoint, even before normalization.

Write p₀₀ and p₁₁ for the two diagonal weights. A common price would bound the weighted sum of utility changes by zero on [0,a]. Take r = d/4. In the perturbed economy lower action 0 alone by r. In the baseline lower action 1 alone by r. These two tests give

    (6 + d − r) p₀₀ ≤ p₁₁ ≤ (6 + r) p₀₀.

The left coefficient exceeds the right by d/2. Nonnegativity forces both diagonal weights to vanish. That contradicts the active-price lemma because both actions in a are positive.

## Exact scope and remaining question

The Lean theorem `Twin.obstruction` has a fixed baseline, then quantifies over every finite sample set, and only then chooses one matching alternative that excludes **all** baseline prices. `Checked.no_sample_certificate` rules out any price forced by those samples and shared promises. `Checked.flip` shows that every valid baseline table becomes invalid for a matching alternative. `Checked.nonvacuous` verifies that such valid tables exist. For a deterministic adaptive sample procedure, taking the finite set of points in a terminating baseline run gives the same transcript on the alternative. This last observation is a consequence of the finite-set statement. No machine model or complexity bound is formalized for it.

Both economies are core instances. The example obstructs price certification and recovery from utility samples and the specified primal answers. It does not refute core classification with the paper's exact optimization oracle. The additional primal check above can distinguish the proposed prices. The example does not constrain arbitrary further exact optimization queries, symbolic access, derivatives or approximate decisions.

The remaining distinction is **search versus verification**. Existence and one-call checking do not give a way to find a price in a bounded number of ordinary primal calls. The v7 oracle returning exact optimal multipliers remains sufficient. No linear bound on additional real-RAM work follows here. Even reading each entry of a supplied dense matrix once costs m² scalar accesses under ordinary per-entry accounting. This is not a lower bound on other representations or algorithms. The earlier rational subclass, grid, Lindahl and selection results are unchanged.

## Proof map

`PublicGoods/PriceTest.lean` and `PublicGoods/PriceTable.lean` contain the positive result. `PublicGoods/Twin.lean` constructs the economies. `PublicGoods/Identical.lean` proves the shared data and both uniqueness statements. `PublicGoods/PriceBarrier.lean` proves disjointness and finite-sample agreement. `Fidelity.lean` states the combined checks. Run `bash verify.sh` with the pinned Lean toolchain and mathlib available.
