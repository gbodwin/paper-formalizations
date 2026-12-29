# Where Lemma 18 can be repaired

[Combined statement map and current scope](../README.md) · Selection


The later [logarithmic deletion proof](../Log-Deletion/README.md) resolves the general exact-oracle question left open at this stage.

Testing Core Membership in Public Goods Economies · Greg Bodwin · [arXiv 1705.01570v1](https://arxiv.org/pdf/1705.01570v1) · Lean supplement

**No single deletion rule can guarantee the literal pair of conclusions.** A three-agent core outcome forces the same conflict for all three possible first deletions. Even a completely new objective and unrestricted search over the remaining cube cannot deliver both full projected efficiency and the required gain signs. There is a narrower repair that retains the original target and the n-round decision guarantee.

## What is being tested

The inputs in §2.2 have finitely many agents, actions and utilities in [0,1], continuity, concavity in the full profile for each utility, and strict positive externalities when a coordinate stays fixed and other coordinates increase weakly with at least one strict increase. We use a nonempty population. There is no assumption that raising one's own action is costly everywhere. The general argument needs no derivatives, condition numbers, strict concavity, or rationality.

For active agents S, write U for projected utilities with outside actions fixed to zero (Definition 7), b for the restriction of a to S, and t for the restriction of **u(a)** to S. Program 3 maximizes the minimum of Uᵢ(x) − tᵢ on [0,b]. Lemma 18 and footnote 5 assert that all active agents strictly gain or all weakly lose, and that x is Pareto efficient in the projected economy. Definition 7 permits the entire projected cube. Limiting the Pareto comparison to [0,b] changes this clause. Replacing t by U(b) changes the blocking test in Definition 5. Here U(b) ≤ t by externalities. A strict improvement over U(b) need not block a.

Lean uses strict product order for Pareto improvement (all weak gains and some strict gain), and a separate universal strict inequality for a block. The obstruction even rules out *weak* efficiency together with the sign condition. Thus it survives the weaker efficiency convention.

## A forced conflict after every first deletion

Number agents 1, 2, 3 in the exposition, corresponding to Lean indices 0, 1, 2. Let k = (16,4,1), a = (1,1,1)/32 and M(x) = 16x₁ + 4x₂ + x₃. Set

    P(x) = (x₃ − 1/32)²/4
    H(x) = 1 − 32 minᵢ xᵢ
    Bᵢ(x) = max(xᵢ, H(x))
    uᵢ(x) = (50 + M(x) − P(x) − 3kᵢ Bᵢ(x))/80.

The common term increases strictly with each coordinate on the cube. Each bill is convex and can only decrease when other agents raise their actions. The range, continuity, externalities and concavity proofs are in AllDrops.lean.

1. The reference a is interior, Pareto efficient and in the core. Summing the three inequalities for weak domination forces the penalty to vanish and each bill to equal its coordinate. Equal utilities then force the weighted displacements to coincide. The third displacement is zero, so x = a. In a proper coalition with outsiders at zero, all bills are one and its heaviest member loses. The first Program 3 maximizer is unique.
2. At a the directional derivatives are (M(v) − 3kᵢvᵢ)/80. They sum to zero. For s = ±1 the sign-compatible sum-s problem has unique maximizing direction s(1,4,16)/21, with minimum derivative zero. Hence the feasible sign-corrected preprocessing passes and the first downward optimization is forced. The printed minimum xᵢ/vᵢ picks agent 1. The true first hit using xᵢ/(−vᵢ) picks agent 3. All components are nonzero. As printed, Programs 2 and 4 have v ≤ 0 and sum +1, so they are infeasible. This reachability argument uses sum −1. Algorithm 1 also repeats the first direction in its pretest. Both tested optima here have value zero.
3. After **any** deletion, H = 1. Both survivors strictly prefer an increase of either action, even their own. The unique maximizer for every cap and target is the cap. At b both strictly lose relative to t. This point is inefficient in the full projection. The sole weakly efficient point is (1,1). There one survivor loses and the other gains.

| Deleted agent | Survivors, heavier first | Gains at (1,1) multiplied by 327680 |
|---|---|---|
| 1 | 2, 3 | −30785, +4927 |
| 2 | 1, 3 | −124481, +54079 |
| 3 | 1, 2 | −111233, +31615 |

The proof uses strict inequalities over all real actions. The table and interactive display give exact integer samples. At b gains also differ because the bills change from 1/32 to 1 and the two weights differ. The proof's equal-gain step can fail when an agent is already capped.

This argument covers a method that retains the original target, deletes one agent, and requires Lemma 18 in the resulting projection. It leaves open procedures that stop earlier, drop several agents, or change the invariant. It does not by itself show a wrong core verdict. The earlier tied example, v7 deletion-rule analysis, and separate condition-number-free gap test remain unchanged.

## One additional optimization for the capped conclusion

All Program 3 maximizers are ordered coordinatewise. The join of incomparable maximizers would give every agent a strict gain over the payoff at one of those maximizers, by holding that agent's action fixed and increasing others. The minimum gain would rise. Along the chain of maximizers utility is weakly increasing. If agent i's coordinate rises, the lower point has slack at that coordinate. Any above-minimum gain there would allow a small increase, improving all other agents by externalities while remaining above the old minimum for i by continuity. Thus i was at the common minimum value. Fixed coordinates use externalities directly.

Compute the optimum g, then maximize total action on the compact convex set of capped points satisfying Uᵢ(x) − tᵢ ≥ g for every i. This selects the greatest maximizer. It weakly dominates every other maximizer in utility. A capped Pareto improvement would itself be a maximizer, which is impossible. The selected point is fully Pareto efficient **if and only if** some capped maximizer is fully efficient. The sign dichotomy holds under U(b) ≤ t. This extra query is sufficient for the stronger capped conclusion. The v7 decision test alone does not need the tie break. There is no lower bound here on the necessary number of queries.

## Corrected mathematical protocol

The protocol retains Program 3 with that tie break. It uses v7's full-cube preprocessing and safe price-based deletion in place of the directional tests and Program 4. These are substantive changes. The proof does not justify Algorithm 1 verbatim.

* Reject if any agent strictly prefers zero to a. Otherwise use one full-cube maximin request against u(a). A positive value certifies a grand-coalition deviation. A nonpositive value ensures every block lies below a.
* In each nonempty projection use the two requests above. Strict gains give a real blocking deviation by padding with zeros. Otherwise all active utilities are weakly below target, and every possible surviving deviation lies below the selected x.
* Delete a zero coordinate when present. Otherwise request a supporting price and a maximum-mass balanced reduction v using the v7 LP at tolerance zero. Some vᵢ equals xᵢ. Delete any such i. The safe deletion argument preserves the support of every blocking action. A coalition may include a zero-action member. The proof uses support and handles the all-zero deviation separately.
* Accept at the empty active set. For every legal trace the answer equals core membership, the active round count r is at most n, and acceptance requires exactly n rounds. One preprocessing query at most, two queries for a successful search or a zero deletion, and four for a priced deletion give c ≤ 4r + 1 ≤ 4n + 1. Progress is exact finite deletion. There is no approximation limit in this bound.

**Access contract.** The trace theorem is noncomputable. Each exact convex request includes proofs of convexity, concavity and attainment. The supporting-price set sifts all positive matrices and all feasible arrays of action profiles via universal constraints (Dual.lean, Prices). Exact comparisons and answer access are assumed. No cost is charged here for dense output, scans, projection, membership or separation. The theorem supplies the linear logical request bound of the corrected variant only. It leaves Theorem 17's additional O(n) real-RAM time unproved. No arbitrary-utility point-evaluation implementation follows. The v7 rational piecewise-linear controller with 3n+2 requests after validation is a separate procedure. No new bit-time, grid or approximate-solver guarantee is asserted.

## Crosswalk and checks

| v1 reader lines | Formal entry points | Status |
|---|---|---|
| 237–302, Definitions 4–7 | Model, Projection, AllDrops.game | Closed cube, full target and zero padding |
| 592–617, 709–717, 787–821 | AllDrops.slope, optimizer, different_hits, stable, first | Reachability under repaired negative normalization |
| 619–680, 728 | AllDrops.capped_fails, projected_top, incompatible, impossible | Full projected Lemma 18 refuted after every single first deletion |
| 623–671 | Economy.Opt.chain, pay_mono, select, Greatest.box_pareto, full_iff, sign | Strong capped correction and optimal selection among tied maximizers |
| 681–783 | Economy.Cut.safe, Trace.sound and imported lemma19, lemma21 | Deviation support preserved with replacement deletion |
| 576–588, 782–822 | Economy.protocol_exists, Protocol.sound | Correct decision and mathematical rounds for the modified protocol |
| Combined statements | Fidelity.lean, PublicGoods.Verified.no_single_deletion, attainable, bounded | Direct restatements with all quantifiers |

Run bash verify.sh from an extracted copy with the pinned Lean toolchain and mathlib dependencies available.
