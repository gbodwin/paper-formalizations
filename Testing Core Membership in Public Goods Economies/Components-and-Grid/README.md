# Components, projected efficiency and an approximation test

[Combined statement map and current scope](../README.md) · Components-and-Grid


The later [logarithmic deletion proof](../Log-Deletion/README.md) resolves the general exact-oracle question left open at this stage.

Lean supplement for [Greg Bodwin, Testing Core Membership in Public Goods Economies, arXiv:1705.01570v1](https://arxiv.org/pdf/1705.01570v1). This packet extends v7 without changing its files or the Lindahl supplement. See AUDIT.md for the claim map.

## A test without a condition number

Let ε > 0. The test either exhibits a coalition and an ordinary strict blocking profile, or proves that no coalition has a real profile giving each member a gain strictly greater than ε. These are the two permitted answers in Appendix B. They may overlap. In particular an acceptance does not imply exact core membership. The unit cube applies to actions and payoffs, and outsiders play zero.

| Input per comparison | Grid denominator k | Grid rounds, including termination |
|---|---|---|
| Exact strict gain against the reference | ⌈1/ε⌉ | ≤ nk + 1 |
| Reference and current utility levels each within ε/8, measured gain strictly above ε/4 | ⌈2/ε⌉ | ≤ nk + 1 |

Initialize dᵢ = k. At x = d/k, lower the first positive level whose comparison returns false by one unit. Use any fixed total order on the agents. If no such level exists, the positive levels form the blocking coalition at x. If all levels have vanished, accept. The initial budget counts one terminal round. The sum of levels decreases by one at each move.

**Why accuracy is enough.** Suppose a true comparison guarantees strict gain, while a false comparison bounds gain by τ. Set δ = 1/k and require δ + τ ≤ ε. For every strict ε-block b by coalition C protect the vector (1−δ)b under x and keep all members of C active. This includes members contributing zero. The invariant holds at the all-ones grid profile. If a step at i in C would reach or cross the protected coordinate, then

    (1−δ)bᵢ ≤ xᵢ ≤ (1−δ)bᵢ + δ.

Choose z zero except for zᵢ = (xᵢ−(1−δ)bᵢ)/δ in [0,1]. The mixture w = (1−δ)b + δz lies below x and has the same ith action. By externalities, concavity and the unit payoff range,

    uᵢ(x) ≥ uᵢ(w) ≥ (1−δ)uᵢ(b) + δuᵢ(z) ≥ uᵢ(b) − δ > uᵢ(a) + τ.

This contradicts the false bit. Outside C the action in b is zero. Thus no ε-block can survive termination at the zero vector. For noisy levels the difference error is at most ε/4, so the strict threshold ε/4 gives τ = ε/2. No smoothness or derivative bound is needed. This result uses the paper's own bounded ranges.

**Accounting.** Grid.decideGap is executable with integer levels and a supplied Boolean function on level vectors. The proof counts rounds. If a baseline vector is stored and each round stores a vector reply, one baseline and at most nk+1 further vector evaluations suffice. The interface does not enforce caching or charge for deciding comparisons, representing reals, evaluating utility, or scanning all n agents. Deterministic tables satisfying the bounds are assumed. The proof does not supply measurement devices, a polynomial bit-time bound in log(1/ε), or an exact value-query decision procedure.

## The lower envelope exists

Footnote 7 in Appendix A.2 is correct in this model. Continuity by itself would only give a closed dominated set. For x,y in Dₐ the coordinatewise minimum belongs to Dₐ. For each agent, compare with whichever profile supplied that agent's own action. All other actions are weakly smaller. This uses the spillover hypothesis.

Let C be a connected component of Dₐ. It is compact. For z in C the map y ↦ z ∧ y has connected image in Dₐ containing z. Its image therefore lies in C. A minimizer m of the sum of actions on C is below every z in C, since otherwise taking their minimum decreases the sum. Clipping C at any z in it gives every intermediate total between those at m and z by connectedness. Repeated clipping builds monotone chains at arbitrary finite lists of totals. Compactness in the product of boxes yields a monotone chain for all totals. Coordinate increments are bounded by the change in total, so the chain is continuous. Every point joins m. Thus C is exactly the path component and its lower envelope consists of the single point m.

If m ≠ 0, its positive support blocks the original reference a with arbitrarily small total action loss from m. To see this, choose a thin band below m, narrower than every positive action there. If no profile in this band strictly benefits all positive contributors, relax each utility ceiling by a common positive amount. Minimize total action under any current upper profile in the dominated set and above a chosen total in the band. A minimum strictly above the chosen total has a positive contributor with slack, who can reduce slightly. This contradicts minimality. Compactness removes the relaxation. The same chain construction would now connect m to a strictly smaller dominated point. This is impossible. The argument works with caps and without differentiability. The support is the smallest set satisfying Claim 6 at m, with no assertion that it is minimal among all blocking coalitions.

## A reachable failure of Lemma 18

Use agents 1,2,3 (indices 0,1,2 in Lean), s = x₁+x₂+x₃ and lᵢ = (3+s−3xᵢ)/5. Let u₁ = min(l₁,(s+4x₃)/5), u₂ = l₂ and u₃ = l₃. At a = (1/2,1/2,1/2) all receive 3/5. The three lᵢ sum to 9/5, so a is Pareto efficient. At a the linear branches lᵢ are active in a neighborhood. The minimum directional gain has maximum zero on each corrected simplex, attained uniquely at the constant direction with components ±1/3.

Select a as an allowed first Program 3 optimizer. With sum −1 in Program 4, both the printed and actual hitting-time orderings tie all three agents. Delete agent 3. The next Program 3 uniquely maximizes at (1/2,1/2). Its first payoff is at most (x₁+x₂)/5, so matching that optimum requires both caps. The gains are −2/5 and −1/10 against the original reference. Both projected utilities strictly improve at (1,3/5), a feasible projected profile outside the optimization box. This contradicts unrestricted projected Pareto efficiency and the equal-gain argument. The sign dichotomy remains valid.

This is one allowed execution prefix after normalizing the two negative programs. It makes no claim about every tie choice or about a run of the infeasible printed version. It leaves the corrected v7 algorithms unchanged.

## Reproduction

Use Lean 4.34.0, the included Lake lockfile, and mathlib at 5ed2965256430c3649e86755f9576b54eca72435. After provisioning those dependencies and compiled mathlib imports, run **bash verify.sh** in the unpacked directory. For just the source and provenance checks use **sha256sum -c --quiet SHA256SUMS** and **python3 source_check.py**. The independent interface in Fidelity.lean spells out real coalition quantifiers and joins the choices in the two-round example.
