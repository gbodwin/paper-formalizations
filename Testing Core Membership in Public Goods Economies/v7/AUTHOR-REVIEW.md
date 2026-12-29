# Mathematical review of v7

[Combined statement map and current scope](../README.md)

### Review basis and independence

A separate Codex agent read the cached versioned text, mathematical definitions, Lean statements and proof arguments, statement map and interactive companion. This was an independent mathematical read, separate from the coordinate reformulation in checks/Fidelity.lean. The agent did not modify or build the candidate. The preparing agent checked the source digests, audited the relevant statements and hypotheses, repeated the axiom and kernel checks, and ran the new tests. Neither review constitutes human peer review.

The pinned [v1 manuscript](https://arxiv.org/pdf/1705.01570v1) is identified by the marker at L42. All 19 span hashes and all 1,188 labeled lines matched [source.json](source.json). The 69,511-byte text has SHA-256 `13572af3cf3ddf8f8b14afeedd1cdb7bf7c5be0f49e525d8d96d14f3f9fae6e7`. The reader loses some order glyphs. For those comparisons this review also relies on the original rendered-page checks recorded in the statement map. No binary PDF hash or fresh PDF inspection is claimed.

### What to read against the manuscript

| Manuscript | Finding and checked scope |
|---|---|
| §2, Definitions 4–8, L213–315 | Actions and utilities are in closed unit cubes. Every nonempty coalition may block if all members strictly gain and outsiders play zero. A member's action may itself be zero. The Lean proof uses the support of positive actions in the elimination invariant. |
| Theorems 1 and 9, L116–118 and L316–325 | Swap utilities at (0,1) refute the printed necessity of Pareto efficiency. Agent 1 cannot gain. A deviation by agent 2 alone gives agent 2 zero. Moving to (1,1) nevertheless improves agent 2 and keeps agent 1 indifferent. Use `theorem9_weak` on the cube or `theorem9` below all upper caps. `core_path_iff` gives the path-to-zero test. |
| Theorems 2, 15 and 16, L127–137 and L529–575 | In the interior, `theorem16` takes the pointwise Lindahl ⇔ vanishing radial derivative identification as a hypothesis. The paper invokes [15] as a black box. Its market hypotheses remain unverified here. With globally differentiable ambient extensions, `capped_local_iff` instead uses nonnegative radial derivatives and no common feasible strict linear gain. `budget_local_iff` treats explicit balanced expenditures in the interior. `three_certified` and `three_no_budget` separate these notions at the cap. The classifier uses none of the market identification. |
| Theorems 3 and 17, Programs 1–4, Lemmas 18–21, Algorithm 1, L143–150 and L578–822 | Nonpositive entries cannot sum to +1. Programs 2 and 4 have no feasible direction as printed. Correcting the sign alone fails, as does picking the first actual hit. The resulting counterexamples concern particular algorithms. A corrected tester exists under the contracts below. |
| Claims 1–6, Lemmas 10–13 and 22–26, Definition 14 and Appendix B | The [numbered crosswalk](STATEMENTS.md) distinguishes direct proofs, changed domains, alternative arguments and omitted dependencies. Sperner's lemma is bypassed. In Claim 3 the points must belong to the bounded set. The approximate grid guarantee assumes a one-sided cost bound and counts rounds. It does not verify the cited randomized running times. |

### Why the deletion issue matters

The independently checked three-person example in [C14](CORRECTIONS.md) passes singleton and Pareto tests. Program 3 has a unique maximizer at (1,1,1). A block at (⅓,⅓,0) raises each partner's utility from 15/27 to 16/27. Every block requires both partners to contribute positively. For the negative-sum repair, the third agent's slope limits the optimum to −5/18. Equality forces drops (6,4,5)/15, with all entries positive. Minimizing the printed negative ratios then deletes partner 2, while the first actual hit deletes partner 1. Both lose every block. `Trap.correct_hit` proves the replacement saturates exactly the third coordinate. The example uses quadratic pieces and belongs to the general utility model. It is separate from the rational affine-table implementation.

The replacement uses prices to bound real margins for every independently chosen row vector. It maximizes total feasible reduction, locking a coordinate whenever its diagonal price vanishes. The elimination proof preserves every possible positive deviation support, and `pack_progress` gives strict shrinkage and the equivalence between a positive residual sum and a nonempty next mask. A preliminary test handles zero-action deviations. There is no division by a possibly zero direction, differentiability hypothesis or tie-breaking requirement.

**An additional check on Lemma 18, outside Lean.** The reviewer proposed the following projected example, which the preparing agent checked algebraically. Start with a successful Pareto screen at a=(½,1). Set

    u₁ = min(1+x₁+3x₂, 3−x₁+x₂)/4
    u₂ = (x₁+x₂)/2.

These payoffs satisfy the range and strict cross-slope tests. Preserving u₁≥7/8 forces x₁≤½ since x₂≤1. Also preserving u₂≥3/4 forces a itself. The full Program 3 uniquely returns a. With sum −1 the direction (−½,−½) has slopes (0,−½) and is optimal because the second slope is fixed. The printed ratio selects agent 2. With only agent 1 active, the objective on [0,½] is (1+x₁)/4−7/8, uniquely maximized at ½. In the projected economy action 1 gives strictly more than ½ does. Thus the unrestricted efficiency inference can fail along this particular sign-repaired history even after a valid Pareto screen. The printed infeasible program has no such execution. The replacement uses the weaker conclusion of `lemma18` below the capped optimizer.

### LP and access audit

Require n≥1, a rational reference in the cube and k+1 rational affine pieces per agent for k≥0. Each payoff is their minimum. Every piece has strictly positive coefficients on other agents' actions and the payoff stays in [0,1] throughout the cube. The lower range test checks individual piece minima. The upper test maximizes each lower envelope minus one. These conditions validate a particular representation. A redundant invalid piece can exclude a table even if the underlying utility has another valid representation.

| Job on a legal execution | Feasible point or reason | Special case |
|---|---|---|
| Floor | Constant soft rows bound z at their minimum. | Ties do not matter. |
| Gain | Set x=0 and take z below each shifted piece. The active set is nonempty. | Hard caps fix outsiders and allow zero caps. |
| Price | The diagonal rows exist. Copy the optimizer to each row to get zero margin. | Scaling Yᵢⱼ=xⱼtᵢⱼ covers the whole admissible box by `grid_surj`, even if xⱼ=0. |
| Residual | Choose y=x, meaning no reductions, and z=−Σy. | A zero diagonal locks yᵢ=xᵢ. The objective and box remain bounded above. |

Every job has a unit objective row. Feasibility and a finite maximum remove the need for an infeasibility certificate in this execution. An adversarial unchecked result can generate invalid follow-up jobs before the aggregate flag is computed. Only use `complete = some r` together with `r.verified = true`. Theorems `accepted` and `Independent.any_supplier` then give soundness for **either verdict** without any standard-provider assumption. A failed check is inconclusive.

* **Logical requests.** `validate` has one range test per agent, at most n by inspection. These requests are outside `r.calls`. Under `Standard` and the input width hypothesis, `reduction` proves a legal typed execution with at most 3n+2 requests after validation and a polynomial communication bound. Thus at most 4n+2 logical requests suffice including validation. The sum is an accounting consequence, separate from the measured controller theorem.
* **Certificates.** Multiplying primal rows by nonnegative w with Σαw=1 gives an upper bound for every real feasible objective once the column bounds and dual upper-bound prices are included. A matching feasible point proves optimality. For d box variables and m rows, the checker charges 4md+9m+7d+4 size tests and rational operations. This model excludes indexing and per-bit costs.
* **Widths and runtime.** The reviewer checked the determinant ratio bound, the four job budgets and their composition in [COMPLEXITY.md](COMPLEXITY.md). Only the active mask recurs, so the nested width estimates have fixed depth. Lean proves the conditional widths and the bound on the charged padded format. The polynomial-time implication separately uses exact rational LP by the ellipsoid method, strong duality, conversion to basic solutions and ordinary bit arithmetic. No verified binary parser, LP solver or compiled time theorem is supplied.
* **Other interfaces.** The executable Fourier–Motzkin solvers have no polynomial-time guarantee. The abstract controller's fixed-cost dispatch uses handles. Its dense protocol may transfer cubic real output. The one-agent `no_value_decider` theorem excludes a deterministic exact tester that always terminates with point values alone on the general class. It leaves the explicit table and exact optimization contracts available.
