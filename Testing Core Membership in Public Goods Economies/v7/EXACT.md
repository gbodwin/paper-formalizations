# Exact search with rational affine pieces

**Scope.** This fourth checkpoint supplies an executable subclass and a different search strategy for the membership question in Theorems 3 and 17. The search needs no optimization oracle. The admissible deviations are still all real actions in the closed cube. The earlier by-reference controller has its own [solver contract](ORACLE.md). This chapter describes the fourth checkpoint. The [fifth checkpoint](BATCH.md) additionally implements all four requests for this subclass.

## Using the Lean code

After `lake --wfail build PublicGoods`, run `lake env lean -DwarningAsError=true --run checks/RunExact.lean`. The file gives complete input examples. All definitions below are in `PublicGoods.Exact`.

* `Data n k` assigns each agent p = k + 1 rows. Each row contains a rational intercept and n rational coefficients. Rows can be repeated. The utility of an agent is the minimum of its rows evaluated at x. Use `payQ` for rational profiles. `pay` gives the real semantics.
* `run D a` checks the rational reference and table. The outer `none` means invalid input. A report with `finding = none` means core membership. A report containing a witness gives the coalition, a rational action vector and a strictly positive lower bound on each member's utility gain. Agent labels begin at zero.
* `check D a w` checks a proposed deviation with rational arithmetic alone, without search. It verifies nonemptiness, action bounds, all outsider zeros, the strictly positive margin and the gain inequality for each member. A member may contribute zero. Membership tests ignore repetitions. Input validation is separate.
* `classify` skips input validation. Its core theorem requires `Valid D`. The reference should be in the cube for the economic interpretation. `run_ok`, `Independent.table_valid` and `Independent.table_verdict` cover the validated interface.

## Why these tables fit the model

The paper assumes continuity, concavity, strict spillovers for fixed own action, and values in the unit interval. A finite minimum of affine functions is continuous and concave. We require each piece to have strictly positive coefficients on all other agents and allow any own coefficient. The strict inequality follows by choosing a minimizing piece at the larger profile. This sufficient representation condition may reject a harmless redundant piece. There is no smoothness restriction in the membership problem. The class includes linear swap utilities and kinks. The earlier quadratic deletion counterexample is outside this class.

The lower range test checks the intercept plus the sum of negative coefficients for each piece. The minimizing corner realizes this bound. To check the upper range, maximize the minimum of all pieces of one agent minus one over the cube, capping the auxiliary gain at one. A positive result is equivalent to existence of a range violation. This works even when some individual piece exceeds one. For example min(2x, 2−2x) passes. `valid_iff` proves exact range validation together with the stated coefficient restriction. Theorems `low_iff` and `upper_iff` prove the two directions separately.

## Solver proof

For an active list C, subtract each member's utility at a from each of its own rows. The result has exactly |C|p rows. Each row r gives an inequality z ≤ r(x). Require z ≤ 1, actions in the cube and zero actions off C. For nonempty C and valid input the upper cap loses nothing since a gain is at most one. `Independent.table_max` checks the unrestricted real comparison with explicit coefficient sums.

Eliminate a free coordinate t. Write each row as b + pt where b depends on the remaining coordinates.

1. Keep each endpoint maximum b + max(p, 0). This handles the two cube bounds and rows with zero slope.
2. Pair every positive slope p with every negative slope −q. For rows b + pt and d − qt, keep (qb + pd)/(p + q). The inequality for this pair says the required lower bound on t from the first row is at most the upper bound from the second row.
3. After all eliminations, set outside coordinates to zero and take the minimum of one and the remaining intercepts. Backwards, choose the maximum of zero and all lower bounds (z−b)/p for positive slopes. The endpoint rows ensure that this choice is at most one. The pair rows ensure that every negative-slope constraint holds.

`project` transports **every real** feasible value forward. `restore` constructs a rational lift for a rational solution. `solution` combines these into attainment and a global upper bound. A real block has a strictly positive minimum gain over its finite coalition. Therefore a rational block exists whenever a real block does. Zero optimum is an exact tie and never suffices. `teams_cover` supplies every nonempty coalition. `classify_iff`, `classify_some` and `check_sound` finish the proof.

For a separate projected stage, `stage D a c ids` scales column j by the rational cap cⱼ, solves on the unit cube, then multiplies each coordinate of its answer by its cap. Every real point in the smaller box has a preimage, even when a cap vanishes. For nonempty active sets `projected_gain` gives the earlier `Economy.Opt` and equality with the optimum gain. This covers the active projection and the original target profile. The full controller additionally requires prices and a residual optimization. Those two additional requests are implemented in the fifth checkpoint.

## Costs and practical limits

* The input has np(n+1) rational table entries and n reference entries. The proof counts logical rows. Coefficient vectors in Lean are functions and can recompute values.
* `cut_length` bounds one projection of m rows by m + m². Define B(m,0) = m and B(m,d+1) = m + B(m+m²,d). `volume_bound` counts every row in the lists at all levels, including initial and terminal lists. Repeated rows count separately.
* The report counts at most 2ⁿ coalition solves, with empty coalition skipped and early exit on success. The sum of their row counts is bounded by the recorded calls times B(np,n). These are `classify_bound` and `gain_volume`. The report excludes validation. In the range predicate there is one upper test per agent, each bounded by B(np,n) via `upper_volume`. The separate `stage_volume` bound assumes an active list of length at most n.
* This is combinatorial accounting. List generation, coefficient arithmetic, denominators, expression recomputation, allocations, compiler behavior and elapsed time are outside these bounds. Fourier–Motzkin elimination can grow rapidly. This implementation is suitable for small examples. The faster request count of the earlier tester assumes exact primal and dual access.
* A finite rational table reveals the entire function. `ValueBarrier.no_value_decider` still precludes a general terminating deterministic decision procedure from point evaluations alone. External reference [15] and the general exact solver remain separate issues.

## Independent checks

The coordinate restatement in `checks/Fidelity.lean` uses its own utility formula, feasibility, admissibility and finite-coalition stability predicates. It shares Lean and the project proofs.
