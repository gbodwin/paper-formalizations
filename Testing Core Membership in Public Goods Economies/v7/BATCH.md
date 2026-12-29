# A rational implementation of the batch controller

This fifth checkpoint answers the membership question in Theorems 3 and 17 for the rational lower-envelope representation in [EXACT.md](EXACT.md). It implements the four requests in the corrected [controller](ORACLE.md). All deviations still range over the real cube. No external LP existence, duality or exact arithmetic oracle is assumed for this implementation.

## Entry point

Run `lake --wfail build PublicGoods` and then `lake env lean -DwarningAsError=true --run checks/RunBatch.lean`. This small client contains complete examples including a boundary, an exact tie and a nontrivial dual matrix.

For n ≥ 1 supply rational actions a and n tables D of k+1 affine pieces with rational intercepts and n rational slopes. The utility is their pointwise minimum. The checker requires strictly positive cross coefficients on every piece and values of the envelope in [0,1] throughout the cube. Own slopes can have either sign. Repeated pieces are allowed. See `Exact.valid_iff` for the precise input restriction.

* `Exact.validatedBatch D a` returns `none` for an invalid table or reference. A returned record has a Boolean core verdict and request count. Use `Exact.batchQ` if validity has already been checked.
* `Exact.batchQ_spec` proves a legal path through the actual `Transport.controller` code, the exact equivalence with the all-real core predicate and the request bound. `Independent.rational_controller` proves the separate finite-coalition statement and agreement with the exhaustive fourth-checkpoint classifier.
* This controller reports a decision. The exhaustive `Exact.run` remains available when a checkable blocking witness is desired. The new decision procedure never calls the coalition enumerator.

## Requests and proofs

### Floor and gain

The minimum of uᵢ(a)−uᵢ(0) is computed by finite rational minimization. A negative result rejects. Otherwise solve the grand gain problem on the whole cube. A positive result rejects. For each nonempty active set S, maximize the minimum gain relative to the original utilities, with caps from a and outsiders fixed at zero. `floor_spec`, `grand_spec` and `projected_gain` certify the replies. Positive projected gain rejects. After a nonpositive result Lemma 18 supplies the no-improvement premise needed by the price construction.

### Prices

Let x be the maximizing profile, zero outside S. Use a unit-cube variable tᵢⱼ for each ordered pair and set Yᵢⱼ=xⱼtᵢⱼ. Only active pairs affect the constraints. `grid_surj` proves that this covers every real admissible matrix, including xⱼ=0. At each diagonal position (i,i), write one affine row per piece for uᵢ(Yᵢ)−uᵢ(x). At each off-diagonal position (i,j), write the row Yⱼⱼ−Yᵢⱼ. With m active agents and no repetitions there are m(k+1)+m(m−1) initial rows. The formal bound `grid_size` uses m(k+1)+m². Coordinates are flattened on the full n² grid.

Each row carries a unit weight matrix at its originating position. Eliminate one variable by the same endpoint and opposite-slope combinations as in the fourth checkpoint. Endpoints keep the weight matrix. A pair with slopes p and −q, both p and q positive, receives the convex combination with weights q/(p+q) and p/(p+q). The resulting matrix remains nonnegative and normalized. At every stage, the corresponding weighted sum of the original **real margins** is bounded above by the remaining affine row. See `tracked_cut`, `tracked_end` and `grid_tracked`.

If every terminal intercept were strictly positive, `eliminate_positive` would reconstruct a rational grid point with all margins strictly positive. This contradicts `no_margin` by `grid_iff`. Thus some terminal intercept is nonpositive. The solver chooses the first such row. Its matrix w defines the continuous linear functional p(M)=ΣᵢⱼwᵢⱼMᵢⱼ on active indices. The universal inequality p(M(Y))≤0, normalization and monotonicity are exactly `Economy.Multiplier x p 0`. Degenerate and tied rows need no tie-breaking hypothesis.

`priceCheck` regenerates the elimination and accepts any table matching a nonpositive terminal certificate. `pricesQ_checked` proves that the documented solver returns an accepted matrix whenever the price request is legal. `priceCheck_sound` proves that every accepted matrix satisfies the real universal condition. The checker may reject a valid multiplier obtainable by another dual method. It is a replay checker. The solver uses a zero fallback only for inputs where no certificate is found. The legal-request theorem excludes this branch. `priceBuffer_eq` proves equality with the finite array representation.

### Residual

Write y=x−v, the remaining contribution. The box solver supplies y≥0 and outsiders zero. Add three rows per active i.

1. Require yᵢ≤xᵢ.
2. If wᵢᵢ=0 require yᵢ≥xᵢ. Otherwise repeat yᵢ≥0.
3. Require Σⱼ wᵢⱼ(xⱼ−yⱼ) − (xᵢ−yᵢ)Σⱼ wⱼᵢ ≥ 0.

`residual_iff` proves equivalence to the original LP. A zero row caps the auxiliary gain at zero. Zero reduction gives feasibility. The lower-bound reconstruction of the solver produces a coordinatewise minimal feasible point, as proved by `minimal`. Here it is also the **least** feasible point. In reduction coordinates, the maximum of two feasible reductions stays feasible. For each row choose the vector attaining the larger own reduction. All other reductions can only increase the weighted incoming sum. Eligibility is preserved even when a diagonal vanishes. Thus residuals are closed under coordinatewise minimum. Intersecting the computed point with any competitor proves it is below that competitor. See `lp_sup`, `residual_inf`, `bottom_spec` and `least_pack`.

Return the sum of residuals followed by the original-index vector y. The least point uniquely minimizes this sum. `packQ_spec` proves that equality with the recomputed packet accepts exactly the admissible optimal packets for a nonnegative price functional. This checker also re-solves the problem. Neither checker is an extra controller request.

## Control and costs

`Follows` is a relation on the actual typed program. An ask step supplies a value of that request’s answer type, which includes its feasibility and optimality proofs. A branch step carries its comparison proof and a halt has the specified Boolean. The relation counts asks. `iterate_spec` and `batchQ_spec` construct this execution while proving the verdict directly. A positive residual sum continues with precisely the indices whose residuals are positive. `pack_progress` proves strict shrinkage and preservation of every possible block. At zero sum the controller accepts. The zero-fuel branch cannot be reached with a nonempty surviving set. The correspondence allows a legal choice at each request. It does not define a uniform computable backend on all abstract economies and real functionals.

Two preliminary requests and at most three requests per round give **3n+2**. Validation is separate. It includes one upper-range optimization predicate per agent. The code uses finite vectors to retain prices across residual calculations. A trial with delayed evaluation exceeded 60 seconds on the three-agent example. The finite-array version completed the whole example suite. This observation is specific to the measured interpreter and inputs.

The call count is logical. The solver uses Fourier–Motzkin elimination, which may generate many rows and large rational numbers. There is no polynomial bit-cost bound, compiled machine proof, or linear wall-time claim. The previous dense transfer theorem and the impossibility for point evaluations of arbitrary utilities still apply in their respective models.

## Independent checks

The separate specification in `checks/Fidelity.lean` uses direct coordinate formulas for the real weighted-margin inequality and for maximal total reduction. `record/matrix_checks.py` reads the six price and residual replies in `record/batch.log`. For these examples it uses exact fractions to maximize the separable weighted margin on each affine cell and enumerate residual polytope vertices. It checks the reported residual against every such vertex. These checks are specifically for the examples and do not replace the general proofs. The independent formal restatement shares the Lean kernel. No separate human review is claimed.


## Compact LP extension

[The sixth checkpoint](COMPLEXITY.md) supplies a separate certified LP interface for the same rational table subclass. It uses dual row multipliers to build prices directly. The exchange budgets count padded binary fields, whereas the earlier dense protocol counts real words. The solver, checker and validation assumptions are specified separately.
