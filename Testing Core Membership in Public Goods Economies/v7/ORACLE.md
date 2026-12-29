# Exact optimization and output costs

## Fifth checkpoint

For positive dimensions, rational profiles and validated finite rational lower envelopes, [BATCH.md](BATCH.md) gives an executable implementation of all four requests below. The older sections retain their original general interfaces. A price reply in this subclass is obtained by rational elimination with matrix weights. The residual reply is the coordinatewise least feasible residual. The proof relates this execution directly to `Transport.controller` and counts at most 3n+2 requests after input validation.

## Fourth checkpoint

[Exact search](EXACT.md) implements a finite-table classifier by a separate exhaustive algorithm. For those inputs `Exact.projected_gain` also implements request 2 below, using rational coefficients and arbitrary rational caps in the cube. Requests 3 and 4 in the batch algorithm still use the specified oracle.

## Third checkpoint

The sufficient interface accepts fixed problem templates, a handle for the economy and reference profile, and references to previous numeric answers. Its exact arithmetic includes equality tests. The caller can retain a response by reference and read the first primal scalar in one instruction. The current active set is initially all indices. Later it is the set of strictly positive entries of a specified original-index residual vector. The solver has access to the mask by that definition. The caller never asks for an index, a chosen basis, a safe deletion, or a core verdict.

### Requests

1. **Scalar LP.** Maximize z subject to z ≤ uᵢ(a)−uᵢ(0) for every i. A negative value proves a singleton deviation. The reply is one scalar. See `FloorLP`, `floor_convex` and `solveFloor`.
2. **Gain.** Maximize z subject to z ≤ fᵢ(x)−tᵢ, 0 ≤ x ≤ c. For the grand test use the whole cube. A positive optimum rejects. In the loop with m active agents use the projected economy f, the original utility target restricted to those agents, and the restricted original cap c. The reply is z followed by the primal vector x. `hypo_convex` and `hypo_iff` justify this ordinary primal answer. A positive value in a loop iteration proves a block by the active agents.
3. **Prices.** At a nonpositive optimum x solve the finite hypograph program of `Saddle.lean`. Independent rows Yᵢ lie between zero and x. Use diagonal margins Mᵢᵢ = fᵢ(Yᵢ)−fᵢ(x) and off-diagonal margins Mᵢⱼ = Yⱼⱼ−Yᵢⱼ. Maximize z subject to z ≤ Mᵢⱼ for every pair. The optimal primal point with all rows equal to x and z=0 is known. The requested output is only the m² multipliers on the margin inequalities. They must be nonnegative with sum one, and Σᵢⱼ pᵢⱼ Mᵢⱼ(Y) ≤ 0 for all boxed Y. This last property is dual optimality with the box left in the domain. `multiplier_exists` proves exact attainment by separation. `entries`, `Multiplier.weights` and `prices_encoded` show that the strong dual is fully determined by this normalized array. An oracle returning primal optimizers only need not supply it.
4. **Residual LP.** Output a scalar s and a vector r of n reals. Write v = x−r restricted to active coordinates, with zero residual on all inactive coordinates. Impose 0 ≤ v ≤ x, vᵢ=0 if pᵢᵢ=0, and Σⱼpᵢⱼvⱼ − vᵢΣⱼpⱼᵢ ≥ 0 for all i. Set s to the sum of the residuals and minimize s. This is a linear program once the returned multipliers are fixed. `packed`, `pack_convex` and `pack_iff` establish the affine output representation and equivalence to maximizing total reduction.

### Invariant and termination

A rejected grand test supplies a block. Otherwise weak efficiency places every block below the reference. Every positive component of a block belongs to the coalition and improves its original utility. At an unsuccessful stage Lemmas 18 and 19 in their repaired forms put every such block below x with strict gains for its positive contributors relative to x. The multiplier and balance conditions place the entire reduction segment in the dominated set. Lemma 11 prevents a positive contributor from reaching a zero residual coordinate. Consequently every coordinate with zero residual may be dropped simultaneously, even when x already has zeros. No scan or branch on a zero xᵢ is needed.

`hits_even_zero` establishes that at least one coordinate is lost. If x has a zero then every feasible v agrees there. Otherwise `lp_optimal_hits` applies. `pack_progress` proves the invariant, strict cardinal decrease and equivalence between positive total residual and nonempty next support. The residual vector serves only as a support mask. The next cap is still the restricted original a. A zero total proves stability using the initial scalar LP. Proof-only fuel in `rounds` cannot expire at a nonempty stage.

### Two distinct cost conventions

* **Fixed-width requests.** A request, scalar branch or halt costs one controller instruction. A request includes dispatch and receipt of handles, with a scalar slot for the objectives used in branches. Projecting, applying coordinate tests, evaluating utilities, materializing coefficients, solving, obtaining exact multipliers and forming answer arrays belong to the solver. With this convention preprocessing takes two calls and two branches. A full round takes three calls and two branches. Including halt, `Transport.batch_bound` gives at most 3n+2 calls and 5n+5 instructions for every admissible backend. This abstract instruction count has a linear real-RAM interpretation only under the stated access convention. There is no compiler or bit-complexity claim.
* **Dense transmission.** `Request.serialize` actually constructs the ordered lists of returned reals. The formal run collects these lists as a measurement trace. There are n+2 preprocessing words and m+1, m² and n+1 words in a full m-agent stage. The worst total is n+2 + Σₘ₌₁ⁿ(m²+m+n+2) = (n+1)(n+2)(n+3)/3. This counts outputs only, regardless of whether transfers are lazy or immediately materialized. Charging one copy per delivered scalar adds that many word copies. Per-array metadata, coefficient construction and solver arithmetic are separate. A real implementation need not store the complete trace. The maximal number of reals in any single price reply is n².

The dense bound is **attained** for every n≥1. All agents value mean production and the reference is all ones. Each projected maximizer is all ones. The `sparse` backend can put unit weight on a single diagonal constraint at each stage. Eligibility fixes all other reductions to zero, so exactly one coordinate is removed. `full_rounds` proves the count by induction on the executable controller's logical program tree, and `exact_payload` proves equality for the serialized run. This family concerns the specified dense interface. It does not establish a lower bound for compressed replies or unrelated algorithms.

### Why point values alone do not suffice

`ValueBarrier.no_value_decider` rules out an always-terminating deterministic value-query replacement in the general continuous concave class. For one agent at x=1/2, write t=x−1/2. A baseline payoff 1/2−t² is maximized at the reference. For d in (0,1/2], replace the arc on [−d,d] by 1/2 + min(dt,d²−2dt). The extension agrees at both junctions and at zero. `support` constructs a global affine upper support at each point, proving concavity. The modified utility gains d²/3 at t=d/3. For each finite halting run on the baseline, choose d no larger than the smallest nonzero distance queried from the center. `same_transcript` constructs a positive radius by induction on that run. Every answer and branch is unchanged. This obstruction does not apply to exact symbolic access, a stronger optimization primitive, or approximate decisions with a promised gap.

## Earlier label-based tester retained for comparison

The controller decides core membership for any feasible real profile and any nonempty finite agent set. It uses no derivatives. The relevant modules are Saddle, Queries, Control and Machine, building on Program, Dual, Balance, Removal, Projection and Tester.

## Four requests

* `Query.gain` maximizes the minimum utility surplus on a box. Return a primal handle and the exact optimal scalar. Use the full cube at preprocessing. With mask S later use the restricted original cap, the original utility target restricted to S and projected utilities obtained by zero padding.
* `Query.label` minimizes a linear objective on the unit simplex. Return an optimal vertex in the form of its original index and the optimal scalar. `simplex_lp` proves this is exactly an index minimizing the coefficients. The three coefficient recipes are u(a)−u(0), x and x−v. These include any needed utility evaluation or componentwise subtraction inside the request. Ties allow any optimal vertex.
* `Query.dual` requests optimal multipliers on the finite hypograph program `Primal`. For m active indices there are m² row entries, one scalar z, m² margin inequalities and coordinate boxes. At the queried x, setting every row equal to x attains z=0. Return a handle to nonnegative multipliers of total weight one, dual value zero, with row boxes retained as the Lagrangian domain. `Multiplier` expresses optimality by the resulting upper bound for every boxed row array. This universal property specifies the returned dual solution. It is not an extra list of primal constraints. `primal_convex`, `primal_zero`, `multiplier_bound`, `multiplier_exists`, `multiplier_price`, `entries` and `Multiplier.weights` check the formulation, exact attainment and ordinary array representation.
* `Query.linear` maximizes total reduction over the finite LP on page 5 of the companion. The template reads the diagonal weights and treats zero price as an exact equality. Return any optimal reduction handle. No query assumes a correct decision or a safe deletion.

`finiteSolver` demonstrates mathematical existence by choice. It supplies no numerical method for exact optimization. A generic oracle returning arbitrary primal maximizers need not supply the requested multipliers or vertex labels.

## Conditional controller bound

A query instruction transfers a fixed template, access to the active mask and a constant number of handles and scalar registers. Projection, materialization, assembling coefficients, accessing utility functions, solver work and finding an optimal vertex inside a request belong to the oracle. Results are available through handles plus the specified scalar or original label. No scan of a dense result is charged to the controller in this interface. This is an explicit requirement for the bound.

`Code.run` counts one instruction per request, scalar branch, counter branch and halt. Clearing one mask bit, decrementing the remaining count and jumping back cost three. `clear_simulation` proves the mask and counter update. Initialization is charged by the recurrence `initSteps` for two initial writes, n flag writes with cursor increments and tests, and one exit test. The logical active set is a Finset. Its cardinality is represented by a maintained counter, with a zero test implementing the nonempty branch. Correctness and budgets are preserved by the Plan constructors for all valid replies.

Preprocessing uses two requests and two comparisons at most. Each successful elimination uses at most five requests, the counter check, two scalar tests and three loop instructions. Early exits only reduce this bound. Hence at most 5n+2 exact requests and (3n+3)+4+11n+2 = 14n+9 controller instructions, including dispatch. This count is the semantics of the typed controller. There is no verified compiler to a physical RAM. Fixed-width descriptors and unit-cost handle access give linear additional time in that model. Rebuilding arrays or scanning returned vectors outside the oracle can instead take quadratic or greater total time. The theorem establishes no bound on exact solving, bit complexity or utility evaluations.


## Compact LP extension

[The sixth checkpoint](COMPLEXITY.md) supplies a separate certified LP interface for the same rational table subclass. It uses dual row multipliers to build prices directly. The exchange budgets count padded binary fields, whereas the earlier dense protocol counts real words. The solver, checker and validation assumptions are specified separately.
