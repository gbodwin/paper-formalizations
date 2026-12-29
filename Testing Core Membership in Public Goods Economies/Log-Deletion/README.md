# Testing Core Membership in Public Goods Economies

[Combined statement map and current scope](../README.md) · Log-Deletion

## Theorem 17 by logarithmic deletion · Lean supplement

For every positive number n of agents and every outcome a in the closed unit cube, this replacement algorithm decides core membership with at most **7n + 2 exact primal convex optimizations** and **14n + 6 controller events**. With fixed request routines and solver outputs resident in real-RAM memory, the additional real-RAM time is O(n). This recovers both asymptotic bounds of [arXiv:1705.01570v1](https://arxiv.org/pdf/1705.01570v1), Theorem 17, under the explicit oracle convention below. It leaves the counterexamples to steps of the printed algorithm intact.

The proof covers all continuous concave utilities in the paper. In particular it requires no smoothness, quantitative spillover bound, description of the derivatives, supporting prices, rational data or condition number. A block is a real cube point supported on a nonempty coalition at which every member strictly improves. Members may contribute zero. Utilities map the cube to itself. Increasing others' coordinates weakly with at least one strict increase strictly benefits an agent whose own action is unchanged.

**Checked interface.** Read Fidelity.lean first. PublicGoods.Checked.core_test expands the coalition quantifiers and proves the decision equivalence, query count, event bound and scalar bound for any uniformly bounded per-event charge. PublicGoods.Checked.all_ties states the key safe deletion result independently of the controller. PublicGoods/Registers.lean records the storage layout and the resulting cost theorem. The real-RAM implementation argument below explains the uniform charge. The Lean development is at the level of a mathematical oracle algorithm and annotated traces, without a machine-code compiler or a simulation of a physical RAM.

### 1. Use only the capped conclusion of Lemma 18

Start with two tests. If the minimum of u_i(a) − u_i(0) is negative, a singleton blocks at zero. If the maximum over the full cube of the minimum gain over u(a) is positive, the grand coalition blocks. Otherwise the join argument in the imported theory bounds every blocking action by a. Keep the invariant that all positive contributions of every block belong to the active set S. Once S is empty the zero test rules out any remaining block.

On S use the projection U obtained by padding inactive coordinates with zero. Keep c = a restricted to S and t = u(a) restricted to S. Spillovers give U(c) ≤ t. Maximize a primal scalar g subject to 0 ≤ x ≤ c and g ≤ U_i(x) − t_i for every active i. Any optimizer will do. A positive value gives an actual block by S. Otherwise, the capped Lemma 18 gives U(x) ≤ t and no y in [0,x] strictly improves all utilities over x. This conclusion does not require global Pareto efficiency in the projected economy.

Consider any b in [0,c] with U_i(b) > t_i whenever b_i > 0. Every surviving block projects to such a b. By Lemma 19, b ≤ x. Indeed, if some b_i exceeds x_i, the coordinatewise join of b and x increases the minimum gain strictly. At a coordinate unchanged from x this follows from strict spillovers, and at one raised to b_i it follows from that contributor's strict improvement. Thus any zero coordinate of x can immediately be deleted. In what follows all x_i are positive.

### 2. Find a strictly positive common scale in two requests

Every candidate b has a missing coordinate j, since otherwise b would strictly improve all utilities over x. Put w_i = 1 − b_i / x_i. We need a uniform strict lower bound for these reductions even if the utilities are very flat.

For i different from j, take x, zero out j, and replace coordinate i by (1 − r)x_i. Call this point T_ij(r). Define

    C_ij(r) = r + max(0, U_i(x) − U_i(T_ij(r)))      for i ≠ j
    C_ii(r) = 1.

These functions are convex and continuous on [0,1]. Each is positive, by strict spillovers at r = 0 and the first term at r > 0. Minimize their sum over the product cube with one independent r_ij per ordered pair. This is a single convex problem. Every answer minimizes each term separately, by single-coordinate replacement. The next scalar problem returns M, the smallest of the resulting costs. We have 0 < M ≤ 1, including for a singleton. Set d = M/2.

For a positive contributor i choose a missing j. The trial T_ij(w_i) dominates b with the same own action. Hence its utility to i exceeds U_i(x) and C_ij(w_i) = w_i. For noncontributors w_i = 1. Thus **every w_i exceeds d**. This scale is obtained without search or an accuracy parameter. See ScaleCost and Calibrate.

### 3. Delete an index via a convex problem in logarithmic coordinates

Maximize the minimum over i of F_i(z) subject to log d ≤ z_j ≤ 0, where

    R_i(z)_j = x_j (1 − d exp(z_j − z_i))
    F_i(z)   = U_i(R_i(z)) − U_i(x).

All rows lie in [0,x]. In row i the own action is constant, and every other coordinate is concave in z. Concavity of U_i and monotonicity in the other coordinates make F_i concave. The objective is continuous and concave on a compact convex box. Take any maximizer z.

* Its minimum payoff is nonpositive. Otherwise the common point with entries x_j (1 − d exp(z_j)) would strictly improve everyone. For each i this point mixes x with row i, assigning positive weight exp(z_i) to the row.
* Every i with z_i > log d attains the minimum. If slack, lower z_i slightly. Continuity preserves that row's slack while strict spillovers strictly improve every other row. Finiteness gives a contradiction.
* Subtract max z from all coordinates for the proof only. The box is preserved, all rows are unchanged and the maximum becomes zero. Any maximizing coordinate k is safe to delete.

For the last assertion assume b_k > 0. Choose i minimizing w_i / exp(z_i) after normalization. The minimum is below one by coordinate k. Consequently b_i > 0 and exp(z_i) > w_i > d, so row i is tight with payoff at most zero. Mix x with b assigning weight d / w_i to b. This lies strictly between zero and one and strictly benefits i. The mixture agrees with row i at i and lies weakly below that row elsewhere, by the minimizing ratio. The row must therefore strictly benefit i, a contradiction.

This proves b_k = 0 for every such b, including all ties among maximizers. It supplies a safe deletion directly without optimizing over the nonconvex set of normalized reductions. Neither the common point nor the mixtures need to be computed. See LogRows, TightLog, Contact and Calibrate.

### 4. Return the label as a primal scalar

A minimum of known entries v_i is the one-variable LP maximizing m subject to m ≤ v_i for every i. After that solve, maximize L over two variables subject to

    ρ ≥ 0,     L ≤ f_i + ρ (v_i − m)   for every i,

where f_i is the original distinct real label of agent i. The smallest label among minimizers bounds L from above and is attained by taking ρ sufficiently large for the finitely many positive gaps. The feasible set can be unbounded. The optimum is finite and attained. Thus the first coordinate of any answer is a valid label. Apply this with v = x if its minimum is zero or v = −z otherwise. See SelectIndex.

### 5. Accounting for both resources

The following is the exact primal interpretation used here. Theorem 3 leaves implementation of a convex programming oracle open. Theorem 17 specifies a count of convex optimizations and additional real-RAM time. Version 1 does not prescribe a serialization format for convex programs or answers. Use fixed routines for the stated objectives and constraints, with arguments passed by reference. An optimization returns an arbitrary exact primal maximizer in a designated RAM buffer. Every program invoked is finite dimensional, convex with the appropriate objective sign, feasible and attained. The interface needs neither dual answers nor a special tie contract. No request invokes another optimization in its definition.

| Stage | Requests in order | Maximum calls |
|---|---|---:|
| Prechecks | zero comparison minimum, grand gain | 2 |
| Positive gain round | projected gain | 1 |
| Zero coordinate round | projected gain, minimum x, label | 3 |
| Other round | projected gain, minimum x, product costs, minimum cost, logarithmic rows, minimum of −z, label | 7 |

The controller terminates or appends one verified active label on each round. There are at most n rounds. The prechecks take at most four events on the continuing branch, each round takes at most fourteen including loop control, and empty termination takes two. PrimalOps and LogController also bound the early exits. The imported v7 supporting-price construction is unused by these requests.

**Constant scalar work per event.** Initialize real labels 0 through n−1 by successive additions in O(n) time. Reserve storage by advancing base addresses for an n-entry label stack and separate answer slots of widths n+1, n², n, 1 and 2 for gain, product, row optimizer, minimum and label respectively. These are capacity bounds. The solver writes its own outputs and the controller need not clear buffers. Store the halved minimum cost separately before reusing the minimum buffer.

* A dispatch passes a fixed routine identifier, n, the input and utility references, the label and deletion-stack references and length, the relevant retained answer addresses, scalar parameters and destination. This takes a bounded number of word operations independent of n.
* Branches read only fixed first scalar locations or the remaining count. A halving is one scalar arithmetic operation plus loads and stores. Push the selected real label into the next stack location, advance the pointer and decrement the remaining count. Branches and jumps take bounded scalar time. There is no conversion from an arbitrary real label to a machine address.
* The solver interprets the active indices using the stack, in original order for every request of that round. Projection, zero padding, utility evaluation, pair trials, row formation, and access to retained primal entries are part of evaluating the displayed objectives or constraints. For example the minimum-cost constraint reads r_ij directly and evaluates C_ij(r_ij). The controller never constructs a dense coefficient array. A direct full evaluation may involve m² pair terms or m rows on m active indices, plus projection and screening costs. These costs belong to the optimizations and can be large.
* Exponentials occur inside the exact convex program. The lower bound can equivalently be written d exp(−z_i) ≤ 1, as proved in Registers. The scalar controller uses neither exponentials nor logarithms. The result requires an exact optimizer admitting these functions of the utilities. It gives no implementation by finite point evaluations, algebraic-only optimization, or approximate optimization.

Thus under this representation some fixed B bounds every event and the additional time is at most B(14n+6) plus initialization. If an interface requires external copying of whole answers, prechecks can return n+2 scalars and a full round on m agents returns m²+2m+6 scalars, as reflected in Registers.dense. Copying all such outputs could incur cubic overhead. The linear extra-time claim does not extend to that convention. No bit-complexity or solver-time guarantee follows.

### Source and reproduction

The pinned reader lines in source.json locate Theorem 3 and its oracle discussion at 143–163, arbitrary utility access at 207–212, the model at 237–302, Theorem 17 at 578–588, Program 3 and Lemmas 18–19 around 619–707 and the later deletion argument around 709–822. This supplement proves the existential testing theorem by a replacement for the deletion step. It does not certify the literal Program 4 or restore global Pareto efficiency to capped maximizers.

Run bash verify.sh in the extracted archive with the pinned Lean toolchain and mathlib dependencies available.
