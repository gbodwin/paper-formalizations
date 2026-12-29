# Ordered completion for Theorems 1.1 and 1.2

## What the paper claims

The versioned extraction at L19–51 ends the abstract with “All of the above spanners can be constructed in polynomial time.” This is an internal claim. The five constructions there are the two pairwise ε-dependent bounds (1.1 and 1.2), the all-pairs +4W bound (1.5) and the two lightness bounds (2.1 and 2.2). It specifies no arithmetic encoding, probability convention for time or machine. The separate +2W and demand-sensitive +4W results in 1.3 and 1.4 are outside this sentence's explicit list. The reference to running time at L267 concerns prior experimental work.

This section records the first two constructions on positive rational tables. The [subsequent cost analysis](runtime.md) adds the other three, including Prim selection in place of existential minimization over connected subsets. It spells out the dense, padded operation model and the limits of the operand bounds.

## Exact contract

Finish.run accepts a finite table of unique undirected non-loop edges with positive rational weights on Fin n, a finite set P of ordered demands, a Boolean mode and positive rational ε. It rejects invalid tables and nonpositive ε. PhaseCheck.add2 and PhaseCheck.add6 unpack the two guarantees in scripts/Contract.lean. Write p = |P|. Mode false gives (c,k) = (2,3), true gives (6,4). For every shortest walk π of every reachable demand, the output admits a walk costing at most cost(π) + (c+ε)maxWeight(π). Every output edge inherits its input weight. With R = ⌈8/ε⌉,

    |E|^k ≤ [2 (3 + 72 (R+1))]^k n^k p.

The coefficient before taking the kth power is ≤ 294 + 1152/ε and hence ≤ 1446/ε for 0 < ε ≤ 1. The Oε bounds at L25–35, L503–508 and L563–564 hold. The 1/ε shorthand at L556–562 and L584–587 should be read for small ε. A uniform 1/ε bound with a common constant over unbounded ε would fail even for path graphs with a single demand between the ends. Every one of the n−1 edges remains necessary. This clarification is elementary arithmetic and a graph observation outside the Lean contract.

## How it runs

* Return the empty graph on zero demands. Otherwise scan 0 through p for the least d with p ≤ d^k. Set m = floor(n/d^(k−1)). This integer reading allows m = 0, addressed by the earlier m+1 charging argument.
* At each vertex take its d cheapest incident edges, or all if fewer. Use vertex order to break ties. Compute a shortest walk for each demand, minimizing its heaviest edge second. This makes its budget sufficient for every shortest tie. Each table uses n−1 rounds at missing-edge budget zero, with all edges allowed on the first pass.
* Determine every missing list against the same initial seed. Buy the first and last m missing edges or all if at most 2m are missing. The frozen choice accords with the disjointness discussion at L304–307. L294–297 also permits a sequential reading. The algorithm omits the optional early skip.
* Repeatedly take the smallest peak, then least distance, then first remaining demand in vertex order as in L282–285. Check its budget by a table restricted to current edges. On failure union the recorded middle into the graph. Unreachable demands have a blank record and a failed check leaves the graph unchanged. The bound follows by telescoping the earlier potential inequality along these exact updates. The proof uses a repaired neighborhood count for the six mode.

### Why the timing of purchases matters

On 13 vertices take unit edges 01, 12, 23, 24. Attach two private leaves to each of 0, 3 and 4. Connect each of 1 and 2 to both remaining vertices. Every added edge weighs 3/4. Take demands (0,3), (0,4), ε = 1/3, six mode. Then d = 2 and m = 1. The seed consists of the ten cheaper edges. Frozen purchases add 01, 23 and 24. Both demands now have length 7/2, so 12 stays out. With sequential recomputation, in either order, the second demand is still disconnected and buys 12 and its own last edge. The verified guarantee does not identify the two graphs.

## Operation counts and limits

Let e be the input table length. Counters in the returned Report count events of the actual procedure. The adjacency and minimum-selection probes in start are at most n(n+2pn). There are exactly p visits, p(p+1)/2 candidate entries across the selection lists and S = 2p(n−1)n² neighbor slots across all searches. The adds field counts up to p failed tests or union attempts, including empty unions. It does not count successful edge insertions. These formulas include the empty-demand branch.

Finish.logged records the original targets and each later graph and target before its search. Finish.logged_spec proves erasure returns exactly the same result. Replaying Finish.bill on this history counts key comparisons and total path-edge occurrences in both operands. TwoDP.peak_rows and Finish.restriction identify the metered and ordinary rows at each depth. Finish.actual proves tests ≤ S and terms ≤ 2(n−1) tests. The bill is recomputed for diagnostics. It is not additional search work required to produce the spanner.

Finish.schedule defines a separate padded dense scan model. Its units are input validation cells, degree candidates, seed probes, demand activation cells, priority lookup positions, row positions, neighbor positions with cache and path slots, path positions at the final lookups and graph union cells. One path position allows a constant number of weight, price, peak and cut updates, with exact arithmetic. Dense adjacency and edge-set probes are primitives. A row lookup reserves n positions. A job lookup reserves p+1. Each priority entry allows two job reads. The allowance reserves even skipped slots. For v visits, j selection entries, a union attempts, s neighbor slots and b seed probes, the definition is

    (e+1)^2 + 2(p+1) + b + (v+1)n² + (2j+v+p)(p+1)
    + (p+v)n(n+1) + s(1+n+2n) + (p+v)(n+1) + (1+p+a)n².

Finish.budget bounds this formula by substituting the counter bounds, with n in place of n−1 in S. This gives O(e² + p³ + (p+1)(n+1)^4) scheduled units. The formal statement is the explicit inequality in Finish.run_spec. The big-O simplification and mapping to a dense implementation are explanatory. There is no cost semantics for compiled Lean, no proof of a constant-cost dense representation of its lists or finite sets, and no pricing of arbitrary precision rational arithmetic, allocation or physical time. The charged events and comparison bounds carry no assumption about measured execution speed.

## Checks

An independent AI reviewer read the twelve additions, identified the purchase-order distinction and reviewed the trace refinement. The two raw contracts restate the conclusions. A separate Python implementation uses a priority queue for distances, a direct simulator for comparison operands and exact scaled weights. It matches ten Lean runs, including two disconnected cases, empty inputs, shortest ties, a required bridge and the frozen example. Two invalid inputs are rejected. Both sequential orders for the example are also tested. See verification/example_order.log and verification/order_tests.log. Each successful run prints n, p, c, probes, slots, selection entries, visits, failed checks, edge count, schedule and allowance, then an input-order edge mask and the two replay totals.
