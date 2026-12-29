# §3.3 · Outgoing-only clustering for stretch three

The aside after Lemma 3.5 in [arXiv 1606.07864v1](https://arxiv.org/abs/1606.07864v1), lines 525–527, holds with two accompanying changes. Put the first d outgoing arcs of each tail into the residual and keep representatives even at free heads. The [main construction](SCOPE.md) continues to use whole neighborhoods. The variant has its own proof root and no numbered theorem depends on it.

## Qualified variant

Choose the least sampled outgoing neighbor as each vertex’s color whenever one exists. Keep that spoke, then keep the lexicographically first incoming arc per nonempty (tail color, head vertex) bucket. If u→v is unpaid, u has more than d outgoing neighbors. On the hitting event let c be its color. A representative z→v exists for (c,v). The two spokes and that arc give the walk u,c,z,v. This works even if v has no color.

The declaration `DynamicSpanners.Outgoing.repaired` proves containment of both outputs, the residual outdegree bound d, the witness bound n+n|S| and this conditional three-edge guarantee for arbitrary finite ordered vertex types. The remaining conversion to the dynamic statement is analytic.

* Apply the [Bernoulli Lemma 2.3](DynamicSpanners/Hitting.lean) with q=d to all n outgoing neighborhoods at each of 4n³ predetermined snapshots. Substitute the full vertex set for rows of size at most d and pad shorter sequences. Here 1≤d≤n, a≥1 and r=4n⁴. Include each vertex independently with probability min(x/d,1), where x=a ln(4n⁵)+1. Joint success has probability at least 1−n^(−a), and |S|≤3xn/d. The input is oblivious.
* A toggle of u→v changes one outgoing row. Its sorted prefix changes in at most two arcs by insertion or deletion with a possible boundary replacement. It remains a suborientation. The split prefix implementation is proved in [PrefixOps](DynamicSpanners/PrefixOps.lean). No row of incoming neighbors has to be scanned.
* Only the color of u can change. Keep the outgoing neighbors and sampled subset ordered. Repost the old and new outgoing arcs of u if necessary. After rescanning at most 2Δ arcs across both states, all buckets agree, where Δ bounds pre- and post-edit outdegrees. Maintain minima and reference counts for spokes and representatives. Worst-case dictionary time is O((1+Δ) log n) and the charge is deterministic once the palette is drawn.

Keep the residual as well to obtain a full three-spanner. It adds at most nd arcs. As in Corollary 3.3, take d of order √(n log n) to obtain O(n^(3/2)√log n) edges. The [same probability convention](SCOPE.md) applies. The five-edge argument still requires a color at each endpoint.

## Why both changes matter

### Keeping the whole-neighborhood residual

The counterexample uses the paper’s whole-neighborhood residual B and undirected walk semantics. Choose d≥1 and n=2d+2. Number the vertices from 0. Let u=2d, v=2d+1. Start empty and insert the leaf arcs in a fixed order before the bridge.

* The first d leaves point to u.
* The next d leaves point to v.
* Insert u→v last.

All 2d+1 insertions are legal and fit in the source horizon. Both hubs see their d leaves before the other hub, so B omits both orientations of the bridge. The only outgoing neighbor of u is v. If v is not sampled then u is free. The sink v is always free. The bridge cannot be a spoke or an incoming representative from a clustered tail. Every other input edge stays on its own side of the cut. Thus even adding B leaves the two hubs disconnected.

[Outgoing.lean](Outgoing.lean) defines the outgoing-only color and allows rule-2 representatives into **all** heads. Removing representatives into free heads gives the more restrictive printed rule, which cannot restore connectivity. [DoubleStar.lean](DoubleStar.lean) proves the obstruction for every d and every palette missing v. The declaration is `DynamicSpanners.Outgoing.obstruction`. In particular the graph is simple, the bridge belongs to the input but is unpaid, and no walk of any length connects the hubs in the resulting union. No premise that a large neighborhood was missed is needed.

Under the printed Bernoulli law the probability of this event is 1−min(x/d,1), where x=a ln(4n⁵)+1. For fixed a this tends to one along n=2d+2. This uses just the one-vertex marginal. Even hitting every outgoing neighborhood larger than d does not help here because every outdegree is at most one.

### Restricting representatives to clustered heads

Even with outgoing-prefix payment, the head may be a sink. For example, orient a star of d+1 leaves away from its hub. Order the leaves by vertex ID and sample the first leaf alone. The hub is hit and its only spoke goes to the first leaf. The last leaf is free, its incident arc is unpaid, and omitting representatives into free heads isolates it. This argument concerns the clustered-head restriction of rule 2 at lines 390–391 and is analytic.

## Verification

[Outgoing.lean](Outgoing.lean) proves the conditional snapshot guarantee. [DoubleStar.lean](DoubleStar.lean) imports it and proves the obstruction. [CheckOutgoing.lean](CheckOutgoing.lean) audits both modules. Run [verifyApproved.py](verifyApproved.py) in the locked Lean environment to include this root alongside the main construction. The [independent Python test](checks/test_outgoing.py) enumerates small double stars and every simple orientation on four vertices, including missing edges, all quotas 1 through 4 and every palette. The test implements the definitions independently of Lean.
