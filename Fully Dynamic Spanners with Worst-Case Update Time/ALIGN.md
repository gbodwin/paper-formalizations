# Fully Dynamic Spanners with Worst-Case Update Time

Greg Bodwin and Sebastian Krinninger · [arXiv 1606.07864v1](https://arxiv.org/abs/1606.07864v1) · 25 June 2016

All three main results retain their stated stretch, size and worst-case update bounds in the paper’s ordered-dictionary model. Two intermediate size claims need corrections. The probability guarantee is for a prescribed observation time or for simultaneous success over a fixed polynomial horizon. This is a corrected proof package for the original v1 results, independent of the authors’ published text.

Start with [Approved.lean](Approved.lean) for the joint construction and [Snapshots](DynamicSpanners/Snapshots.lean) for the original sampling law. See the [source ledger](SCOPE.md) for the distinctions between Lean proofs, analytic arguments, source errors and cited background.

## Source check

The current arXiv submission history lists only v1, submitted 25 June 2016 at 01:40:09 UTC. The current [HTML rendering](https://arxiv.org/html/1606.07864v1) confirms the formulas and quantifiers for Lemmas 3.1, 4.1 and 4.3, including the unrounded residual inequality, as well as the outgoing-only loops in Appendix A. The TeX archive was unavailable in this environment (HTTP 403). The SHA-256 of the earlier line-labeled extraction is `f875da32c25a0a79e29aba4e5b3f286c17a60e12c6b1cfe6137288312c3a5870`. Line numbers below use that extraction. This hash describes the extraction only. No conference or journal substitution was made.

## Lemma 4.1

**Original, L555–567.** For all integers 1 ≤ s,d ≤ n, maintain an undirected partial graph A and oriented residual B over 4n² edits to an oriented input G. Each input edge outside B has distance at most three in A. With Δ the maximum outdegree of G, size is O(Δ n² log n/(sd)), residual outdegree is at most Δd/s, and at most four residual edges change per update. The worst-case time is O(s log n), with high probability against an oblivious adversary.

**Counterexample.** On an oriented matching with n=2m, Δ=1, s=n, d=n/2, the residual cap is 1/2. B must be empty. Every one of the m edges is necessary in A, whereas the size expression is only 2 log n. The prefix of m disjoint insertions starts empty, and legal deletion/reinsertion pairs can follow it. [matching_obstruction](DynamicSpanners/Obstruction.lean) proves the cardinal obstruction for any bound below m. The divergence of m/log n is elementary. This refutes the uniform claim for either a lifetime or a snapshot interpretation of Δ. Rounding the number of groups upwards while dropping its ceiling in the residual inequality is unsound. The proposed partition by current degree also fails after deletions. For s=1, insert two arcs from one tail, delete the first, then insert a third. The rule assigns it to the occupied second group.

**Corrected statement, [lemma41](AlignChance.lean).** Start empty on a fixed ordered set of n ≥ 2 vertices. Fix s,d as above and a declared outdegree cap D for the lifetime. Fix the oriented sequence independently of the random tape. Legal updates toggle one ordered arc and keep a simple orientation. All distances and containment use the undirected projection. B can reorient edges, with at most one direction per edge. This is consistent with the whole-neighbor residual rule of L392–394. Put

    x = (p+7)(floor(log₂ n)+1)       for a fixed integer p ≥ 1
    τ = min(d, floor(Dd/s))
    k = x(floor(n/(τ+1))+1).

For d≥s take A empty and B=G. Otherwise use the construction below. For T≤4n² updates, simultaneously after every edit except on a set of tapes of probability ≤n^(−p),

    distance in A ≤ 3 on every unpaid edge,
    |A| ≤ n + floor(2|G|/s) + nk.

For every tape and edit, Δ⁺(B)≤floor(Dd/s), B changes by at most three directed arcs, and the record charge is ≤654s. In the nontrivial branch Δ⁺(B)≤τ. The size bound counts directed witnesses before deduplication. The initial graph has empty outputs.

* **For D≥s** the original order is preserved for every d. [printed41](AlignScale.lean) proves |A|sd ≤ 5 D n²x. No small-d condition is needed. The fixed promise D is used in place of a time-varying maximum. For s=D>0 this gives the standalone Lemma 3.2 resources.
* **In general**, writing m=|G|, the corrected size is O(n + m/s + n² log n/(1+τ)). For D<s the change is substantive. In the nontrivial branch the formula simplifies to O(n² log n/(τ+1)) since τ+1≤s, |G|≤n² and τ+1≤n. The same construction and inequality work for τ=0. A direction-preserving residual would be an additional condition.
* Even replacing Δ/s by max(1,Δ/s) only in the size formula would fail. For q a large multiple of four put N=q⁷ vertices on each side. Each left vertex independently chooses q distinct uniform right neighbors. For r=2,3 the expected number of 2r-cycles is bounded by N^(2r)[q(q−1)/(N(N−1))]^r ≤ q^(2r). Delete one edge per short cycle in a realization with at most q⁴+q⁶ such cycles. At least one left vertex remains untouched, so orienting left to right gives Δ=q. At n=s=2N and d=n/4 at most nq/4=q⁸/2 edges can be paid. The graph has girth at least eight, forcing every unpaid edge into A even at stretch five. This requires Ω(q⁸) edges. The proposed size-only ceiling fix for 4.1 would give O(n log n)=O(q⁷ log q). This argument is analytic.

## Construction and operational interpretation

[RestoreQuota](RestoreQuota.lean) and [RestoreResidual](RestoreResidual.lean) enforce at least min(τ,degree) paid incidences per vertex. Delete the edited edge from the paid set in either direction, then fill a deficit at each endpoint in sequence with its least unpaid neighbor. Add the edge directed out of that endpoint. Each endpoint can be short by at most one. The total paid degree at a deficient endpoint is below τ, so adding an outgoing edge is safe.

Append or swap-delete packed neighbors at both endpoints. A [window](RestoreWindows.lean) is a block of s consecutive slots together with its successor. The last short block can borrow the preceding full block. Every incidence belongs to at most two windows, and an unpaid incidence belongs to one of size >τ. Use the distinct labels in the first k draws of one uniform x(n+1)-vertex tape with replacement. A hit window contributes a spoke to its least sampled vertex. Packing and payment ignore the tape.

For each arc u→v, register the key (i,v) for each sampled window color i covering that incidence at u. Keep the lexicographically least arc per key. An unpaid u→v has a color i on the hitting event. If r→v is the representative then u,i,r,v is a [three-edge walk](AlignThree.lean). The head can be free. There are at most n|S| keys for palette S. Shared representatives may cross block boundaries. [point3](AlignChance.lean) bounds the per-state exceptional fraction by n(n+1)/2^x, using a union bound over windows with no independence assumption between overlapping windows.

[AlignTable](AlignTable.lean) computes the dirty arcs and patches the table with at most two postings per arc. Untouched keys remain correct. [AlignBill](AlignBill.lean) charges ≤7 packing instructions, ≤14 affected windows, ≤56s old and new incidence visits, ≤112s+1 candidate keys, and both sets of postings. Including 12 fixed batches gives 12+7+14+56s+5(112s+1)≤654s. This is a worst-case bound on each edit. Charge the output union by constant work per changed spoke, bucket minimum or paid record.

Use balanced dictionaries for adjacency, incident unpaid neighbors, packed slots and inverses, memberships, minima, postings and output reference counts. Cache each affected window's old and new lamp once. Obtain unaffected lamps through inverse slots. When several reasons supply an edge, retain it until all reasons disappear. Each batch needs a constant number of O(log n) operations on polynomial-size keys. Sampling and building the palette are one-time work. The proof counts record batches. Running the finite-set reference functions literally may enumerate or sort. The time conversions are analytic and assume the ordinary dynamic-graph dictionary and word model. No worst-case physical entropy or compiled-runtime assertion is made.

## Lemma 3.1 and Appendix A

**Source scope, L325–342 and L953–1047.** Fix the ordered centers. The statement asks to maintain c, In(v,j) and In(i,j) simultaneously with worst-case O(Δ log n) updates. It gives no separate query-time contract. The appendix uses the least neighboring center, with ∞ for a free vertex, and extends both arguments to the free label. The five-spanner recipe subsequently needs selected representatives. This is stronger than membership alone.

**Exact factored representation.** Store c and ordered triples (v,j,u) for every u→v with j=c[u]. Include the free label. Then

    u ∈ In(v,j)       iff (v,j,u) is stored,
    (u,v) ∈ In(i,j)   iff c[v]=i and (v,j,u) is stored.

[AlignPairs](AlignPairs.lean) proves least-center correctness, including the empty case, and exact restoration after an arbitrary arc toggle. Recompute only endpoint labels. Remove the old outgoing records of those endpoints and insert their new ones. Existing incoming arcs at a changed head acquire their correct pair label through the head vector, without individual edits. [lemma31](AlignAppendix.lean) proves all three objects agree with the definitions after every prefix. It also proves that the executable membership test agrees with the pair set for every query. With D bounding outdegree immediately before and after an edit the charge is ≤6+8D. Each of the two endpoint scans has ≤2D arcs and at most one record per arc. Maintain ordered neighboring centers at the endpoints and group triples by their first two fields. This gives analytic O((1+D) log n) update, logarithmic queries for membership and logarithmic access to a first vertex in a specified In(v,j). On a legal simple edit D≥1. Pair enumeration can scan head classes or the stored triples. **There is no fast arbitrary pair-minimum or pair-enumeration guarantee here.**

**Why explicit Appendix A updates fail.** A changed head can have many old incoming arcs. The printed loops only visit outgoing neighbors, and the deletion updates at L1022–1026 and L1041–1045 also reverse the old and new pair labels. [Burst.burst](AlignBurst.lean) proves a family for every m on 2m+2 vertices. Before the edit each of m distinct tails points to its own unique center and to a free hub. Insert an arc from one further center to the hub. The m previously empty nonfree keys (new hub color, tail color) are now nonempty. Maximum outdegree is at most two in both graphs, and none of the m old arcs changed. This is a lower bound on explicitly touching every changed key. It does not rule out alternative implicit indices. The corrected three-spanner uses head-vertex buckets. The corrected five-spanners use bounded-window representatives and their own maintenance proofs. Neither depends on fast access to the printed full pair table.

## Theorem ledger

Let L=log n and J=log log n in asymptotic expressions. Keep p fixed. The source sizes and times are upper bounds. The following results use the exact integer choices in the Lean declarations.

| Claim | Verified construction | Size and worst-case dictionary time |
| --- | --- | --- |
| 4.2 | [direct42](AlignDirect.lean) retains the paid residual. Put D=n, d=floor(√(nx))+1, s=min(n,2d). Size ≤6nd and charge ≤1308d. | O(n^(3/2)√L), O(√n L^(3/2)). The paper allows O(n^(3/2)√L J), O(n^(3/4)L⁴). |
| 4.2, recursive route | [Events.theorem42](EventSpanners.lean) screens propagated changes, processes deletions before insertions, and uses first-fit capacity and an integer schedule. Temporary edits are counted. | O(n^(3/2)√L J), O(n^(3/4)L^(7/2)). |
| 4.4 | [Cycle.grouped44](Banks.lean) uses cross-group witnesses and two rotating banks. | O(n^(4/3)L^(2/3)), O(n^(5/9)L³), within the source allowances of an additional J in size and L in time. |
| 4.5 | [direct45](AlignDirect.lean) retains the paid residual. Put D=n, d=floor(√n)+1, s=min(n,2d). Size ≤4nd+(2dx)² and charge ≤2212d. | O(n^(3/2)+nL²)=O(n^(3/2)), O(√n L). The paper allows O(n^(3/2)√L J), O(√n L⁴). [Cycle.grouped45](Banks.lean) is also preserved. |

The direct algorithms dispense with recursion. The general 4.3 bound alone does not establish 4.4. [Sharp.failure44](SharpClaims.lean) rules out group-local service by the printed partition at its first-level parameters. In the bank algorithm each replica serves queued historical neighborhoods and publishes only a zero-debt view. Substituting the latest neighborhood for a pending scan breaks the simulation. Account for master edits, postings, queue service, selection, constant-time arena reset and root switches. The maintained interface provides current adjacency. It does not enumerate all changed edges upon switching views. The conservative large-n cutoffs of the bank and recursive schedules leave finitely many orders for fixed p, handled analytically by storing the whole graph.

**Horizon, 2.5 and Appendix B.** All streams are oblivious. In each direct proof a single random tape works simultaneously on any fixed set of ≤4n² observation indices, however late. Every tape satisfies the per-edit work bound at every time. The bank result is pointwise at every prescribed time. Increasing p by a constant and taking a union bound handles any fixed polynomial horizon. No single success event on an unbounded run is asserted. For example, for large n the direct single-palette plans leave at least 2(d+1) vertices unsampled. A fixed stream can enumerate every pair of disjoint (d+1)-sets, forming the two cliques then inserting a bridge, then clearing the graph before the next pair. For each tape some tested pair is unsampled. The cliques consume the quota, the bridge is unpaid, and no spoke can cover it. The bad observation depends on the sample.


## Lemma 4.3

**Original, L764–778.** Under the same hypotheses and residual conditions as 4.1, the paper asks for stretch five on unpaid edges and O(Δ n² log² n/(sd²)) edges in A. This fails even with integral residual capacity. Set n=2s and d=s/4, and orient the complete balanced bipartite graph from left to right. The residual can pay for at most 2sd=s²/2 edges. At least s/2 left vertices are incident to unpaid edges, each requiring an edge in A. The old formula gives O(log² n). [Sharp.failure43](SharpClaims.lean) proves this obstruction at arbitrarily large orders.

**Correction.** With the lifetime cap D, parameters, stream, and probability convention of 4.1, [Restore.lemma43](Restore.lean) gives the same residual and three-change guarantees and stretch five, with at most 1106s record batches. Its size on the good event is

    n + floor(2m/s) + k² = O(n + m/s + n² log² n/(1+τ)²).

Take B=G and A empty for d≥s. Otherwise use the same windows. Index representatives by the two window colors, so a covered arc uses a spoke at each end, a representative, and the two corresponding spokes of the representative. The witnesses are shared across groups. [Restore.printed](Restore.lean) recovers the printed order when D≥s and d²≤nx². There is no unconditional claim for that order when D≥s. Nothing here replaces a fractional cap by a ceiling.

In the source partition, even one required witness incident to each left tail per full block costs Ω(n²/s) on a dense balanced biclique if at most half the edges can be paid. Indeed the unpaid edges at the left endpoints number Ω(n²), and each occupied tail-block can contain at most s of them. Its group-local witness at the tail must lie in that block. Distinct tail-blocks use distinct edges. At s=n^(5/9+o(1)) this is n^(13/9−o(1)), already exceeding the 4.4 target. This argument concerns the specified grouping on the biclique. The replacement bank algorithm avoids that restriction.
