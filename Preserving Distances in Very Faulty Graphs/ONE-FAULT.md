## One failed arc can force a superlinear preserver

Mathematical review of the introduction to [arXiv 1703.10293v1](https://arxiv.org/pdf/1703.10293v1). The assertion at L87–88 of the pinned extraction gives a linear worst-case bound for an unweighted single pair in either direction model when f=1. It appears as an uncited bullet. The nearby attribution at L97 concerns subquadratic bounds. Neither the attribution nor the weighted directed result in §4 establishes the asserted linear bound.

**Finding.** The directed linear upper bound is false under Definition 1.1. For every positive integer d, there is a loopless directed unweighted graph on n vertices with d¹⁴+1 ≤ n ≤ 41d²³ and distinct s,t such that every exact one-edge-fault preserver for (s,t) contains at least d²⁴ arcs. Thus the lower bound is at least (n/41)^(24/23) along an unbounded sequence. For any proposed linear constant C and threshold N, take an integer d>41C with d≥N. The resulting graph contradicts the bound. Rounding C upward suffices for real constants.

**Minimal correction.** Retain Θ(n) for undirected unweighted graphs with one fault. The upper bound follows from Theorem 4.1 at unit weights, and the simple chain needs all n−1 edges. Delete the directed linear assertion. If a directed upper bound is desired in this summary, Theorem 2.1 gives O(n^(3/2) log(2n)) for a single source at f=1, hence also for a single pair. Detour.repaired checks this specialization in the same model as the counterexample. This is a sufficient correction, with no claim of tightness. The findings leave the numbered theorems, additive-error questions, and oracle results intact.

### What counts as a fault

Arcs are ordered pairs with unit length. H is chosen once as a spanning subgraph of G. For each F⊆E(G) with at most one member, every directed s-to-t walk of length m in G minus F must have a counterpart of length at most m in H minus F. Subgraph inclusion gives the reverse comparison. Unreachable targets cause no problem. This is exact preservation as in L51–56.

For each possible fault on a base path, a specific k-step grid route will be compulsory. When analyzing one missing grid arc, the only failed arc is on the base path. The grid arc was omitted in H. Even if H contains all other arcs of G, that omission precludes an equally short replacement. All tied walks are covered.

### Construction

Fix positive integers d,r. Write k=r² and M=d⁴k. Every index starts at zero. Make a directed path B₀,…,B_M with s=B₀ and t=B_M. A group is a triple (a,x,y) with d≤a<2d, 0≤x<d and 0≤y<d². Choose any bijection from these groups to integers g in [0,d⁴). A job is a group with a row i and a column j in [0,r). Define

    w = ri+j,    u = gk+w,    U = u+gk.

Two different jobs have different ranks u in [0,M). For each group make r row chains and r column chains, all disjoint. Each chain has time coordinates 0,…,5M with unit arcs from time h to h+1. All groups share one rectangular grid of integer points 0≤X<3kd, 0≤Y<9kd². Include every step (X,Y) → (X+b,Y+b²) for positive integer b whenever both endpoints are in the grid.

For every job add the following four unit arcs.

* From B_u to time 2U on its row chain.
* From time 4M+k−w on that chain to (x,y+a²w).
* From (x+ka,y+a²(w+k)) to time k−w on its column chain.
* From time k+2U on that chain to B_(u+1).

These times are in range because 2U≤4M and k≤M. Every point (x+ha,y+a²(w+h)), 0≤h≤k, lies in the rectangle. Only the four listed types of connector are present. Each chain can be entered and exited at different jobs, and the grid allows switches of group or direction.

### A replacement of known length

Fail B_R → B_(R+1) for a job of rank R. Follow the base path to B_R, take the row connector for that job, traverse the row chain, take its grid entry and then k steps of direction a. Its own grid exit and column chain return to B_(R+1). Continue to t. The length is M+T, where T=4M+2k+3. In particular the input still has a finite replacement. Its k grid arcs are the ones to be forced.

### Why shortcuts cannot work

Consider any excursion from B_u to B_(v+1) with no internal base vertex. Write g_u,g_v for the groups of the two endpoint jobs. The row permits entering the grid at some index w′ of the entry job’s row. The column may be reached from an index w″ of the exit job’s column. Let m be the number of grid steps. Counting the four connectors and the two chain intervals, the excursion’s length minus its signed displacement v+1−u equals

    4M+k+3 + (v−u) + 2k(g_v−g_u) + m + w″−w′.

For v<u the excursion has positive length and nonpositive displacement. For v≥u, the group index never decreases. If it increases, the 2k charge more than offsets w′−w″≤k−1, giving excess strictly above T.

In the same group consider the potential 2aX−Y. Each step b increases it by a²−(b−a)²≤a². Its net increase is a²(k+w′−w″). Hence m+w″≥k+w′. Equality requires every step to have direction a. In this case the horizontal displacement ka forces m=k and therefore w′=w″. The excess is at least T, with equality only for u=v and that straight route.

Any walk from s to t avoiding the failed base arc must go from an index ≤R to an index >R by some excursion. For that crossing, equality forces u=v=R. Its prescribed row and column jointly specify w′=w″=w. Thus it uses every arc of the designated grid route. Other excursions cannot save length, even if they revisit earlier parts of the base path. Lean encodes this argument as a prefix invariant. If the proposed preserver lacks any of the k arcs, the lower bound at B_j is j for j≤R and j+T+1 for j>R. At the destination this contradicts the available length M+T.

### Distinct arcs and vertex count

A designated grid arc reveals a from its horizontal increment. The first coordinate of its tail is x+ha with 0≤x<a, giving x and h by quotient and remainder. The second coordinate y+a²(w+h) similarly reveals y and w+h because 0≤y<a². Thus the arc determines the group, row, column and step. All d⁴k² arcs are distinct.

The vertex count is bounded by M+1 + 2d⁴r(5M+1) + 27k²d³. Set r=d⁵, so k=d¹⁰ and M=d¹⁴. The graph has at most 41d²³ vertices and forces d²⁴ arcs. The finite checks use smaller r values to test the mechanism. The unbounded ratio follows from the proof.

### Proof map and review

All names below are in VeryFaulty.Detour.

* Ranks.lean defines the ordering and proves rank_inj and unique_step.
* Grid.lean proves trace_score and price for arbitrary changes of direction.
* Network.lean defines Arc and proves pay, advance and barrier, including repeated excursions.
* Size.lean bounds the support and verifies all designated points.
* Route.lean proves available, legal and witness after exactly one failed arc.
* Lower.lean defines Preserves and proves force, lower, loopless, family and no_linear.
* Repair.lean derives repaired from Source.theorem21. It allows loops by deleting them from a walk when needed.

Two separate Codex reviews checked the construction and the Lean statement against the pinned v1 claim. The latter review examined the six counterexample modules. The additional upper-bound specialization was checked by Lean. These are computational and mathematical checks, without human peer review. The fixed source digest and reproduction commands are in README.md.

For context, Bodwin, Choudhary, Parter and Shahar, New Fault Tolerant Subset Preservers (ICALP 2020, DOI 10.4230/LIPIcs.ICALP.2020.15), discuss directed unweighted single-pair bounds and a conditional lower bound in §5.3. That framework suggested looking for a single base path that selects terminal pairs. The construction here uses shared chains and an explicit directed grid. No external conjecture or theorem is a premise of no_linear. This review makes no claim about novelty, later versions of the manuscript, or the optimal exponent.
