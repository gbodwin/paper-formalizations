# Six unnumbered claims in arXiv 2103.09731v2

This earlier review describes its own checkpoint. See [the current constructions and operation model](runtime.md) for later changes.

This private supplement adds five modules and six independently stated contracts to the [reviewed comparison](fidelity-review.md). The baseline is the 126-module archive with SHA-256 `98deca00b5b19c3aae0ee0c7fe9fec2dfc000be8bbf0410909eabc4fc80331a0`. All 126 proof sources and compiled-object digests match the previous manifest. The source record identifies the pinned extraction and its 19 section digests. No PDF byte hash is claimed.

## The initialization example needs two qualifications

Lines 900–908 give the most consequential omission from the previous crosswalk. The printed example joins two sides of a complete bipartite graph by zero-cost paths inside the sides. Those costs lie outside the strict positivity convention used throughout this development. Also, the conclusion about the seed cannot hold uniformly down to d = 1 or d = 2, even in the printed graph. At d = 1 a vertex can always take a path edge. At d = 2, with at least three vertices on each side, only the four endpoints need a crossing edge. If d is larger than the maximum degree, the seed saturates. Thus d cannot be an arbitrary independent integer in this example.

In BadLight.net put b = m+1 vertices on each side and n = 2b. All edges between sides have weight n. Each side is a simple path with unit edges. The following facts hold in Lean.

* BadLight.span_ok and span_min give a connected spanning set of exact minimum weight 2n−2. The two internal paths and one crossing achieve it. Every connected set has at least n−1 edges by Connected.card_lower, and Connected.cross forces at least one of them to weigh n.
* BadLight.row_count counts neighbors retained at each vertex on the first side. If a crossing edge is absent, the d-light property supplies d neighbors. At most two are on the same side. If no crossing edge is absent, all b are retained. The assumption d ≤ b suffices.
* Crossing rows on the first side are disjoint as sets of undirected edges. BadLight.many_heavy gives weight at least b(d−2)n. BadLight.poor proves the explicit bound 8 w(K) ≥ n d w(MST) for 4 ≤ d ≤ b and every K containing any d-light seed. The theorem also supplies a valid seed. Since d−2 ≥ d/3 when d ≥ 3, the row bound alone gives the slightly weaker constant 1/12 even at d = 3.

This establishes the intended asymptotic obstruction on strictly positive graphs. It does not assert that the printed W is the minimum weight in the repaired graph. It concerns algorithms that retain the seed. It does not preclude other sparse, light constructions.

## Five comparisons

| v2 lines | Lean result | Exact meaning |
|---|---|---|
| 119–120 | Examples.globalGap | For any K ≥ 0 use a triangle with two unit spokes and chord 1/(K+1). Dropping the chord gives global +2W with W = 1, yet the spoke route costs 2, greater than K/(K+1). The previous Spans.stretch proves the local implication. |
| 216–219 | Network.exactPreserver | Retain every edge at most as heavy as a minimum connected spanning set. Every shortest walk remains. The weight is bounded by choose(n,2) times every connected spanning competitor. Connectedness is needed to speak of an MST. The weight inequality also applies when the minimum is zero. |
| 223–225 | Examples.strictStretch | A fixed four-vertex subgraph has stretch at most 3/2 but fails local +W/2. This separates the properties of an individual subgraph. The cited theorem, historical priority and relative algorithmic complexity are outside this claim. |
| 225–226 | Clique.boundary | For unit Kₙ, n ≥ 3, twice the host weight equals n times the positive minimum spanning weight. For every real ε a proper all-pairs local +εW spanner exists exactly when ε ≥ 1. Thus the tightness illustration for positive ε needs ε < 1. The upper theorem remains valid for every positive ε. |
| 253–254 | Examples.tiny | For each 0 < δ < 2, restoring the triangle chord of weight 2−δ improves the distance exactly by δ. The earlier unit_cost theorem identifies all unweighted walk costs with natural lengths, so any strict finite decrease there is at least one. |

For the strictness witness the spokes from 0 to 1, 2, 3 weigh 11, 1, 11. The three remaining edges 12, 23, 13 weigh 8, 8, 22. Every host edge can be simulated by the star within factor 3/2, so this works for every walk. The potentials (8,0,8,16) on the host and (11,0,11,22) on the star certify the respective lower bounds between 1 and 3. The host walk through 2 costs 16 with peak 8. The allowance is 20, while the star costs 22.

## Scope and verification

The seven quantitative results, twelve supporting lemma scopes, exact coefficients and earlier repairs are unchanged. No extra hypothesis was added to their types. The contextual restrictions above apply only to the comparisons. Throughout, real-weight statements are mathematical guarantees. The executable interfaces use finite positive rational tables. The polynomial-time assertion at L50–51 still exceeds the checked component charges. There is no certification of end-to-end machine time, a source of random bits, the literal post-rejection calculation, every implementation detail of the printed algorithms, or contextual claims of priority. The paper's citations and open questions do not become proof premises.

The source map has 53 rows with 198 references resolving to 196 distinct declarations and one additional file reference. A separate AI reviewer read the five new Lean files and independently checked the examples. Human author review remains pending. The standalone Python checker enumerates all connected four-vertex graphs with possible edge weights 1, 2, 10 or absent, complete graphs on three through six vertices, 198 triangles and the four-vertex strictness witness. On eight vertices it checks every combination of legal ties for d from 1 to 4 and minimizes spanning weight by tree enumeration. For d = 4, 331,776 choices give between 10 and 16 crossing edges and a minimum seed weight of 86. These are independent tests, separate from the general Lean proofs. See [verification](verification.md).
