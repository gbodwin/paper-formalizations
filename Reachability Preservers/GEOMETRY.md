# Geometric audit of Lemmas 4 and 5

[Exact v3 text](https://arxiv.org/pdf/1710.11250v3)

Both geometric conclusions hold under the stated vector hypotheses. The proofs use the paper's torus, two-stage partition, extended paths and parameter range. Two intermediate estimates need attention. We give a tighter coordinate argument for unrolling and replace distance to the finite segment by signed projection. The earlier [lower-bound constructions](LOWER-BOUNDS.md) remain in force independently.

## Inputs and source correspondence

Lines 1153–1198 on pp. 17–18 and Definition 4 at 1220–1227 define the construction. Fix positive integers ℓ and r with 3ℓr < h ≤ w. Let C be a finite set of integer pairs. In [Torus.lean](verification/Torus.lean), Data requires every c = (a,b) to have a > 0, a ≤ 2b, b ≤ 2a and a²+b² ≤ r². The weak boundary inequalities admit the closed cone. For every distinct c,d in C we require c·d < c·c. This is the strict projection condition at lines 1177–1186. The existence and size of a vector family in cited Theorem 14 are separate from these implications.

A label (v,c) has canonical start v modulo (h,w), and its position at layer i is v+ic modulo (h,w). paths_card counts hw|C| labels. Similar requires the same direction and a displacement B with c·B = 0, 16‖B‖² ≤ w², carrying the first start to the second modulo (h,w). The graph uses a finite edge set on a type with additional isolated labels. Its grid and source nodes have distinct tags. The labels that occur in edges are the ones selected by the construction.

## Lemma 4, lines 1276–1321

For c = (a,b) take B = (−b,a). Start a run at each label using the indices 0 ≤ i < w/(8r). There are m = floor((w−1)/(8r))+1 indices. block_card proves injectivity using the width increment a > 0, since (m−1)a < w. This count is valid for nonprimitive directions. The proof does not use the incidental estimate about the fraction of all similar paths contained in one run.

maximal extends any disjoint seed family to a maximum-cardinality disjoint family containing that seed. In particular every unselected run intersects one of the selected runs. extend keeps all labels already in the selected runs in place. For each uncovered label it chooses a selected run intersecting that label's run. A total owner function on labels represents the partition. Every center owns itself, so all pieces are nonempty.

If the two runs intersect at v+iB = u+jB modulo (h,w), the assigned label at v is displaced from center u by (j−i)B. The signed offset is between −(m−1) and m−1. This also covers initial members. Two labels with the same owner therefore differ by a multiple of B of length at most 2(m−1)r < w/4. This treats previously attached paths as well as original ones in the second stage. Since the selected runs are disjoint, their number times m is at most |Π|. lemma_four proves

    w |S| ≤ 8r |Π|,

together with similarity of every pair assigned to the same source.

## Lemma 5, lines 1322–1447

**Unrolling.** The radius estimate dist(v,u) < 3w/4 at lines 1362–1379 alone would allow a width difference greater than w. The later comparison 2ℓr/√5 < h/(2√5) requires 4ℓr < h, whereas the stated hypothesis is only 3ℓr < h. The checked example has 60 < 61 but 80 ≥ 61.

In [Unroll.lean](verification/Unroll.lean), put D = ℓr. Each displacement of at most ℓ steps belongs to the box [0,D]², including zero. This box also contains the cone displacements of Euclidean length at most D. Two points on the segment have width difference at most w/2. Thus translated points differ in width by at most w/2 + D < w. If congruent, their widths coincide. The starting widths then differ by at most D. Orthogonality and b ≤ 2a bound the starting height difference by 2D. The final height difference is at most 3D < h, so congruent heights coincide too.

segment and separation prove the coordinate inequalities in an arbitrary linearly ordered commutative ring, using that congruent coordinates less than one period apart agree. nowrap supplies that fact for integer residues. unroll applies it to the actual modular lifts. Lifts for a competing path start with the similarity displacement and then add the successive critical vectors.

**Signed projection.** For a path designated by (v,c), use the linear functional c·(u−v) on lifted coordinates. It vanishes at every allowed start. Each step d gains at most ‖c‖², with equality only for d = c. The designated endpoint requires ℓ‖c‖². By progress and rigidity every step is c, and the lifted start must be v.

**Full graph.** all_grid_edges proves that the grid part of edges is exactly the union of all critical arcs. The reverse inclusion uses translation by −ic to find a start. A Walk is a list of all vertices visited after the starting node, in order. walk_iff equates existence of such a list to graph reachability. source_next and grid_next decode real edges, and decode extracts the whole direction sequence from any grid walk. realize builds the designated walk. lemma_five characterizes every source-to-target list by equality with the designated extended list, in both directions. critical gives the corresponding ordinary grid path statement. combined proves existence of a partition with the source bound and uniqueness for every extended label.

## A concrete failure of the finite-segment estimate

Lines 1427–1441 introduce a supporting line and then use distance to the nearest point on the finite segment L. [Segment.lean](verification/Segment.lean) checks the following example for a general reachable step.

Take r = 10, ℓ = 2, h = 61, w = 81, c = (8,5), d = (6,8), v = (20,20), B = (−5,8). Both directions lie strictly inside the cone. Their squared lengths are 89 and 100, and their dot product is 88. Each run has two labels. Seed the packing at v−2B and v+B with direction c. They are disjoint. In every extension respecting the partition rules the label at v must attach to the run at v+B. Thus v and u₀ = v+2B = (10,36) have the same source. The latter has a legal d step to u₁ = (16,44). reachable_step checks this walk and uniqueness at the original designated target in the same graph.

The segment is v+tB with 16 · 89 t² ≤ 81². It contains u₀ at t = 2. Every permitted t satisfies t ≤ 43/20, so

    ‖u₁−v−tB‖² = 100 + 68(2−t) + 89(2−t)² ≥ 449/5 > 89.

clipped proves the squared inequality for every such parameter over an ordered ring. Distance to the finite segment therefore increases by more than ‖c‖ on a reachable step. The example refutes a generic step estimate. It cannot be extended to the designated endpoint. It neither disproves Lemma 5 nor supplies a counterexample along a complete competing walk to that endpoint. The corrected linear functional avoids the finite-segment issue.

See the [integer parameter proof](NUMERICAL.md) for distinct requests, mandatory edges, padding and the remaining vector input.
