# Geometry and exact sizes in Appendix B

See [Algebra.md](Algebra.md) for the subsequent field and local incidence proofs, the precise generator comparison, and the earlier local reduction. The [symbolic proof](Return.md) supplies the global family directly.

This addendum distinguishes the v1 result, an exact-size refinement and a range with an elementary rectangle construction. Write N for final order, f for allowed faults and M for the spanner edge count. Throughout the lower-bound discussion k = 7, the edge weights are 1 and the target stretch is 13.

| Input | Lean conclusion |
|---|---|
| 2 ≤ N, f ≤ N and N ≤ f⁴ | `quartic` proves both lower terms on exactly N vertices, with no geometry premise. |
| Unbounded point counts as in the corrected B.2 | `fromB2` supplies the scale input to `joint21` and `prescribed`. The output orders are unbounded. |
| One local generalized-octagon certificate | `rooted_girth`, `order_counts` and `order_data` prove all sizes and the girth bound. A certificate at the selected scale suffices for `atScale`. |
| Certificates at every q = 2 · 4ⁱ for natural i | `exact_order` works at every N ≥ 2²⁹ with 2 ≤ f ≤ N and N ≤ (Cf)¹¹, uniformly for fixed C. No monotonicity of f is needed. |

The last row uses more information about the available scales than v1 B.2 states. It is an additional result of this verification, separate from the attribution to the paper.

[Sharp.lean](PartialEFT/Sharp.lean) now removes the small-order cutoffs and characterizes the exact budget ranges for each claim separately. See [Scope.md](Scope.md).

## Source and orientation

The geometric input, now established in the required form by [family](PartialEFT/OctagonFamily.lean), is the existence, over each field of size q = 2^(2i+1), of a finite generalized octagon of order (q,q²). One may exchange points and lines. In the orientation used by the spanner argument, every point is on q+1 lines and each line contains q²+1 points. A reversal of this convention would reverse the exponents for the two sides.

The v1 citation [25] is R. A. Wilson, [A simple construction of the Ree groups of type ²F₄](https://doi.org/10.1016/j.jalgebra.2009.11.015), Journal of Algebra 323 (2010), 1468–1481. The specific coordinates used for the finite test were taken from the [author’s draft](https://webspace.maths.qmul.ac.uk/r.a.wilson/pubs_files/ReeF4alg.pdf), §§1 and 4. Section 6 treats the point orbit in the opposite orientation. The distance structure is a genuine part of the geometric theorem. See also K. Coolsaet, [Algebraic structure of the perfect Ree–Tits generalized octagons](https://msp.org/iig/2005/1-1/iig-v1-n1-p04-s.pdf), §10, especially Theorems 10.1 and 10.2. The finite orders and the q=2 example are tabulated in [Incidence Geometry](https://math.ucr.edu/home/baez/qg-fall2016/incidence_geometry.pdf#page=194). These are external geometry references, not alternate versions of the spanner paper.

## Local certificate and its consequences

[Rooted.lean](PartialEFT/Rooted.lean) uses a label at each vertex relative to a point root. Points have even levels 0 through 8, lines odd levels 1 through 7, and level zero singles out the root. Every incidence changes the level by one. At positive levels below 8 there is exactly one edge toward the preceding level. At level 8 several descending edges are permitted. These rules hold for ordinary distance in a generalized octagon. Bipartiteness gives parity, diameter gives the cap, and two distinct shortest paths of length at most seven would yield a cycle of at most fourteen edges by following the two paths from a divergence to their next reunion. The [coordinate proof](Filtration.md) constructs such labels from the sparse action and image factorizations. The [return proof](Return.md) now establishes these hypotheses for the explicit matrices.

Lean proves the reverse implication needed for girth directly. Delete one incidence and suppose a bypass of length at most 14 joins its endpoints. Shorten the bypass to a simple path and root at its point endpoint. Its line endpoint has level 1. Any internal peak is below 8 because reaching level 8 and descending to 1 costs at least 15 steps. A peak below 8 would use the same edge twice by uniqueness of the descending edge. The simple bypass must go outwards and have length 1. Edge uniqueness then contradicts deletion. This recovers `Girth16` without assuming any polygon or cycle count.

[Levels.lean](PartialEFT/Levels.lean) counts each frontier by double counting incidences. Once the first layer has q+1 lines, each such line has q² fresh points and each subsequent point below level 8 has q fresh lines. Uniqueness of the parent ensures these children are counted once. Thus the four line layers have sizes (q+1) times 1, q³, q⁶ and q⁹. Global incidence counting then gives the other two sizes. With S = 1+q³+q⁶+q⁹, [Order.lean](PartialEFT/Order.lean) proves

    points = (q²+1)S
    lines = (q+1)S
    incidences = (q²+1)(q+1)S.

For q ≥ 1 these imply `FullData q 8`. The `Geometry` interface asks only for a nonempty regular incidence structure with these local level rules at each field size. It does not assume any total number of vertices or edges, an asymptotic estimate, a polygon exclusion, a girth threshold, or a conclusion about spanners.

## Fault budgets and exact orders

The original `prescribed` theorem uses the weaker unbounded-scale statement. Once a large q has been chosen, set z = ⌊q/C⌋ and n = points + z · lines. The eventual lower bound on F implies F(n) ≥ z. Take the first a for which F(n(a+1)) < z(a+1)². The cap F(N) ≤ N ensures termination. Minimality yields za² ≤ F(na) and monotonicity gives F(na) ≤ F(n(a+1)) < z(a+1)² ≤ 4za². This uses the final vertex count na. It makes no assumption about F at small N beyond monotonicity. An arbitrary oscillating F need not allow this particular inference.

For the actual geometric family, [Padding.lean](PartialEFT/Padding.lean) chooses the largest q = 2 · 4ⁱ such that q ≤ f and 16²q²¹f ≤ N². The scale 2 fits under N ≥ 2²⁹, 2 ≤ f ≤ N. Set a = ⌊√(f/q)⌋. The constructed size M₀ lies between q¹¹a and 16q¹¹a ≤ N. The next scale 4q fails. Either f < 4q, giving N ≤ (4C)¹¹q¹¹ by growth, or N² < 16²(4q)²¹f ≤ (2²⁶q¹¹a)². Thus N ≤ K M₀ for K = (4C)¹¹+2²⁶.

[ExactOrder.lean](PartialEFT/ExactOrder.lean) adds N−M₀ isolated vertices. Lean proves that every distance between old vertices is unchanged under every deletion and that a candidate spanner restricts to one on the old graph. Applying the previous same-order selection theorem yields one N-vertex graph in which every allowed spanner is the whole graph and

    f³N⁸ ≤ 4³(16K)⁸ M⁷,     fN ≤ 6M.

The constants are deliberately loose. For fixed C this gives both terms uniformly. In the range N ≤ f⁴ one already has f³N⁸ ≤ (fN)⁷. The standalone `quartic` proof uses only the complete bipartite graph of side sizes min(f,⌊N/2⌋) and its complement in N. Deleting all other edges at a suitable endpoint forces each edge. The matrix construction also covers the difficult range f⁴ < N within the exact-size hypotheses above.

## Direct finite construction and limits

* [binary_octagon.py](verification/binary_octagon.py) implements four explicit linear maps on 26-bit vectors over the binary field. Starting at the span of two basis vectors, it closes the orbit of the three nonzero vectors of the plane. No precomputed incidences or assumed group order generate the graph. It swaps the sides and checks all vertex degrees, all 4,680 breadth-first searches, diameter 8, and the unique-parent rule. Its [edge table](verification/octagon2.edges) uses zero-based point and line labels. The SHA-256 of its 8,775 rows is 275549d269bd952e8cf18282cc9a202b8265f0d149f00be47b4cb9282b27a59c.
* [check_octagon.py](verification/check_octagon.py) reads that table independently. After removing each incidence, the radius-seven balls at its endpoints are disjoint and there is an edge between their seventh layers. Hence the shortest bypass is exactly 15 in each case. This verifies the finite graph directly even without identifying its automorphism group.
* [field_panels.py](verification/field_panels.py) also tests the extension field of eight elements using X³+X+1. It transports the two standard neighborhoods by generator words using projective coordinates. The q=2 test reaches depth seven from both types of root. At q=8, depth three has 33,280 or 4,608 vertices depending on the root. This checks only the generated neighborhoods. No full q=8 graph or girth certificate is claimed.
* [exact_sizes.py](verification/exact_sizes.py) independently checks the copy and padding arithmetic by binary search over exponents. It includes both ways the next scale can fail, the equality thresholds, and the overlap with the quartic argument.

The finite computations are external tests, without a kernel link from the generator code to `Geometry`. The uniform Lean proof uses a separate symbolic construction from the matrices to the full incidence orbits. Reusing a binary example by disjoint union leaves the degree fixed. Taking a componentwise product instead immediately produces a 4-cycle. For example two product points (x,y) and (x,z) with y and z on a line m can share the two product lines (a,m) and (b,m) for distinct lines a and b through x. This also rules out that direct amplification as a substitute. No matching proof of the full family was found in the pinned Lean dependencies. The local proof now supplies this family.
