# Paper correspondence and qualifications

These retained scope notes describe the Lean115 proofs. See the [124R crosswalk](../CROSSWALK.md) and [review](../REVIEW.md) for the nine reconstructed modules and additional corrections.

The [numbered index](index.md) links to the individual declarations. All citations below refer to [arXiv 2207.11832v2](https://arxiv.org/pdf/2207.11832v2). The revision dated October 5, 2022 specifically updates Definition 3. The text of the versioned 43-page PDF was read through the authorized web reader. The paper itself is not bundled. Source hashes in this project cover the Lean files and verification and build materials only.

| Paper | File or declaration | Qualification |
|---|---|---|
| Definitions 1–3 | Spanners | Natural and real stretch and error. Extended distances distinguish disconnection from distance zero. |
| Theorems 1 and 3 | Background results | Theorem 3 is proved in Preservers. The explicit edge bound is n + (pair count)². Theorem 1 is proved in Multiplicative, with explicit upper bound 2n edges and stretch twice one plus the floor of log₂ n. |
| Theorems 2 and 4 | Spanners, AllPairs, Pairwise | Theorems 2 and 4 proved via Theorems 5 and 6. Quantifiers provide arbitrarily large n for every integer linear budget and permit exact padding up to n² ordered pairs. |
| Lemma 1 | Technical overview | Main.lemma1 gives an existence formulation for the informal technical lemma. |
| Definition 4 | Base.Strong | Ignores zero coefficients. The literal text without this convention would reject a convex combination with an unused second vector. |
| Lemmas 2–3 | Base, Rigidity, Grid, Demands, GridEdges, WalkEdges | AngleGrid transfers the condition in radians into the slope bound. Signed and StrongUnique use signed convexity directly. BaseCounts uses floor counts with height and radius at least two. |
| Lemma 4 | GeneralGrid, Arbitrary, Original | Before pruning, for every plugging bijection with radii and heights at least two and positive connector length z satisfying z times the outer direction count at most the inner area. Includes odd dimensions and z = 1. The canonical paths are simple. Shortest paths are proved after pruning for the chosen family. |
| Definition 5 and Proposition 1 | Moves | Disjoint cuts of simple graph walks at marked vertices. Bridge, Segments, MoveTypes and Decomposition give full connector traversal and all four alternatives for simple product paths. InCopyWalk identifies the exact inner edge list. Exclusive proves exclusivity for positive subdivision counts and equivalence with endpoint stationarity. OwnMoves verifies the canonical sequence of forward moves. |
| Definitions 6–10, Propositions 2–3 | Accounting, Functional | Scalar projection and potential telescoping. Displacement and Totals connect the normalized projection and unit length to the two telescoping sums for actual path cuts. |
| Lemmas 5–6, Proposition 4 | Base, Inner, InnerGrid, Widths | InnerCounts supplies the explicit cone and counts. Widths supplies exact dimensions at every sufficiently large height scale for even c. The overshoot needed in Proposition 4 is past the width, not necessarily past the width plus the starting coordinate. |
| Lemmas 7–9 and 20 | Sectors, Stripes | Two explicit obstructions and sufficient separation inequalities. Shell, Angles and Circular prove a dense near-circle set and the corrected sector estimate, including wrapped sectors. Arc and Ribbons give equal stripes with the stated angular separation. RoundCounts bounds the outer edge and pair counts. Lemma 20 cites Balog and Bárány. No such theorem was assumed as an axiom. |
| Proposition 5 and Lemma 10 | Product, Stripes, Mass, PairwiseGap | The plug is the inverse of the outer enumeration. Unpruned restores all inner edges. PrunedRoutes proves the exact partition on the active vertices, keeping all inner vertices. Original.active_density gives both bounds. RoundGrid proves the two-way stripe rule. RoundScale and RoundCounts prove the floored subdivision length and the original powers in the counts. |
| Proposition 6 | Ports | Cleared-denominator crossing and canonical-length inequalities. |
| Propositions 7–9 and Lemmas 11–13 | Accounting | UnitLength proves the specific upper bound. RadiusProjection proves the exact coefficient 1/(4c²⁰) relative to the radius. Potential and LocalMoves prove the comparison and move estimates. |
| Lemma 14, Definition 11, Proposition 10 | Ports, InnerGrid, Stripes | Stationary bound, displacement, componentwise update, equal translations and a plug preserving inner directions within each stripe. |
| Lemma 15, Proposition 11, Propositions 13–15 | Inner | Direct supporting lines for both signs of d. Incident specializes to arbitrary reachable output ports, including other stripes, in any subgraph of the inner copy. |
| Propositions 12 and 16–18 | Relaxation, Neighbors | A stronger one-variable optimum under feasibility. Translated and Reassign give the full weight function, preserving Q₂ and respecting endpoint indices. Optimal gives both support statements and the two-term identity. WalkProgram supplies feasible counts and the relaxation bound. |
| Lemmas 16–19 | Accounting, Contraction, Alignment, Tolls, ProductGap | LocalMoves proves the same-stripe inequality. Pieces and Detours give the two cases and RoundDetours instantiates the detour bounds without external move premises. The main theorem proofs use a separate invariant. |
| Theorems 5–6 | PrunedResults, RealBounds | PrunedResults proves both results from the thin-annulus family after removal of unused slots. AllPairs and Pairwise give alternatives. None assumes Products. |

## Reading the corrections

* **Signed convexity.** For distinct vectors v and w, the expression v = 1·v + 0·w satisfies the printed coefficient condition. Requiring every listed vector to equal v would forbid any set with two distinct points. Definition 4 is read on the nonzero support. Even with that repair, v = (−1)·(−v) excludes distinct antipodes. The explicit pair (1,0), (−1,0) is checked in [Sectors](../Unlayered/Sectors.lean).
* **Uniform angular counts.** Fix a point and a positive constant A absorbing the radius. A sector beginning at that point with width 1/(2A) contains at least one point while A times its width equals only 1/2. The corrected bound is 1 + ψt²/6. For ψ ≥ 1/t² the singleton term is absorbed into the multiplicative bound.
* **Joint choice in Lemma 8.** The number β in each stripe is a positive integer. If c grows arbitrarily fast compared with t, the claimed order t²/c⁶ can tend to zero, so independent thresholds cannot suffice. The formal [Scale](../Unlayered/Arc.lean) assumes c ≥ 10000, t ≥ 1000 and 10¹⁵ c⁶β ≤ t² ≤ 2·10¹⁵ c⁶β. RoundScale proves compatibility in the final construction. This is a restriction on the parameter family.
* **Subdivision.** A path length is integral, whereas the ratio of inner area to demands is generally fractional. The actual construction uses its positive floor, as quantified below. In the general structural lemma any positive length fitting the same subdivision budget suffices.
* **Endpoint indices.** At the first or last inner direction, a neighbor outside the index set has zero reassigned mass. Proposition 16 records unchanged weights in the other family, and Proposition 12 allows an unused family to select a valid index of weight zero. The stronger optimum with at most one nonzero weight is proved for feasible programs. WalkProgram supplies feasibility for the programs used in the graph argument.
* **Asymptotic witnesses.** Arbitrarily large sizes suffice for the lower bounds. The statements do not require a witness for every sufficiently large size. Theorem 4 restricts the size of a demand set to the number of possible ordered pairs. Theorem 6 gives an increase of at least the real budget parameter. A strictly larger parameter is used to rule out a fixed error allowance.

## Why the distance argument works

Write X and Y for the coordinates of the canonical direction with index i. For a signed step (x,y), the two supporting lines bound y−Y by −i(x−X) and by −(i−1)(x−X). The proof is the integer inequality j(j−1) ≥ 0 applied to index differences. For a walk of length k+d, the first line gives the desired displacement bound if d ≤ 0. If d ≥ 1, use the second line and the fact that X−Y ≥ r/2 ≥ δx. This argument never needs a left neighbor at i=1.

## Alternative proof for arbitrary fixed error

Fix a positive integer edge budget b. Put c = 256(b + 1), r = c¹⁰², t = r! (b + 1), m = 2³⁰ c² t and L = cm. The inner grid has width Lr + r/2 and height 4c²L + 2c². Every inner horizontal displacement is Lr. Its canonical length lies between L and L + t. A normalized supporting functional of one inner direction charges any inner traversal between L − t and L + t.

With β inner sources, assign index j = 2βi + q to source rank q and direction rank i. Write J = 2cβ and A = 16cJ². The outer vector (A − j², j) is exposed by x + 2jy. The difference on another vector is the square of the index difference. Relative loss is at most 1/(16c) everywhere and at least 1/(68c³) across distinct stripes. These inequalities imply the forward and backward comparisons in OuterEstimates.

Contraction permits any whole extension at its full cost while retaining only those inner edges present in H. This relaxation covers every actual walk, including partial traversals and reversals. The invariant in Tolls proves that a short walk must contain affordable traversals through every canonical copy. Any backward move or change of stripe pays the gap. Within a stripe, even a small strict projection loss forces at least one extra whole step on reaching the target. Equality keeps the walk aligned with the canonical copies. If H has at most b times the vertex count in edges, disjointness and the mass bound force a demand with too many damaged copies. Its distance increases by at least t.

An arbitrarily large even outer side n gives at least 2t copies per demand and a number of demands proportional to n. Total vertices lie between n² and 2n² times the inner area. Relabel transports the whole assertion to Fin. The constant in the square-root demand estimate may depend on b. Exact padding gives Theorem 4.

## Alternative proof for the seventh-power bound

The pairwise parabola has radius quadratic in J. We obtain a smaller radius by constructing a lattice chain from scratch. No near-circle theorem enters this proof.

* Primitive. At least N²/8 pairs (u,v) in [1,N]² are relatively prime with v ≥ N/8. For common divisors d ≥ 2 the union bound costs at most 3N²/4, using 1/4 for d = 2 and a telescoping upper bound for the rest. Small denominators cost at most N²/8.
* Fractions. Sort the steps by integer code ⌊4N²u/v⌋. Distinct reduced fractions have different codes separated by at least four. The proof uses divisibility and the positive integer cross-product difference.
* Polygon. From (A,0), take steps (−u,v) in sorted order. At index i use functional 4N²x + (codeᵢ − 2)y. Summing the rounded slope inequalities gives a loss of at least N(i−j)²/8 at index j.
* Mesh and MeshEstimates. Choose 8J ≤ N² ≤ 32J and A = 512cJN. Relative loss is at most 1/(16c) on every direction and at least 1/(4194304 c³) across stripes. These estimates and the inner estimates provide the short-walk argument. The subdivision factor was increased to 2³⁰ for both proofs.
* Size and AllPairs. For budget b ≥ 1 put c = 512b, t = s² with s an arbitrarily large positive multiple of r!, and N = 2¹⁸ c⁵⁴ s. Then J = c¹⁰⁵(2L + 1), A ≤ 2⁶⁰ c¹⁶³ s³. Use square outer side 4tA and inner area at most 12c¹⁰⁴L². The total vertex count k satisfies t ≤ k ≤ (2²⁸ c⁸⁰ t)⁷. Every subgraph with at most bk edges has additive gap at least t. This gives a universal constant for the bound in Theorem 5 and rules out every sub-seventh error at a fixed linear budget.

The proofs address the final exponents. The original move estimates are proved separately for the annulus family. Conditional results in Parameters and Forcing describe those routes only.

## Cited background theorems

The upper half of Theorem 1 follows by expanding balls inside the remaining vertices until growth is at most a factor of two. Keep a breadth-first tree on the expanded ball and remove its inner ball. Every edge touching a removed vertex has an inexpensive route, and each removed vertex pays for at most two retained edges on average. Conversely, maximize the number of edges under a degree cap and a prohibition on short closed trails. Any two vertices below the cap lie in the same small ball, so many vertices must meet the cap. Omitting an edge would create a forbidden short closed trail if the stretch bound were met.

For Theorem 3, process the pairs in any order. Choose a shortest walk minimizing the number of edges outside the current selection. A new edge can be charged to a fresh tail vertex, or to one previously stored geodesic through the tail. A second visit to that geodesic would allow the intervening segment to be replaced without increasing length and with fewer new edges. The resulting preserver uses at most n + (pair count)² edges, including disconnected input graphs.

## Direct annulus proof

Write the real radius as r = t³ with t ≥ 1000. Select primitive normals (a,b) with 1.50t ≤ a ≤ 1.51t and t/1600 ≤ b ≤ t/100. Starting with the previously counted reduced fractions, translate the first coordinate by a multiple of the second. Keep a common translation coefficient and one residue class of ranks modulo 65536. The result has at least t²/(63 × 10¹²) normals and pairwise absolute determinants at least 128.

Let ℓ be the normal length and h the floor of t³ℓ − 1/2. Bézout gives an integer point on ax + by = h. Translating along (b,−a) centers the determinant ay − bx within ℓ²/2 of zero. Since 1.5t ≤ ℓ ≤ 1.55t, the identity ℓ²(x²+y²) = h² + (ay−bx)² puts the point in the required annulus. Its slope differs from b/a by at most 4/t². Distinct retained slopes differ by at least 24/t². The squared chord then exceeds the squared-radius spread, giving strict exposure, and the angles differ by at least 6/t².

Circular.lemma20_all proves Lemma 20 for all nonnegative real radii, with the size lower bound applying at r ≥ 10⁹ as befits an asymptotic claim. Below that threshold it chooses the empty set. There is no geometric reliance on an inverse cube root at zero. Lemma 7 requires a correction when quantified over all angular widths. The count in an interval of width ψ is at most 1 + ψt²/6. Circular.lemma7_circular allows the angular interval to cross zero by lifting angles by integer multiples of 2π. The chosen vectors are in the first octant by Shell.fits and Suitable.angle_range. The sector theorem uses this fact internally. The proof avoids the antipodal-symmetry inference in Appendix A, which fails for signed coefficients. No external lattice theorem is used.


## The thin-annulus family

For budget b ≥ 1 set c = 16384b, r = c¹⁰². Choose a positive multiple s of r! and let d = s², L = 2³⁰ c²⁰ d, m = L/c. The inner grid has width Lr + r/2 and height 4c²L + 2c². This gives the aspect ratio in Section 5.1. The common horizontal displacement Lr ensures equal lengths for equal inner directions. The number β of inner sources satisfies c¹⁰⁴L ≤ β ≤ 3c¹⁰⁴L/2. Put T = 1400000000000 c⁶⁵ s and use outer radius T³. The two-sided relation between T² and c⁶β ensures c stripes of β vectors each. Their common arc has width at most c⁻⁵, and vectors in distinct stripes differ in angle by at least c⁻¹⁰.

The exact ratio of inner area to inner demands is 4m + 2/c. Use its floor 4m as the edge count of a connector. The intermediate representation reserves slots for all possible connectors. Unpruned.active keeps every vertex in every inner copy and only subdivision vertices that are incident to edges. LiveRoutes transports the canonical paths, with equal lengths. PrunedGap extends a sparse subgraph on the active vertices by isolated vertices to apply the earlier gap theorem. This preserves the edge count, and all walks in the smaller subgraph lift to the extension. Thus the same gap holds for the smaller graph. With outer dimensions n by 2n and n ≥ 4T³, the product has order T⁴ n² / c¹¹⁶ vertices, T⁵ n / c⁵ pairs and c edges per vertex up to constants. See RoundCounts for the finite inequalities, Unpruned.live_bounds for the active size and PrunedRoutes for the partition. The active graph has at least half of the vertices in the reserved representation and the same edge count.

For n ≥ 4dT³, every subgraph within budget incurs gap d. The main proof uses strict normalized projection, plus an inner linear charge, on an arbitrary walk. It does not assume the full sequence of paper move estimates. Taking equality for n gives the quantitative bound with universal coefficient 10¹⁴ × 16384⁸⁰. Fixing s large enough for d ≥ b and increasing n gives the fixed-error result. These choices use a subsequence of sizes, with no claim about efficient construction or small thresholds.


## The Section 6 detour argument

For the annulus family the target scale is d = s² = T² / (1400000000000² c¹³⁰). The paper’s input potential lies in [0,d/2]. A backward move loses at least L, a zigzag loses at least 4m, and a different-stripe forward move loses at least d before the potential adjustment. Each therefore contributes at least d/2 after adjustment. Stationary moves and same-stripe moves have nonnegative amortized differences by the signed inner walk bound.

A simple competing path containing an expensive move costs at least d/2 more than the reference. Otherwise, count forward moves. Each makes at most one reference step of projected progress and equality requires the canonical direction. Equal progress throughout forces all connector edges onto the canonical route by uniqueness of the outer ray. One foreign connector edge therefore forces an extra forward move and an excess of at least 4m. These statements are in RoundDetours. The graph lower bounds use the stronger direct result from RoundGap separately.


## Real parameters and quantifiers

RealBounds and RealErrors use the Round.Pruned witnesses throughout. RealBounds proves Theorems 5 and 6 for sufficiently large real budgets b, by using the ceiling of b and bounding it by 2b. A missing connection is allowed as a witness of failure. An originally reachable pair still connected in H has distance increase at least the claimed amount. Theorem 6 gives at least b. Excluding an allowance k uses a strictly larger budget parameter. RealErrors proves Theorems 2 and 4 for real allowances, rounding down the error because finite distances are integers. RealStretch handles real stretch and edge budgets. Its lower bound imposes the sublog condition after rounding stretch up.

Growth comparisons use inequalities with integer powers, which avoid root conventions at zero. For nonnegative real k, the sub-seventh condition means that for every B > 0, eventually (Bk(n))⁷ < n. The faster-than-square-root condition means that for every natural B, eventually p(n)² > Bn. The domain of graphs is finite simple unweighted undirected graphs on Fin n. Arbitrary finite vertex sets can be relabeled. Ordered demand pairs permit at most n² distinct requests.


## Proof boundaries

The six headline statements use no unproved mathematical premise beyond the standard Lean axiom set listed in the README. Their exact hypotheses are visible in the linked sources. The proof of the two quantitative lower bounds uses a direct invariant for arbitrary walks. The separately formalized section 6 detour argument works on the product representation with isolated slots. Its paths start at active vertices, and LiveRoutes.supported ensures that none can visit a reserved isolated slot.

Parameters.main_of_products and Forcing.forcing give conditional reductions from alternative hypotheses. No existence proof of the abstract Products package is claimed here. The [compiled dependency report](dependencies.md) checks that neither module is required by the six main results. The index groups several statements under common stronger lemmas. The numbered correspondence does not certify each line of the printed proofs or claims in the related-work discussion.
