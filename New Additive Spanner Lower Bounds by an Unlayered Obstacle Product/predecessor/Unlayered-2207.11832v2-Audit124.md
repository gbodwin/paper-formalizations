# Historical mathematical audit

This excerpt records the targets for 124R. All file references and review status in the excerpt refer to the earlier checkpoint. For the reconstructed proofs see the [current correspondence](../CROSSWALK.md) and [independent signoff](../independent-reader/SIGNOFF.md).

**Review status**. This is the proof author's analysis of the new material and a separate check of the recovered predecessor. Only the predecessor has a second-reader report (`predecessor/review-115.md`). Independent review of the new work remains pending. See the statement crosswalk (`CROSSWALK.md`) for the exact formal boundaries and new declarations (`notes/additions.md`) for the certificates. References use the printed pagination of [arXiv 2207.11832v2](https://arxiv.org/pdf/2207.11832v2).

## A concrete gap in the proof of Proposition 14

The step on p. 31 claiming a nonnegative LP optimum for negative horizontal residual fails at the **first direction**. Here is a witness in the actual inner grid. Write

- Xᵢ = r − c + i and Yᵢ = (c(c+1) − i(i−1))/2, with r = c¹⁰².
- eᵢ = (Xᵢ,Yᵢ). For a reference ray of length k and direction i, use an alternative path of length k+d. Let dx,dy denote its displacement minus the reference displacement. The horizontal LP right side is b = dx − dXᵢ.

Take the reference from B = (1,2) along e₁ to its critical target, and start instead at S = (2,1). Both sources are legal when c ≥ 2 and the grid height is at least four under the usual grid conditions. Since S + e₁ = B + e₂, going from S to this common neighbor and reversing the second edge reaches B. The target is reachable.

The displacement from S differs by (−1,1). To exclude a shorter walk, use the supporting line y−Y₁ ≤ −(x−X₁) for each signed step. Adding gives (k+d)(X₁+Y₁) ≥ k(X₁+Y₁). Thus d ≥ 0 and b = −1 − dX₁ < 0 for the shortest walk. In particular the LP is feasible from its counts.

At i = 1 the putative left neighbor is absent. Every forward translated column has nonnegative horizontal coordinate and nonpositive vertical coordinate. Every reversed column has strictly negative vertical coordinate. The equality at b < 0 forces positive mass on a reversed column. The optimum exists and is **strictly negative**. See ZeroResidual.actual_negative and LPBoundary.negative_endpoint. These witnesses concern the full inner graph with an actual critical output. A copy at an outer source admits every inner assignment, since every outer direction starts there.

**Minimal repair**. Drop the assumption on the sign of the optimal value and the unsupported left neighbor. For interior indices where the left-neighbor argument applies, the feasibility bullet on p. 31 must also say that both b and the selected horizontal coordinate are negative, so their quotient is positive. For every feasible weight vector with objective z, both z ≤ −ib and z ≤ −(i−1)b hold by summing the two supporting inequalities. For d ≤ 0 the first gives dy ≤ −ib + dYᵢ ≤ −ib. For d ≥ 1 the second gives dy ≤ −ib + dx − d(Xᵢ−Yᵢ) ≤ −ib since dx ≤ r/2 ≤ Xᵢ−Yᵢ. This proves the desired conclusion including endpoint indices. If b > 0, feasibility forces i < c, and column (1,−i) attains the first bound with weight b. For b < 0 and i > 1, column (−1,i−1) attains the second bound with weight −b. For b = 0, the zero solution attains zero. These exact values only describe the relaxed program. The supporting-line bounds also supply a direct proof without the LP. See LPBoundary.case_bounds, Inner.deviation and Incident.lemma15.

## Further internal proof corrections

| Location | Witness or issue | Local correction |
|---|---|---|
| T4, p. 2 | p(n) = n²+1 grows faster than the square root but cannot be the size of a set of ordered pairs. | Use feasible cardinalities. The existing theorem makes this domain explicit. |
| §2.1, pp. 3–4 | Unused edges may be discarded without affecting the listed demands. For example take one demanded edge and a second edge in a disjoint component. Deleting all edges allows infinite distortion. | Require coverage for the blanket deletion claim and use a lower bound on error. The actual canonical edges partition the graph. |
| §2.4, p. 7 | The outer cell (1,h) is above the source band and cannot be reached by a positive horizontal step. It lies on no ray. The inner vertices at that cell remain even after unused connectors are removed. | Replace the claim about each copy by an average. The sum of nonterminal visits equals the outer edge count. Its mean is between the direction count divided by 18 and half the direction count. There are as many directions as inner demands, and four times their squared count is c¹⁰⁶ times the inner area. No copy exceeds the direction count. |
| D4, p. 9 | u = 1·u + 0·v for distinct u,v. The zero term defeats the literal conclusion. | Quantify over the nonzero support. Signed coefficients also rule out distinct antipodes, even though an unsigned notion could allow them. |
| L2–3, pp. 9–11 | Width 8, height 16, r = 2, direction (2,2). The legal singleton has squared norm 8 > 4. | Use its horizontal cap X ≤ r and the cone to handle the two coordinates separately. |
| P4, p. 17 | A step at least r/2 gives the next x-coordinate at least width plus the start. | The resulting coordinate already strictly exceeds the width. |
| L7, pp. 17, 37–38 | A sector of arbitrarily small positive width starting at a selected angle still contains that point. | Add one to the uniform estimate. Angular separation yields 1 + ψt²/6 at radius t³. |
| L8, p. 18 | Independent thresholds allow t²/c⁶ to tend to zero even though stripe size is a positive integer. | Choose compatible scales. RoundScale proves them in the final family. |
| L9, p. 19 | Width 12k, height 24k and radius 4k satisfy 16r² ≤ area while 4r > width, for every positive integer k. | Impose 4r ≤ width directly, as in RoundGrid. |
| L4 and L10 | The ratio of inner area to inner demands is 4m + 2/c on the chosen family. Its integer remainder before division is 2β > 0. | Use 4m edges per connector and 4m−1 new internal vertices. |
| L13, pp. 23–24 | Dropping a negative constant in a lower estimate needs slack. | Keep the gain from the subdivision term. At the available scale z = 4m ≥ 8c²⁰, so z/(4c²⁰) ≥ 2. |
| L14, p. 24 | The last positive inner step has X = c¹⁰² > c². | Bound the absolute vertical component by c². |
| P10, p. 25 | For a positive-length ray with X > 1 and Y > 0 the claimed multiplication by Y alone gives a strictly excessive vertical displacement. | Use X times vertical displacement equal to Y times horizontal displacement. Equal directions then give equal translations. |
| P15, p. 32 | The sign of an optimum bounds the actual residual but need not be attained by the walk. | Replace the last zero equality by an upper bound of zero. See the explicit walk below. |
| Appendix A, p. 37 | At taxicab length one there are four vectors. The printed sum at m = 1 is 12 > 8. The point (3,4) has Euclidean norm 5 but taxicab norm 7. | Enclose the Euclidean ball in an integer square, remove the origin and count (2⌊m⌋+1)²−1 ≤ 8m². Short differences then have count at most αt²/2 at cutoff √α t/4 if the difference map is injective and avoids zero. |
| Appendix A, pp. 37–38 | The two strongly exposed radius-five points (4,3) and (3,4) have opposite horizontal difference signs in cyclic order. | Omit the closing edge in the ordered argument. Increasing both integer coordinates would increase radius by at least one. In a thinner band, increasing angles give weakly decreasing x and weakly increasing y. Skipping intermediate points preserves the gap. |
| Appendix B, pp. 38–39 | At i = 1 and b = 1, put unit weights on the first-family columns (0,0) and (1,−1). Objective −1 saturates z ≤ −b, yet two weights are positive. | State existence of a sparse optimum. The optimum value admits the claimed representation. The universal assertion about supports fails. |

### A shortest witness for Proposition 15

Take c ≥ 3 and height at least ten. Start the reference at (3,1) along e₂, and the competing path at (3,2) along e₁ and then e₃. Its second edge really occurs in the graph because (3,2)+e₁ = (1,5)+e₃. Also e₁+e₃ = 2e₂+(0,−1). The two prefixes therefore meet after two edges. Continue along the common reference suffix. The supporting inequality for i = 2 forbids a shorter walk, since that would imply −1 ≤ 2dX₂ for d ≤ −1. Thus d = 0 and dx = b = 0, while dy = −1. ZeroResidual.strict_zero proves the exact distance and both residuals. The conclusion of P15 survives.

## Positive assertions newly proved

**Uniform subdivision.** The model uses one oriented representative for each undirected edge and a private chain with k internal vertices. A cut-avoiding walk contracts to an original walk avoiding the corresponding edge, with length at most the subdivided length divided by k+1. A walk avoiding a used edge of the unique shortest route must take at least one additional edge. Expansion and contraction yield an additive gap of at least k+1. The sparse bound follows from at most (k+1)E edges and V+kE vertices. Internal vertices have their two consecutive neighbors by the definition of the chain. Their proportion kE/(V+kE) approaches one if kE/V grows without bound. The proportion statement needs a density hypothesis in a general family.

**Uniqueness after composition.** Fix a demand and a walk no longer than its reference. The existing shortestness certificate makes it simple. An expensive move gives a positive gap, so only stationary and same-stripe moves remain. The projected distance forces at least the reference number of forward moves. The potential-adjusted payment forces at most that many. Equality forces every canonical chain in order. Next take the subgraph whose edges occur in the competing walk. The alignment and copy-penalty estimates force every inner block to be present, since even one absent block would cost an extra step. Thus every edge of the simple reference belongs to the competing simple path. Peeling the unique first edge at the source proves equality of walks. Injectivity of the embedding of the active graph transports the result through pruning.

**Negative cost before adjustment.** On the divisible width family, the first direction from (1,1) needs more than L steps to traverse horizontal extent Lr. The last direction needs L. Raise the second starting height by the difference between the vertical advances. The height bound makes this a legal starting port, and the targets coincide. Use the shorter path and then the reference connector at an outer source. The total beats its projected price. A shortest such walk decomposes into moves. The other classes have nonnegative raw cost, so some forward move in the same stripe has negative raw cost. Lemma 16 still gives nonnegative adjusted cost.

**Scope of alternate routes.** The strictly exposed separated annulus gives L7 without the cyclic hull or greedy trimming argument. For the final lower bound an inner-edge pigeonhole argument already gives many damaged copies on one route. It bypasses the need to recover that statement from a total-edge count. The new half-route and quiet-move estimates also verify those individual printed steps. See CROSSWALK.md for all remaining distinctions.

## Verification boundary

The finite checks (`companion/finite_checks.py`) recompute small examples without reading Lean output. They exercise graph contraction by breadth-first search, compute step coordinates by a recurrence, check shortest-prefix obstructions and enumerate Euclidean lattice balls. They do not replace proof or second-reader review. A reviewer should first compare pp. 7, 25, 31–32 and 37–39 with the quantifiers and signs used here, then inspect the pruning lift and the exact program feasibility hypotheses in the linked declarations.

## Supplementary mathematical checks of alternate arguments

These are direct mathematical checks. Separate Lean certificates are identified in the crosswalk where available.

### Why arbitrary plugs can fail (p. 6)

Use a triangle on A,B,C with each of AB, BC, AC a single-edge outer request in the indicated direction. Each has a unique shortest path. The inner tree is a three-arm star with arm lengths 1, 1, 6 and a request from its center to the end of each arm. These three paths are unique and edge-disjoint. There are nine inner vertices and three requests, hence connector length three. Assign the long arm to AC. A connector always goes from the corresponding leaf to the center at the next outer vertex. Between the centers at A and C the composed AC walk costs 6+3 = 9. Going via B costs (1+3)+(1+3) = 8. This verifies the motivation for extra hypotheses in the overview, outside the narrower grid theorem. The finite checks also enumerate this graph. The separate historical sufficiency claim about layered graphs needs a convention on endpoint layers and allowed attachments. The paper gives no general layered-product theorem.

### Appendix A, property 2

For a finite first-quadrant set W of nonzero vectors satisfying the signed support convention and containing at least two points, every member is an exposed vertex of the polygon conv(W ∪ −W). Indeed if a member were a convex combination of the other signed vertices, this would violate the defining support property. A term from its own negative cannot by itself give the member. Distinct positive multiples are forbidden by the same property. With at least two distinct directions the polygon has the origin in its interior by central symmetry and spanning. The polar order of the vertices of a convex polygon about an interior point is the boundary order, since each ray meets the boundary once. Thus nonwrapping consecutive W points in one quadrant give successive boundary edges. No two have identical directed differences, since parallel edges pointing the same way would maximize the same outward functional on two separate faces of a convex polygon. The closing difference has the reverse coordinate signs, and hence is distinct from the rest. For the thinning step one can simply keep the last point without testing a closing difference.

For two or more survivors in an angular interval within the quadrant, let a,b be the extreme angles. Each intermediate point lies beyond the straight chord joining the two extreme points. Otherwise it would lie in their triangle with the origin, violating signed extremality. Each is therefore in the hull formed by that chord and the outer arc, together with the two radial boundary segments. Its perimeter is at most 2r(b−a)+4/t by the arc bound and two possible radial discrepancies of at most 1/t each, with r = t³. The perimeter of an enclosed convex polygon cannot exceed this value. For example one may approximate the arc by inscribed polygons and cut by the halfplanes supporting the enclosed polygon, each cut shortening the perimeter by the triangle inequality. Equivalently, bound the polygonal chain directly by its total coordinate variation, which telescopes by ordered_signs and is at most √2 times the endpoint distance. This distance is at most r(b−a)+1/t. With gaps greater than √α t/4 this gives the corrected count 1+O(ψt²) for large t, by absorbing the radial term when there is at least one gap. A sector spanning the angle origin may be split into two intervals for the order-of-growth argument. Circular gives the sharper bound with only one singleton allowance.

The blanket perimeter comparison with arc length can fail for a singleton. For example take r = N + 1/(2N) for integer N ≥ 2, with selected point (N,0). Its radial deficit is positive and at most r^(−1/3). A sector containing this point can have arbitrarily short arc. The augmented hull still contains a segment of length 1/(2N). Handle zero and one points directly or retain the radial term. This issue affects the auxiliary hull argument only.

### Appendix A, property 3 and the first-octant reduction

The half-chord normal to v has length at most √(r² − (r−1/t)²) ≤ √2 t. Therefore the half-angle from the radial direction is at most π√2/(2t²), using sin u ≥ 2u/π on [0,π/2]. The corrected sector estimate permits O(1) deletions per selected point. A previously selected shorter point cannot have projection at least the current length by Cauchy–Schwarz. At equal lengths equality would identify the two points. This proves the minimum-length ordering argument. An angular interval of width at most π/4 meets at most two octant interiors, so a closed octant contains at least half its points. A signed coordinate permutation sends that octant into the first octant and preserves dot products, lengths, integrality, angles and signed representations. If the projection condition is interpreted as a one-sided signed comparison on arbitrary sets, the implication to signed strong convexity needs qualification. Opposite unit vectors satisfy the one-sided strict comparison yet fail D4. In the chosen first octant, dot products are nonnegative and the strict comparison suffices.

### Counting connectors and the final pigeonhole step

Each connector at a copy identifies an outer ray and specifies whether it enters or leaves that cell. The same ray cannot visit the cell twice by strict horizontal monotonicity. This injects incident connectors into the two slots per ray counted in incident_bound. A simple path using only reference connectors must cross every chain in order. After contracting each copy, these chains form a line, and every link on that line is a cut edge. Traversing a link twice contradicts simplicity. If there are K inner traversals of common length L and K chains of common length z, retaining all chains and at most half the total edges retains at most K(L−z)/2 inner edges. At most K/2 complete blocks can survive. If L < z these hypotheses are inconsistent. The actual main proof uses the inner mass comparison and the alignment theorem directly.


# Claim audit of arXiv 2207.11832v2

The [43-page version of 5 October 2022](https://arxiv.org/pdf/2207.11832v2) is the sole paper source. Pages below are the printed numbers, one less than the PDF page index counted from one. The title page carries the abstract. D, T, L and P denote definition, theorem, lemma and proposition.

The numbered index (`notes/index.md`) from the recovered archive gives all 55 items with source lines. Its scope notes (`notes/scope.md`) give the exact parameter restrictions and alternative constructions. This audit adds the status of the assertions inside and outside the numbered statements. The new declaration index (`notes/additions.md`) links every additional proof to its source. The mathematical review notes (`REVIEW.md`) give witnesses and repairs.

The tab-separated register (`notes/claims.tsv`) combines both tables and gives source locations.

**Status key**. Proved means the specified claim has a Lean certificate. New means this checkpoint adds one. Repaired means a literal reading needs the stated change. Replaced means a different rigorous argument gives the result and the printed route may remain unverified. Conditional identifies assumptions. Cited, discussion and conjecture identify other boundaries. Module names refer to filenames in Unlayered. A result can have more than one status.

## Status of the numbered statements

| Status | Items | Exact scope |
|---|---|---|
| Definitions | D1–3, D5–11 | Simple undirected unweighted graphs, extended distances for unreachable pairs, ordered requests, simple path cuts, signed projections and componentwise displacement. |
| Repaired | D4 | Require equality only on the nonzero support. |
| Cited and proved internally | T1 [9], T3 [23], L20 [11] | Independent Lean proofs. For L20 the authors' specialization and symmetry argument are separate issues. Size estimates are asymptotic. |
| Proved | T2, T4, T5, T6 | Arbitrarily large sizes for each budget. T4 uses feasible cardinalities. T6 gives at least the chosen budget parameter. |
| Informal | L1 | An existence reading in Main. No characterization of all possible amended graphs. |
| Proved under construction assumptions | L2–6, L9–10 | See width, integrality and subdivision conventions below. L4 is pre-pruning and permits arbitrary plugs. L10 concerns the prescribed plug and active graph. |
| Repaired | L7, L8 | Singleton correction for arbitrary sectors. Joint choice of stripe count and radius. |
| Proved | L11–19 | L15 applies to arbitrary walks in the inner graph. L17–19 treat simple paths, enough for shortest distances. |
| Proved | P1–11 | See the corrected coordinate calculation in P10. |
| Proved by stronger bounds or existence | P12–18 | Feasible programs admit a sparse optimum. P13–15 use both supporting lines. The printed P14 and P15 arguments have false intermediate claims. |

## Abstract and Sections 1–2

| Page | Assertion or proof step | Status and evidence |
|---|---|---|
| 0–2 | Upper and lower stretch at linear size | Cited [9]. Multiplicative and RealStretch prove both parts of T1. |
| 0–2 | Earlier additive upper and lower bounds, dense regimes, applications and priority claims | Cited literature or historical discussion. No use as premises. The project does not audit other papers. |
| 2 | Exact preservation for square-root many demands | Cited [23]. Preservers proves the explicit n + p² bound. |
| 0–2, 33–34 | A fixed linear budget fails for sub-seventh error | Proved. Spanners.two_of_five and RealErrors use T5 with a sufficiently large budget and round real allowances down. |
| 0–2, 33–34 | Larger demand count and fixed error | Proved. Spanners.four_of_six pads a hard set after choosing a parameter greater than the allowance. New infeasible_count shows why p ≤ n² is necessary. |
| 3 | Outer unique shortest paths and disjointness | Conditional in the framework. StrongUnique and WalkEdges verify them in the grid. |
| 3 | Delete a used edge for +1. Insert k vertices per edge for at least +k | New Subdivision.step, expand, slot_iff, across, track, amplification. The sharper k+1 holds for all walks avoiding one link. k=0 covers the unextended case. |
| 3 | Any proper edge deletion and linear edge count | Requires coverage for the first claim, supplied by WalkEdges.exact_partition. New Subdivision.sparse gives at most 2N edges for k ≥ 1. The fraction of new vertices tends to one when kE/V grows unboundedly. This last comparison is arithmetic in the review, without a separate Lean limit theorem. |
| 4 | Match passing paths to inner pairs | Conditional simplification in the overview. New ConstructionAudit.shared_point and copy_load show at most one path per direction per cell. RoundGrid.matching assigns one inner request per direction globally. |
| 4 | Composed canonical paths are unique shortest | New ComposedUnique.path_eq, force, all_chains, all_blocks, unique and composed_unique prove exact equality of walks for every actual pruned request. The generic statement requires more than arbitrary bijections. |
| 4 | Most edges lie in inner copies and some route loses many | Mass and ProductGap.retained, many_absent. The ratio depends on the chosen density parameter relative to the budget. |
| 4 | Same sequence costs an extra step per damaged copy. Leaving it costs an extra extension | ProductGap.copy_penalty, aligned_gap, product_gap and RoundDetours. The overview's error scale is a lower guarantee. A pointwise upper bound fails for disconnection. |
| 5 | Shared single edges can be tolerated by alternation | Conditional comparison. Distinct two-edge turns would permit distinct inner assignments, given enough edge-disjoint inner paths. This hypothetical product and its efficiency are outside the actual construction. Prior implementations are attributed to [3,27,33,34]. |
| 5–6 | Unlayering and replacing the usual layering argument | Discussion plus L1. The supplement to REVIEW.md gives an arbitrary-plug counterexample. The historical layered sufficiency comparison is unformalized. Main gives an existence consequence. The concrete geometric work appears under Sections 5–6. |
| 7 | Cluster budgets and behavior of a path-buying algorithm | Cited framework [2,13,17,23,31]. The square-root budget follows from T3. Exact cluster identity, chosen paths and threshold classification are unverified comparisons. The paper does not specify a run or tie-breaking for them. |
| 7 | At least square-root many canonical traversals through each copy | Repaired. New ConstructionAudit.empty_corner refutes the universal reading. mean_load and InnerCounts.lemma6_pairs prove the average scale. incident_bound counts two available incidence slots per passing route. |
| 7–8 | Necessity of unlayering, joint alternation with S × S, borderline clusters, optimal preserver construction, potential tightness | Conjecture, hypothetical design or cited context [15,23,34]. No theorem about those algorithms is inferred. |

## Sections 3–5

| Page | Assertion or proof step | Status and evidence |
|---|---|---|
| 8–9 | Ignoring integrality, signed combinations | Repaired. Base.Strong and new ProofArithmetic.zero_coefficient. BaseCounts.floor_bound, Widths and RoundScale supply discrete choices in the construction. |
| 9 | Horizontal component and angle imply strip arrival before exiting | BaseCounts.angular_shape, AngleGrid.of_angle, Base.endpoint and Grid.canonical. New ConstructionAudit.long_direction refutes a Euclidean cap deduced from the horizontal cap. |
| 9–11 | Source, target and path length bounds, number of demands | Demands.spec, Demands.demand_injective, BaseCounts.pair_bounds. Floor counts require r and height at least two. |
| 9–11 | Every used edge is on a single ray, total edges and unique shortest walks | GridEdges.edge_unique, edge_count, WalkEdges.exact_partition, BaseCounts.edge_bounds, Signed and StrongUnique. Equality in signed step averages forces the direction. |
| 11–13 | Compose via plugs, connectors and copies. Count before pruning | GeneralGrid.lemma4_general and Arbitrary.simple_any. Positive integral z with z times outer direction count at most inner area. See ConstructionAudit.shared_point, copy_load and incident_bound for the per-cell counts and the review supplement for the injection. Original and Unpruned give the actual density comparison. |
| 13–14 | Successive input cuts partition a simple path. Whole chains, inner pieces, four exclusive classes and canonical moves | Moves, Bridge, Segments, InCopyWalk, MoveTypes, Decomposition, Exclusive and OwnMoves. Positive subdivision count for exclusivity. |
| 14–16 | Signed displacement, linear functional and total excess, telescoping input potentials | Accounting, Functional, Ledger, Displacement.unit_total, projection_delta and Totals.totals. Endpoints have equal potential. |
| 15–16, 24–27 | Negative unadjusted cost can occur within one stripe | New NegativeMove.collision, cheap_start, negative_piece and negative_move. The witness is a simple input-to-input move in the constructed product. No assertion that a particular same-demand competitor contains it. |
| 16–17 | Inner signed exposure, integrality, monotonic slopes and cone bound | Inner.twiceY, parabola, support, Base.innerExposes, InnerCounts.lemma5. New ConstructionAudit.largest_angle bounds the actual maximum. |
| 17 | Choose divisible width and compatible aspect ratio. Last in-bounds point is exact | Widths.widths, Scales, InnerGrid.equal_x and translate. Even c on the selected family. A horizontal step at least r/2 suffices because the initial coordinate is positive. |
| 17 | Inner pair and edge counts | InnerCounts.lemma6_pairs, lemma6_edges. In particular 4 times the squared pair count equals c¹⁰⁶ times inner area. |
| 17–18 | Near-circle points, strict self-projection and angular counts | Repaired L7. The implication to signed exposure uses first-octant nonnegativity. See Appendix A below. |
| 18 | Put a dense sector in the first octant and split into equal separated stripes | Replaced reflection and thinning by Shell.fits, Arc, Ribbons.rank, ordered, cross, partition, disjoint and lemma8. Joint scale supplied by RoundScale.scale. |
| 19 | Outer width, pairs and edges | New ConstructionAudit.outer_width refutes the area-only test as sufficient. RoundGrid.conditions uses 4r ≤ width. RoundCounts gives both finite estimates. |
| 19–20 | Pair-to-direction bijection, equal stripes exactly for equal inner directions | RoundGrid.address_inj, matching, match_vec, stripe_iff and plug_iff. Use the inverse enumeration to plug. Exact cardinality avoids arbitrary thinning, which could unbalance stripes unless done uniformly. |
| 20 | Choose extension length and remove unused edges and slots | Repaired. RoundScale.exact_area and subdivision, new ProofArithmetic.ratio_remainder, Unpruned.live_bounds, LiveRoutes and PrunedRoutes. All inner vertices remain. The footnote suggesting a different terminal port describes an unverified variant. The actual routes use the final input port. |
| 20–21 | Final path partition, sizes, density and demand count | PrunedRoutes.pruned_partition, pruned_total, Original.active_density and RoundCounts.final_size, pair_scale, z_scale. |

## Section 6

| Page | Assertion or proof step | Status and evidence |
|---|---|---|
| 21–22 | Inner crossings and canonical length bounds, backward sign and projection cost | Ports.crossing, canonical_length, UnitLength.proposition7 and LocalMoves.lemma11. |
| 22 | Zigzag has two chains, small displacement and positive gap | Bridge and LocalMoves.lemma12. New IntermediateBounds.zigzag_chord bounds displacement by 1/t + ψt³ for radius t³. |
| 23–24 | Distinct stripes lose projected distance. The loss pays the crossing discrepancy | AngularLoss, Projection, RadiusProjection.proposition8, RoundPrices and LocalMoves.lemma13. Use L8(5b) for interstripe angles. New ProofArithmetic.absorbs_two supplies the scale for retaining the constant term. |
| 24 | The potential range absorbs at most half the lower bound | Potential.pot_bounds and proposition9 for all three expensive move types. |
| 24 | Stationary steps pay for the potential variation | LocalMoves.lemma14 and new ConstructionAudit.stationary_component. Use the vertical component. |
| 24–25 | Move update in both coordinates | InnerGrid.translate, Ports.update and Displacement.proposition10. New ProofArithmetic.slope_repair refutes the printed vertical calculation and supplies the missing factor. |
| 25–27 | Any reachable output, including a different reference direction, satisfies the inner distance bound | Inner.graphDistanceWalk, graphDistance and Incident.deviation_bound, lemma15. A supporting-line argument applies to every allowed walk. |
| 27–28 | Same-stripe potential update makes the excess nonnegative | LocalMoves.lemma16 uses the inner inequality and the displacement update. |
| 28–30 | Vertical identity, signed edge counts and LP feasibility, domination of the actual vertical residual | Inner.delta₂, WalkProgram.name, count_steps, dominates and Optimal.proposition12. Feasibility is explicit. The LP drops the fixed total number of steps. Negative and positive steps are indexed by a Boolean and an integer, since their horizontal coordinates have opposite signs before translation. |
| 30–32 | Positive, negative and zero horizontal residual | Inner.deviation and new LPBoundary.case_bounds handle both signs without neighbor assumptions. New negative_endpoint, ZeroResidual.actual_negative and strict_zero identify failed intermediate inferences in P14 and P15. |
| 32 | A costly move gives the target gap | RoundDetours.lemma17 and telescoping. |
| 32–33 | Otherwise count forward steps, bound inner and connector lengths separately, derive alignment on equality | New IntermediateBounds.quiet_links and quiet_totals plus RoundDetours.lemma18. A foreign connector forces at least one more full chain. See the review supplement for the cut argument when there is no foreign connector. |
| 33 | Union of the cases | RoundDetours.lemma19. Shortest paths can be taken simple. The main proof also handles arbitrary walks by contraction. |
| 33–34 | Few retained edges on some canonical path. Many damaged copies force excess | New ConstructionAudit.half_route proves the half-retention step. ProductGap.many_absent uses inner mass directly. Tolls, Alignment, RoundGap and PrunedGap prove the distance conclusion. |
| 33–34 | Choose growing radius and eliminate parameters for the exponent 1/7 | RoundResults.seventh and PrunedResults.theorem5. Exponent slack is absorbed in the c⁸⁰ loss. RealBounds handles the ceiling of the real budget. |
| 34 | Fix a sufficiently large radius then grow width for square-root requests | RoundResults.parameters and new ProofArithmetic.radius_large permit arbitrary fixed lower thresholds. The polynomial growth remark on p. 19 concerns the T5 regime only. PrunedResults.theorem6 and RealBounds.theorem6 give the claimed lower bound. |

## Appendices

| Page | Assertion or proof step | Status and evidence |
|---|---|---|
| 37 | L20 and the claimed consequences of [11] | Cited result with authors' additional inferences. Primitive, Fractions, Normals, Tangent, Shell and Circular.lemma20_all prove the required existence independently. No certification of the reading of [11]. |
| 37 | Symmetry implies signed strong convexity. Pass to a subset | Repaired. Sectors.no_antipodes and signed_example refute the symmetry inference. Restriction preserves a universal support condition. Ribbons.support proves the needed case. |
| 37 | Quadrant choice, circular ordering, distinct integral differences | Replaced by a direct first-octant construction. Integrality is by type. REVIEW.md gives a polygon proof of distinct differences under signed extremality, without a separate Lean certificate. The new counting lemma states injectivity as a hypothesis. |
| 37 | Count short vectors and discard few | New LatticeAudit.count_obstructions, short_vectors and short_differences. Use the integer square without zero. |
| 37–38 | Skipping points preserves the gap because coordinate signs agree | Repaired. New LatticeAudit.cyclic_signs, radial_step, ordered_signs and skipped_gap. Use nonwrapping ordered differences in the thin band. |
| 38 | Convex hull boundary, containment and perimeter argument for sector counts | Replaced. Angles and Circular count points by uniform angular separation, including wrapped intervals. REVIEW.md handles the radial term and a singleton obstruction. The intermediate hull and perimeter assertions have no separate Lean certificate. |
| 38 | Perpendicular cap length, excluded angles, greedy deletions and shortest-first order | Replaced by Chords.spread, gap_chord, Sectors.chord and Shell.strict. Pairwise strictness is simultaneous. REVIEW.md gives the cap and ordering argument. The literal greedy algorithm and its cap estimates are not independently formalized. |
| 38–39 | Every optimum has sparse support | Repaired. New LPBoundary.nonsparse_optimum. Only existence is needed. The two-term optimal value can still be represented sparsely. |
| 39–40 | Reallocation in the first family keeps the second, preserves horizontal equality and improves the objective | Reassign.proposition16 and Neighbors. Missing neighbors receive zero mass. |
| 40–41 | Opposing adjacent weights can be cancelled in either order | New IntermediateBounds.cancel_pair and Translated.sparse_solution. |
| 41–42 | Collapse the negative family onto its extreme column and preserve feasibility | New IntermediateBounds.compress_second, Translated.sparse_solution and Optimal.proposition12. The resulting existence theorem permits at most one positive weight even across both families. |

The dependency export (`notes/dependencies.md`) is the check on which arguments the main results actually use. The old conditional reductions in Parameters and Forcing are outside all six closures. The nine new files check additional assertions separately. They change no predecessor theorem. The unverified comparisons and replaced historical arguments above are explicit boundaries on any claim of line-by-line coverage.


# Numbered correspondence

The [versioned PDF](https://arxiv.org/pdf/2207.11832v2) uses printed page numbers. Follow the Lean links for precise hypotheses and see scope and corrections (`scope.md`) for differences in statements and proofs. Several results share a stronger proof.

| Item | Page | Lean declarations | Reading guide |
|---|---:|---|---|
| Definition 1 | 1 | Spanners.Multiplicative (`Unlayered/Spanners.lean#L15`) · RealStretch.Stretch (`Unlayered/RealStretch.lean#L8`) | Multiplicative stretch |
| Definition 2 | 1 | Spanners.Additive (`Unlayered/Spanners.lean#L19`) · Spanners.allPairs (`Unlayered/Spanners.lean#L26`) · RealErrors.Meets (`Unlayered/RealErrors.lean#L7`) | Additive error on every pair |
| Definition 3 | 2 | Spanners.PairwiseAdditive (`Unlayered/Spanners.lean#L23`) · RealErrors.Meets (`Unlayered/RealErrors.lean#L7`) | Additive error on the given ordered pairs |
| Definition 4 | 9 | Base.Strong (`Unlayered/Base.lean#L7`) · Sectors.signed_example (`Unlayered/Sectors.lean#L15`) | Only nonzero coefficients constrain the support. |
| Definition 5 | 13 | Moves.IsMove (`Unlayered/Moves.lean#L10`) · MoveTypes.Classified (`Unlayered/MoveTypes.lean#L20`) · Exclusive.stationary_iff (`Unlayered/Exclusive.lean#L83`) | A nonempty piece between successive input ports |
| Definition 6 | 14 | Accounting.vector (`Unlayered/Accounting.lean#L12`) · Displacement.coordinates (`Unlayered/Displacement.lean#L13`) | Outer displacement |
| Definition 7 | 15 | Accounting.distance (`Unlayered/Accounting.lean#L15`) · Displacement.projection_delta (`Unlayered/Displacement.lean#L28`) | Signed scalar projection |
| Definition 8 | 15 | Accounting.unitLength (`Unlayered/Accounting.lean#L16`) · Displacement.unit_total (`Unlayered/Displacement.lean#L15`) | Cost per projected distance |
| Definition 9 | 15 | Accounting.delta (`Unlayered/Accounting.lean#L17`) · Ledger.delta (`Unlayered/Ledger.lean#L23`) | Excess over the projected cost |
| Definition 10 | 15 | Accounting.amortized (`Unlayered/Accounting.lean#L18`) · Ledger.debit (`Unlayered/Ledger.lean#L24`) | Subtract the change in potential. |
| Definition 11 | 24 | Ports.δ (`Unlayered/Ports.lean#L35`) · Displacement.proposition10 (`Unlayered/Displacement.lean#L7`) | Apply the scalar displacement to each coordinate. |
| Theorem 1 | 1 | Multiplicative.theorem1 (`Unlayered/Multiplicative.lean#L39`) · RealStretch.upper (`Unlayered/RealStretch.lean#L30`) · RealStretch.lower (`Unlayered/RealStretch.lean#L36`) | Logarithmic stretch, upper and lower bounds |
| Theorem 2 | 2 | RealErrors.theorem2 (`Unlayered/RealErrors.lean#L37`) · PrunedResults.theorem2 (`Unlayered/PrunedResults.lean#L74`) · Spanners.two_of_five (`Unlayered/Spanners.lean#L91`) | Any sub-seventh additive error fails. |
| Theorem 3 | 2 | Preservers.theorem3 (`Unlayered/Preservers.lean#L52`) · Preservers.preserver (`Unlayered/Preservers.lean#L13`) | Exact preservation at the square-root threshold |
| Theorem 4 | 2 | RealErrors.theorem4 (`Unlayered/RealErrors.lean#L42`) · PrunedResults.theorem4 (`Unlayered/PrunedResults.lean#L75`) · Spanners.four_of_six (`Unlayered/Spanners.lean#L104`) | Fixed error and feasible counts above square-root growth |
| Theorem 5 | 33 | RealBounds.theorem5 (`Unlayered/RealBounds.lean#L25`) · PrunedResults.theorem5 (`Unlayered/PrunedResults.lean#L42`) · RoundResults.theorem5 (`Unlayered/RoundResults.lean#L95`) | The seventh-power inequality at fixed linear edge budget |
| Theorem 6 | 33 | RealBounds.theorem6 (`Unlayered/RealBounds.lean#L45`) · PrunedResults.theorem6 (`Unlayered/PrunedResults.lean#L59`) · RoundResults.theorem6 (`Unlayered/RoundResults.lean#L104`) | Square-root many pairs force a gap at least the budget parameter. |
| Lemma 1 | 6 | Main.lemma1 (`Unlayered/Main.lean#L11`) | An existence formulation of the informal statement |
| Lemma 2 | 9 | Grid.canonical (`Unlayered/Grid.lean#L87`) · AngleGrid.of_angle (`Unlayered/AngleGrid.lean#L7`) · Base.endpoint (`Unlayered/Base.lean#L87`) | Rays reach the target strip. |
| Lemma 3 | 9 | GridEdges.partition (`Unlayered/GridEdges.lean#L101`) · WalkEdges.exact_partition (`Unlayered/WalkEdges.lean#L55`) · BaseCounts.pair_bounds (`Unlayered/BaseCounts.lean#L29`) · BaseCounts.edge_bounds (`Unlayered/BaseCounts.lean#L38`) · StrongUnique.strong_unique (`Unlayered/StrongUnique.lean#L26`) | Finite grid counts, edge partition and uniqueness |
| Lemma 4 | 12 | GeneralGrid.lemma4_general (`Unlayered/GeneralGrid.lean#L104`) · Arbitrary.simple_any (`Unlayered/Arbitrary.lean#L62`) · Original.lemma4 (`Unlayered/Original.lean#L45`) | Before pruning, for every plugging bijection with a positive connector length within the subdivision budget |
| Lemma 5 | 17 | InnerCounts.lemma5 (`Unlayered/InnerCounts.lean#L9`) · Base.innerStrong (`Unlayered/Base.lean#L81`) | Inner vectors, cone and signed convexity |
| Lemma 6 | 17 | InnerCounts.lemma6_pairs (`Unlayered/InnerCounts.lean#L48`) · InnerCounts.lemma6_edges (`Unlayered/InnerCounts.lean#L56`) | Inner grid counts |
| Lemma 7 | 17 | Circular.lemma7_circular (`Unlayered/Circular.lean#L62`) · Angles.lemma7 (`Unlayered/Angles.lean#L59`) · Sectors.tiny_sector (`Unlayered/Sectors.lean#L22`) | Uniform sector count requires the additive one. |
| Lemma 8 | 18 | Ribbons.lemma8 (`Unlayered/Ribbons.lean#L122`) · RoundScale.subdivision (`Unlayered/RoundScale.lean#L80`) | Equal stripes on compatible scales |
| Lemma 9 | 19 | RoundCounts.outer_edges (`Unlayered/RoundCounts.lean#L30`) · RoundCounts.outer_pairs (`Unlayered/RoundCounts.lean#L26`) | Outer grid estimates |
| Lemma 10 | 20 | PrunedRoutes.pruned_total (`Unlayered/PrunedRoutes.lean#L37`) · PrunedRoutes.pruned_partition (`Unlayered/PrunedRoutes.lean#L19`) · Original.active_density (`Unlayered/Original.lean#L32`) · RoundCounts.final_size (`Unlayered/RoundCounts.lean#L59`) · RoundCounts.pair_scale (`Unlayered/RoundCounts.lean#L17`) · RoundCounts.z_scale (`Unlayered/RoundCounts.lean#L69`) · Unpruned.live_bounds (`Unlayered/Unpruned.lean#L57`) | Combine the active vertex bounds with the counts. Connector length is rounded down. |
| Lemma 11 | 21 | LocalMoves.lemma11 (`Unlayered/LocalMoves.lean#L32`) | Backward move |
| Lemma 12 | 22 | LocalMoves.lemma12 (`Unlayered/LocalMoves.lean#L38`) | Zigzag move |
| Lemma 13 | 23 | LocalMoves.lemma13 (`Unlayered/LocalMoves.lean#L44`) | Forward move to another stripe |
| Lemma 14 | 24 | LocalMoves.lemma14 (`Unlayered/LocalMoves.lean#L55`) | Stationary move |
| Lemma 15 | 27 | Incident.lemma15 (`Unlayered/Incident.lean#L27`) · Inner.graphDistanceWalk (`Unlayered/Inner.lean#L116`) · Inner.graphDistance (`Unlayered/Inner.lean#L133`) | Two supporting lines bound every inner walk. |
| Lemma 16 | 27 | LocalMoves.lemma16 (`Unlayered/LocalMoves.lean#L69`) | Forward move within one stripe |
| Lemma 17 | 32 | RoundDetours.lemma17 (`Unlayered/RoundDetours.lean#L27`) | A path with an expensive move |
| Lemma 18 | 32 | RoundDetours.lemma18 (`Unlayered/RoundDetours.lean#L33`) | A path with only inexpensive moves and a foreign connector |
| Lemma 19 | 33 | RoundDetours.lemma19 (`Unlayered/RoundDetours.lean#L40`) | A simple path using any foreign connector |
| Lemma 20 | 37 | Circular.lemma20_all (`Unlayered/Circular.lean#L52`) · Shell.lemma20 (`Unlayered/Shell.lean#L66`) | Asymptotic size with an empty set allowed below the threshold |
| Proposition 1 | 14 | Decomposition.decomposition (`Unlayered/Decomposition.lean#L24`) · Exclusive.exclusive (`Unlayered/Exclusive.lean#L73`) · OwnMoves.own (`Unlayered/OwnMoves.lean#L68`) | Cut a simple path and classify its pieces. |
| Proposition 2 | 15 | Totals.totals (`Unlayered/Totals.lean#L32`) · Accounting.total_delta (`Unlayered/Accounting.lean#L40`) | The move differences sum to the length gap. |
| Proposition 3 | 15 | Totals.totals (`Unlayered/Totals.lean#L32`) · Accounting.telescope (`Unlayered/Accounting.lean#L47`) | The potential differences cancel. |
| Proposition 4 | 17 | InnerGrid.equal_x (`Unlayered/InnerGrid.lean#L71`) · InnerGrid.translate (`Unlayered/InnerGrid.lean#L85`) · Widths.widths (`Unlayered/Widths.lean#L9`) | The horizontal distance is independent of the source. |
| Proposition 5 | 20 | RoundGrid.plug_iff (`Unlayered/RoundGrid.lean#L44`) | Stripes agree exactly when the inner directions agree. |
| Proposition 6 | 21 | Ports.crossing (`Unlayered/Ports.lean#L16`) · Ports.canonical_length (`Unlayered/Ports.lean#L29`) | Lower and upper bounds on inner path lengths |
| Proposition 7 | 22 | UnitLength.proposition7 (`Unlayered/UnitLength.lean#L35`) | Upper bound on cost per unit distance |
| Proposition 8 | 23 | RadiusProjection.proposition8 (`Unlayered/RadiusProjection.lean#L43`) | Projection loss for distinct stripes |
| Proposition 9 | 24 | Potential.proposition9 (`Unlayered/Potential.lean#L59`) · Potential.pot_bounds (`Unlayered/Potential.lean#L33`) | The potential span pays for at most half the gap. |
| Proposition 10 | 25 | Displacement.proposition10 (`Unlayered/Displacement.lean#L7`) · Ports.update (`Unlayered/Ports.lean#L38`) | Update of input coordinates |
| Proposition 11 | 28 | Inner.delta₂ (`Unlayered/Inner.lean#L97`) | Vertical displacement identity |
| Proposition 12 | 30 | Optimal.proposition12 (`Unlayered/Optimal.lean#L23`) · WalkProgram.dominates (`Unlayered/WalkProgram.lean#L44`) | A sparse optimum for the relaxation of the walk counts |
| Proposition 13 | 30 | Inner.deviation (`Unlayered/Inner.lean#L102`) · Inner.graphDistanceWalk (`Unlayered/Inner.lean#L116`) | Positive horizontal residual, covered without a sign hypothesis |
| Proposition 14 | 31 | Inner.deviation (`Unlayered/Inner.lean#L102`) · Inner.graphDistanceWalk (`Unlayered/Inner.lean#L116`) | Negative horizontal residual, covered without a sign hypothesis |
| Proposition 15 | 32 | Inner.deviation (`Unlayered/Inner.lean#L102`) · Inner.graphDistanceWalk (`Unlayered/Inner.lean#L116`) | Zero horizontal residual, covered without a sign hypothesis |
| Proposition 16 | 39 | Reassign.proposition16 (`Unlayered/Reassign.lean#L37`) | Transfer the first family and preserve the second. |
| Proposition 17 | 40 | Translated.sparse_solution (`Unlayered/Translated.lean#L35`) · Optimal.proposition12 (`Unlayered/Optimal.lean#L23`) | At most one positive variable in the first family |
| Proposition 18 | 41 | Translated.sparse_solution (`Unlayered/Translated.lean#L35`) · Optimal.proposition12 (`Unlayered/Optimal.lean#L23`) | At most one positive variable in each family |


# Additions to the reviewed 115 modules

This table includes three private helper theorems. Module names identify files. See the crosswalk (`CROSSWALK.md`) for the purpose of each group.

| Source module | Theorem | Line |
|---|---|---:|
| ComposedUnique | path_eq (`Unlayered/ComposedUnique.lean#L8`) | 8 |
| ComposedUnique | combine (`Unlayered/ComposedUnique.lean#L42`) | 42 |
| ComposedUnique | step (`Unlayered/ComposedUnique.lean#L53`) | 53 |
| ComposedUnique | force (`Unlayered/ComposedUnique.lean#L73`) | 73 |
| ComposedUnique | all_chains (`Unlayered/ComposedUnique.lean#L88`) | 88 |
| ComposedUnique | all_blocks (`Unlayered/ComposedUnique.lean#L111`) | 111 |
| ComposedUnique | unique (`Unlayered/ComposedUnique.lean#L137`) | 137 |
| ComposedUnique | composed_unique (`Unlayered/ComposedUnique.lean#L160`) | 160 |
| ConstructionAudit | long_direction (`Unlayered/ConstructionAudit.lean#L11`) | 11 |
| ConstructionAudit | outer_width (`Unlayered/ConstructionAudit.lean#L26`) | 26 |
| ConstructionAudit | shared_point (`Unlayered/ConstructionAudit.lean#L33`) | 33 |
| ConstructionAudit | copy_load (`Unlayered/ConstructionAudit.lean#L47`) | 47 |
| ConstructionAudit | incident_bound (`Unlayered/ConstructionAudit.lean#L57`) | 57 |
| ConstructionAudit | empty_corner (`Unlayered/ConstructionAudit.lean#L64`) | 64 |
| ConstructionAudit | mean_load (`Unlayered/ConstructionAudit.lean#L88`) | 88 |
| ConstructionAudit | stationary_component (`Unlayered/ConstructionAudit.lean#L97`) | 97 |
| ConstructionAudit | largest_angle (`Unlayered/ConstructionAudit.lean#L105`) | 105 |
| ConstructionAudit | half_route (`Unlayered/ConstructionAudit.lean#L122`) | 122 |
| IntermediateBounds | quiet_links (`Unlayered/IntermediateBounds.lean#L12`) | 12 |
| IntermediateBounds | quiet_totals (`Unlayered/IntermediateBounds.lean#L33`) | 33 |
| IntermediateBounds | zigzag_chord (`Unlayered/IntermediateBounds.lean#L64`) | 64 |
| IntermediateBounds | cancel_pair (`Unlayered/IntermediateBounds.lean#L98`) | 98 |
| IntermediateBounds | compress_second (`Unlayered/IntermediateBounds.lean#L111`) | 111 |
| LPBoundary | nonsparse_optimum (`Unlayered/LPBoundary.lean#L8`) | 8 |
| LPBoundary | negative_endpoint (`Unlayered/LPBoundary.lean#L35`) | 35 |
| LPBoundary | case_bounds (`Unlayered/LPBoundary.lean#L79`) | 79 |
| LatticeAudit | count_obstructions (`Unlayered/LatticeAudit.lean#L9`) | 9 |
| LatticeAudit | short_vectors (`Unlayered/LatticeAudit.lean#L17`) | 17 |
| LatticeAudit | short_differences (`Unlayered/LatticeAudit.lean#L43`) | 43 |
| LatticeAudit | cyclic_signs (`Unlayered/LatticeAudit.lean#L60`) | 60 |
| LatticeAudit | radial_step (`Unlayered/LatticeAudit.lean#L80`) | 80 |
| LatticeAudit | ordered_signs (`Unlayered/LatticeAudit.lean#L95`) | 95 |
| LatticeAudit | skipped_gap (`Unlayered/LatticeAudit.lean#L113`) | 113 |
| NegativeMove | negative_piece (`Unlayered/NegativeMove.lean#L11`) | 11 |
| NegativeMove | cheap_start (`Unlayered/NegativeMove.lean#L42`) | 42 |
| NegativeMove | collision (`Unlayered/NegativeMove.lean#L68`) | 68 |
| NegativeMove | negative_move (`Unlayered/NegativeMove.lean#L144`) | 144 |
| ProofArithmetic | slope_repair (`Unlayered/ProofArithmetic.lean#L9`) | 9 |
| ProofArithmetic | absorbs_two (`Unlayered/ProofArithmetic.lean#L33`) | 33 |
| ProofArithmetic | ratio_remainder (`Unlayered/ProofArithmetic.lean#L48`) | 48 |
| ProofArithmetic | radius_large (`Unlayered/ProofArithmetic.lean#L58`) | 58 |
| ProofArithmetic | infeasible_count (`Unlayered/ProofArithmetic.lean#L67`) | 67 |
| ProofArithmetic | zero_coefficient (`Unlayered/ProofArithmetic.lean#L79`) | 79 |
| Subdivision | step (`Unlayered/Subdivision.lean#L27`) | 27 |
| Subdivision | expand (`Unlayered/Subdivision.lean#L45`) | 45 |
| Subdivision | slot_iff (`Unlayered/Subdivision.lean#L76`) | 76 |
| Subdivision | across (`Unlayered/Subdivision.lean#L111`) | 111 |
| Subdivision | track (`Unlayered/Subdivision.lean#L123`) | 123 |
| Subdivision | amplification (`Unlayered/Subdivision.lean#L142`) | 142 |
| Subdivision | sparse (`Unlayered/Subdivision.lean#L157`) | 157 |
| ZeroResidual | tail_walk (`Unlayered/ZeroResidual.lean#L11`) | 11 |
| ZeroResidual | two (`Unlayered/ZeroResidual.lean#L20`) | 20 |
| ZeroResidual | strict_zero (`Unlayered/ZeroResidual.lean#L33`) | 33 |
| ZeroResidual | actual_negative (`Unlayered/ZeroResidual.lean#L121`) | 121 |


