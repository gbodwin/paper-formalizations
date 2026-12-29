# Verified repairs and finite bounds

The two lower bounds use a route expansion, a corrected integral inner graph and a count of disjoint private edge sets. See SCOPE.md for the parameter ranges and ISSUES.md for the comparison with v1.

## Emulator conversion on pages 14–15

Fix one expansion of at most the given weight in the original graph per emulator edge, reversing it when needed. Use every edge on a selected short route for a critical pair, even when its endpoints do not lie on the critical path. For the counting argument a route is recorded by the finite set of edges it uses, with its total expanded length recorded separately. Each critical path with k outer steps demands its own k−1 distinct clique edges. Only the demands need be disjoint. Expanded clique sets may overlap.

In `Expansion.Routes.budget`, take integer slack δ with 32rδ ≤ a and δ < ψ, and a ≥ 8r. Suppose all expanded lengths are at most ψk + k−1 + δ. Write D = 4a + 32rδ. By the contraction and detour bounds, each path retains at least k−1−δ distinct demands. Multiplying by 32r gives at least 8a−32r−32rδ ≥ D. For δ=0 use 8r≤a. For δ≥1 use 32r≤32rδ≤a. Every used edge belongs to a short route. Its expansion contributes at most k+δ distinct clique edges since the route traverses at least ψk subdivision edges. Multiplying by 32r gives at most 128a+32rδ ≤ 32D by k≤4a/r. Double counting now yields D times the path count at most 32D times the emulator edge count. This contradicts the strict threshold since D>0.

The graph-level proof in Emulator.lean and FixedBudget.lean realizes the routes, preserves traversal multiplicities, checks both estimates and instantiates the parameters.

## Integral inner graph on pages 32–38

For the inner parameters only, use positive integers q and u with m=q², f=u², ν=qu, c=16m and a=400q³u². Coordinates start at zero. The grid has width 100mf and height 1600m²f, equal to a/√c and a√c. The selected integral directions w run from 12m through 16m−1. Using this subinterval of the allowed directions keeps the number of directions proportional to c and gives a uniform separation for Claim A.2. Each of m² seeds b per direction lies in the square [0,m)². The band and its translated copies use points

    p(w,b,k,j) = b + k(1,2w) + j(w,w²),    0 ≤ k < ν², 0 ≤ j ≤ f.

This replaces the incompatible rectangle directions and offset on page 33. The normal (2w,−1) has constant score on each level, and every allowed forward jump has score gain at least 96m². The seed score lies between −m and 32m². Equal vertices along one direction therefore have equal levels, then equal seeds and indices. Each undirected core edge fixes its direction and all its indices. Even allowing the unit grid edges, only the forward step (w,w²) attains gain w². A walk of at most f steps between the two designated factors must use the unique common band index, and all its vertices are forced.

The formal files Core, CoreWalk, Factors and Bands prove these statements in the grid model. The count of unordered private core edges is 4m³ν²f. In particular f counts edges, including the step into the last level. For the band factor indexing, `key i j` has zero-based value νi+j, equivalent to the paper's one-based row interval and residue classes. The formal box uses bounded integers for containment, and a product of Fin types for its dimension count.

The tree choice for powers of two ν=2^d is subdivision length 2^(d−i)·64νm at parent depth i<d. The factor 64νm dominates unit-grid travel for adjacent sink leaves, at most (1+32m)ν. Keeping grid edges before the product pruning allows the all-source–sink distance upper bound.

## Product and density on pages 20–21 and 29–30

The counting proof charges only the private core edges, each at most once. The project has not assumed that inner tree edges are disjoint. The printed and computed powers of c are tracked separately. Obstacle.density verifies the powers implied by the calculation. The conflicting theorem display remains visible in the statement review.

## Outer graph on pages 8–12

The checked finite range is r ≥ 4 and a ≥ 8r. It contains the growing parameter families needed in the applications. It does not establish a uniform interpretation of the printed theorem for all positive inputs. Intervals keep both endpoints with ceilings on lower bounds and floors on upper bounds. Claim 4.6's literal r/2 is false for even r. The count instead uses the exact size of the alphabet, which is at most r. See ISSUES.md for the witness.

The assignment in Lemma 4.3 uses the four signed families as printed. The graph proof checks the same projection at each step. A forward step gains at most the designated coordinate squared, with equality only on the prescribed vector. A reverse step has nonpositive gain. This also covers the same-axis differences absent from the displayed set on page 11. Scores increase strictly on the prescribed trajectory, ruling out shorter walks as well as equal-length alternatives. The proof of Claim 4.5 treats both parities and the zero start index.

A grid vertex has a side and three integer coordinates. The maximum number of complete pairs is selected with a bounded search and proved maximal without a bound on the competing candidate. The path count uses the three-dimensional start box with first and second coordinates bounded by the floor of a/4. Each arc is stored by its tail and step label. The image into unordered pairs is injective because height increases strictly. For the lower edge bound, encoding a path occurrence by its arc and opposite direction recovers the start and index. The resulting constants in Outer.theorem_4_1 are

    |V| = 2 a³r
    a³r² / 32768 ≤ |E| ≤ 2 a³r²
    a²r⁴ / 4096 ≤ |Π| ≤ a²r⁴.

The proof compares all finite walks, without requiring simplicity of the competitor. Critical paths are simple and distinct as sets of vertices. Edge coverage and overlap are checked on the actual pruned graph.

## Stripes and move costs on pages 15–17 and 22–29

The integral specialization r = 16 c³ h for c,h positive keeps both endpoints of each printed interval. It has h+1 letters per stripe and c(h+1)² matched labels. The nearest gap is at least 7r/(16c). Theorem 6.6 is checked for this family with a ≥ 8r. In the edge count the missing direction can be encoded by its residue modulo the stripe stride. The stripe itself is recoverable from the known direction. The resulting uniform bounds are

    |V| = 2 a³r
    a³r² / (131072 c²) ≤ |E| ≤ a³r² / c²
    a²r⁴ / (262144 c⁵) ≤ |Π| ≤ a²r⁴ / c⁵.

MoveEstimate multiplies differences by D = x²+y². The per-move difference in these units is D times the length minus 2(ψ+L) times the score increment, where L is a matched inner distance. This normalization requires a balanced reference segment. When c ≥ 4 and 8c³L ≤ ψ, the corrected gap suffices for a different-sink lower bound Dψ/(16c²). Backward and zigzag moves have lower bounds Dψ and Dψ/2. Ordinary forward moves may lose at most Dψ/c³. A same-stripe pair has nonnegative total even if the inner walks are longer than L.

Charge proves a finite list bound under the local hypotheses of Claim 7.17. It pairs successive ordinary moves disjointly. At most two losses per costly move, plus two at the initial boundary, are paid. For c ≥ 128 the costly lower bound covers eight times the allowed loss. The proof accounts for lists of length zero and one. The telescoping identity is separate. Rigidity.lean instantiates the estimates with a balanced reference and accounts for the final-copy remainder.

## Bounds before assembly

The finite box is now equivalent to the bounded integer coordinates. Unit paths with taxicab length stay in that box. For the subdivided binary tree, write S = 64νm and ν = 2^d. Every link at child height i has length 2^(i+1)S. The number of vertices before merging is 1 + 2dνS. Each leaf is at distance 2(ν−1)S from the root, with the entire shortest route forced. Any walk between leaves l and l′ has length at least 2S times their index difference in absolute value. Trees.lean checks these facts before attachment.

Product.lean constructs the port table for c = 4m³ and h+1 = ν and proves both incidence injections in Claim 6.8. The same port pair cannot recur in the same copy on different critical visits. This identifies each private core edge by its outer copy and its unordered grid endpoints. The fixed k visits must be internal when applied. The counting theorem uses only their private portions and shows that a budget at most half their total size leaves a path with at least half its visits affected.

Here are the explicit hypotheses and bounds for that calculation. Assume the product hypotheses in SCOPE.md, including d m³ ≤ ν, m f = ν², m² ψ = ν³, 4r(k+1) ≤ a ≤ 8rk and the graph order bound from the inner copies and ψ−1 subdivision interiors per pipe. The checked upper bound is N ≤ 322056 a³ r m ν⁴. There are at least a³ r m² ν⁴ / 2048 private edges in the selected visits. Thus m ≥ 1319141376 C suffices to make the private count at least twice C N. Those scales correspond to the proof's c^(1/3) density. No verification of the conflicting displayed exponents in Theorem 6.9 is claimed.

Clique.lean proves disjointness and cardinalities of the actual turning labels, including the encoding by unordered biclique endpoints. It also gives the contraction inequalities from an outer walk, a positive length for each internal transition and the implication that a length-one transition supplies the corresponding clique edge. Biclique.lean proves the needed hypotheses for the expanded graph. For the emulator scale r = b t², a = 32 t r, ψ = 32 t, the finite inequalities imply that b > 285212672 C suffices for 32 C N < |Π| and N ≤ 2228224 b⁵ t¹⁴. The input order bound counts biclique vertices and subdivision interiors.

## Merged inner graph

The source proves the finite graph properties for ν = 2^d, d ≥ 1, m > 0 and ν² = m f. The upper cardinality bounds additionally use d m³ ≤ ν. The calculation uses integer powers, with no rounding. This is a parameter family for the intended application. It does not give the literal assertion for all independent positive a and c in Lemma 6.7.

Each tree has a tag identifying a side, a band and a row or column. Only its leaves are identified with grid points. Other vertices retain their tags. Edges are undirected, loopless and have endpoints in the finite vertex set. The unit grid steps are retained. For 6.7 and A.1, the explicit bounds checked by Attach.cardinalities and Attach.distance_bounds are

    160000 m³ f² ≤ |V| ≤ 161024 m³ f²
    4 m⁴ f² ≤ |E| ≤ 961024 m⁴ f²
    128 m² f ≤ dist(s,t) ≤ 1956 m² f.

The distance inequalities apply to all distinct roots. The number of blocks is 4 m³, each with ν sources and ν sinks. The critical pairs are exactly the pairs in the same block. The length for each critical pair is twice the tree depth plus f. Each of the f grid edges determines its block, source, sink and step number. This lower bound on private edges suffices for the counting direction. Sharing.lean additionally gives an upper bound on private steps within a full inner traversal.

Attachment.lean proves that any positive-length walk through a tree between two leaves is strictly longer than an available grid path. Its projection theorem removes excursions, with a strict inequality whenever a tree was traversed. The first and last grid hits then force the two roots' tree paths and the entire matched grid segment in the equality case. InnerGraph.lean counts the merged vertices, unordered edges and complete blocks. InnerBounds.lean proves A.10 along the full root walk, a one-step detour bound for any omitted private core edge, and the displayed cardinality and distance bounds.

The page 20 calculation gives vertex exponent −35/3 and density exponent 1/3.

## Verified emulator bound

The finite, fixed-budget lower bound is a theorem in FixedBudget.lean. For every natural linear budget C there is a positive integer K such that for every M one obtains a finite simple undirected graph of order n > M and an integer δ with n ≤ K δ¹⁴. Every noncontracting real-weighted emulator with at most C n undirected edges fails to attain additive error at most δ. Thus the error lower bound has exponent 1/14 with constant K^(−1/14). The order may depend on C.

The graph is presented as a finite set in an ambient label type and a symmetric loopless relation whose endpoints belong to that set. The bicliques use all r labels on each side, even when some are unused. Their injective assignments use the actual step labels. Changing the particular names of the ports is just a permutation. Only turns on critical paths remain. Clique.graph_order uses 4a³r² biclique vertices plus ψ−1 vertices for each outer edge. The earlier auxiliary estimate Clique.order_bound for trimmed alphabets is not used for this count. Clique.true_order handles the full graph.

Weighted.Route records the sum of the costs of all traversals separately from the finite set of used emulator edges. Both orientations of an edge use one cost. Noncontraction means every emulator walk has a graph walk of at most its cost. The upper stretch property means every graph walk has an emulator walk costing at most its length plus the slack. For finite graphs these are the distance inequalities in Definition 1.4, including disconnected pairs. Using the ambient labels places no restriction on ordinary same-vertex emulators. Any extra labels are isolated in the graph and noncontraction prevents their use as shortcuts. Parallel weighted edges are allowed.

The proof expands a single-edge route once for each emulator edge. It chooses a graph walk no longer than that edge's weight. The reversal of the same expansion serves the reverse traversal. Pipe.Log.discount and Pipe.Over.discounted charge the entire set of distinct clique edges even if that expanded walk doubles back inside a subdivision. A separate reduction contracts whole pipes and cancels immediate returns at the same port. Positive inner transitions then prove the two estimates used in the counting lemma. This proves Lemmas 5.3 and 5.4 with their original strict budget thresholds. Lemma 5.3 gives every subdivision to the competing subgraph for free.

For the fixed-budget theorem let b = 285212672 C + 4, t = M+1, r = b t², a = 32 t r and ψ = 32 t. Lean proves the strict one-in-32 budget condition, n > M and n ≤ 2228224 b⁵ t¹⁴. Taking δ = t gives the claimed result. No estimate uniform in C is needed.

## Confirmed quantifiers and spanner transfer

Theorem 1.5 in RealBudget.lean treats arbitrary real C > 0 and real additive error δ. The family and positive K may depend on C. The conclusion is 0 < δ and n < K δ¹⁴. This follows from the natural budget proof by increasing C to an integer and comparing real error against the integral obstruction. Theorem 1.3 has the same order of quantifiers, with target n³ < K δ¹⁷.

Obstacle.lean defines the actual pruned spanner graph, counts its vertices including the interiors of the subdivisions, and constructs the reference walks. PrivateProduct.lean proves injectivity for the unordered private core edges in the product and counts the excess when the outer crossings stay fixed. Transfer.lean shows that under the stated parameter inequalities a budget of Cn leaves at least half of one reference path's k internal copies missing a core edge. The comparison allows every subdivision for free. The transfer uses the explicit hypothesis Rigid, subsequently proved in Rigidity.lean.

## Both fixed-budget theorems

The remaining hypothesis of the spanner transfer is discharged by Obstacle.rigidity. Theorem 1.3 in Spanner.lean gives, for each real C > 0, a constant K > 0 and graphs of arbitrarily large finite orders n such that every spanner on at most Cn edges with real error δ satisfies δ > 0 and n³ < K δ¹⁷. The constant in Ω(n^(3/17)) is therefore K^(−1/17). Theorem 7.20 asks only for sufficiently large C. The proof works for every positive fixed budget.

A competing spanner is specified by a finite set of unordered edges. Only edges in the original graph can be traversed. Its upper bound must hold for every original walk, so applying it to any chosen reference walk is legitimate even before proving that walk shortest. A walk of length zero exists at every label. Unused ambient labels contribute only that trivial inequality. The obstruction uses a positive-length reference walk in the finite vertex set.

## How the walk comparison works on pages 21–29

The reference segment starts at the incoming source in copy 1 and ends at the incoming source in copy k+1, with k even. Every path survives for at least k+1 crossings. This choice handles the parity problem in the printed unit-length calculation. Each reference segment has cost k(ψ+L), where L is the common matched root length. Private edges are counted only in these k internal copies. The transfer never requires a missing end subdivision to entail a detour by itself.

Competing walks are reduced to whole pipe crossings and inner segments, including the final inner tail. Backward crossings are charged individually. A crossing is costly when it fails to arrive at a source of the designated block. This includes each backward crossing and all forward crossings to a different block. A forward crossing reaching the block from an incorrect starting port can have a loss, but must be preceded by a costly crossing unless it starts the walk. The first port is already correct. Consecutive crossings with both ports correct pay at least L inside their copies and have alternating axes, so their combined excess is nonnegative.

The score of a vertex (u,v,w) is 2xu+2yv−w for the designated steps x,y. Write D = x²+y² and X for the score increase. Multiply the excess D·length−2(ψ+L)X by 16c³. Each costly crossing contributes at least cDψ and no loss exceeds 16Dψ. The charging proof covers odd unpaired runs at both boundaries. With c ≥ 128 a single costly crossing forces total scaled excess at least cDψ/2. Telescoping and the nonnegative terminal tail make this impossible for slack b with 32c²b < ψ. Every crossing must therefore start and finish in the block, with inner length at least L. Since b < ψ the number of crossings is at most k, and outer uniqueness forces the whole reference sequence. The marked reduction in Marked.lean and Original.lean also handles the original walk. A specified whole crossing survives or a cancellation saves at least 2ψ. In the latter case the reduced walk already costs at least the reference length.

## Integer schedule on pages 29–30

Choose a positive integer B strictly above the budget. Choose m = 2^s with even s = 1319141376 B + 128 and put c = 4m³. Take T = 2^u with u arbitrarily large, at least 7s+4 and large enough that T ≥ 2056 c m². Lean checks

    d = 7s + 4 + u,    ν = m c² T = 2^d,    f = m c⁴ T²
    h = ν − 1,    r = 16 c³ h,    ψ = m c⁶ T³
    k = m c⁴ T³,    a = 8 r k,    b = T³.

These choices ensure ν² = mf, d m³ ≤ ν, 8c³ L ≤ ψ, k even, 2b < k and 32c²b < ψ. The finite graph has order between T and 322056 · 128³ · 16 · m¹² · c⁴⁰ · T¹⁷. The budget misses a private edge in at least half of the k visits of some segment. The resulting lower bound on real error exceeds b. No upper bound on graph density or disjointness of tree edges is used. The very large constants serve only to witness existence.

The proof does not claim the conflicting powers in the printed Theorem 6.9 or the unrestricted small-parameter forms of all intermediate statements. REVIEW.md identifies the exact scope of the supporting claims.
