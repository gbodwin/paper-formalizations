# Source-to-proof ledger · arXiv 1505.05599v4

The line numbers refer to the pinned 1,839-line extraction, SHA-256 6d11a0bad78d249d3cbc98cc2fdb5873323877e992c3f83229fced7282c86da7. This identifies the text extraction only. The linked paper is [arXiv 1505.05599v4](https://arxiv.org/pdf/1505.05599v4). The references below use file names and declaration names. Graphs are finite, simple, undirected and unweighted. Demands are ordered. An all-pairs scheme requires mutual reachability. Distance statements use infinite distances on disconnected graphs where applicable.

## Definitions 1–2 and the deletion argument · 47–62, 108–112, 193–216
Preserver distances and additive spanners are represented by exact equality on the requested pairs and by the extended-distance inequality in Spans. The SchemeIff.lean paths_iff characterization requires a shortest path on reachable demands. On connected inputs scheme_iff characterizes containment of an overlay. Inside, Rooted and SourceExtension give the consistent suboverlay and rooted BFS statements, including extension of the source paths. The executable sweep in Better/Delete proves exactness and irreducibility. Program, Matrix, ExactReads and Runtime cover polynomial operations in the specified graph representation. No timing assumptions enter the present proofs.

## Definitions 3–4 and Theorem 5 · 210–230
Schemes and ConsistentRoutes check the shared subpath rule. ProductLaw proves that independent continuous perturbations almost surely choose consistent geodesics on every connected graph over a fixed finite vertex set simultaneously. RandomRule covers reachable pairs in a fixed graph. The CE06 bound of Theorem 5 is cited externally.

## Theorems 1 and 6 · 76–81, 231–291
Better/Lower.lean theorem_six gives witnesses for every n = 4^j with j ≥ 1 and every 0 ≤ p ≤ n². lower_rate converts the pointwise integer estimate to at least min(n + √n p, n√p)/16 overlay edges. lower_real packages arbitrarily large sizes. The construction uses the original graph for the all-pairs scheme after trimming demands. LinePartition and Trim verify the edge count using one more layer than transitions.

## Definition 5 and Lemma 7 · 292–363
Branch.event_iff checks distinct demands and both relative complements. Branch.lemma_seven proves the cited edge estimate as well. Orientation checks sensitivity to demand reversal. Events here are ordered pairs of distinct incoming arcs. Divide by two to count unordered events. Assigning one orientation per undirected edge in the proof of Lemma 7 may count only some events.

## Lemma 8 · 364–420
The existential conclusion is verified by ClusterDiameter.lean lemma_eight, with unreachable demands allowed and bound 3(n + √(npσd)). Fork.obstruction refutes the step that any scheme minimizing unordered edges has O(pσd) total Definition 5 events. It leaves the existential conclusion intact. Minimum.essential and Minimum.force_orientation verify the valid undirected forcing step. Branch.forced_collisions bounds all forced orientations. Branch.retie and optimal_edges recover the full event argument for every minimum overlay by thinning directed support and changing demand routes while preserving the exact same edge set. Label.splice uses the later head vⱼ, correcting the index switch in lines 393–397.

## Lemma 9 and Theorems 2 and 10 · 82–88, 423–527
Better.average_neighbors in Neighborhood.lean proves the high-degree neighbor estimate. Better/Upper.lean theorem_two and upper_real in Better/RealBounds.lean bound the size by 36(n^(2/3)p^(2/3) + np^(1/3)). The literal free-k batch requirement can fail on a clique of size k+2 when k ≥ 4. overlay_batch in BatchRepair.lean proves the corrected fixed-scheme step with average degree above 8k and exactly k² actual demands. The earlier checked iteration uses directed subgraphs. The following argument verifies the fixed-table undirected iteration as detailed below.

## Greedy deletion and batching · 193–207, 364–397, 429–520
Better.Greedy.execute and size certify the deletion algorithm in every order for the original Lemma 8 parameters on all graphs. Final.witness handles source distances in the original graph, even when the final graph disconnects. Tracks, Neighbors and Hits retain one table through the whole iteration, including unreachable pairs and arbitrary ties. Batch.bought applies deletion on the original graph to actual splits. Scheduled uses average degree above 8k to guarantee progress, while Run also covers successful batches above k. Better.Greedy.ten gives the original asymptotic size with constant 18, using the least positive integer satisfying k³ ≥ p and nk³ ≥ p². Better.Greedy.matrix verifies existence of an assembly using the executable deletion routine with at most 4Lpn² adjacency reads and exactly r(n² + 4L) cell writes across r rounds for an input list of length L. The schedule is relational. The printed free-k step still needs the constant correction. The separate Section 3.3 weighted sweep is unchanged.

Theorem 10 fixes no running time for batch selection. Lines 194–207 give the polynomial algorithm separately. For L input edges and p demands it makes L deletion trials and at most 2Lp breadth-first searches, each admitting an O(n²) adjacency-matrix implementation. The bound follows by scanning n possible neighbors once per reached vertex. Matrix.implementation and ExactReads count the adjacency operations. This reasoning does not assign a machine cost to all Lean library operations.

Changing the average-degree cutoff from k to 8k raises the bound on the residual edge count from nk/2 to 4nk. Every active round still removes k² actual demands, so the number of rounds is at most p/k². The per-round cost is still O(n + √(nk³)) edges. Both versions therefore have the same expression O(nk + np/k² + p√(n/k)) when they finish. The corrected one always has a legal schedule. Neither theorem statement includes a cutoff, a guarantee for a particular order of batch selection, or a running-time target. The parameter balance used later in §3.4 is unchanged.

## Necessity of the additive n term · 521–525
[LongPath.lean](LongPath.lean) proves Better.LongPath.sharp for every path on ℓ+1 vertices, with one endpoint demand. Every exact preserver contains all ℓ edges. Every scheme has zero Definition 5 events and uses exactly ℓ edges on that demand. This shows why the linear term of Lemma 7 cannot be dropped. It gives no obstruction to the conjectured bound with a linear term.

## Conjectures 3 and 11 · 89–93, 528–535
The uniform bound O(n^(2/3)p^(2/3) + n) remains conjectural. PreserverConjecture is an explicit input to the conditional sweep. Its cube conversion uses a uniform constant. The unconditional numerical proof does not require it.

## Theorems 4 and 12 · 139–149, 538–550
WideRate.lean combined_real and Coefficient.lean unit_error give an alternative unconditional proof throughout 1 ≤ E ≤ n^(1/3), including both printed unconditional regimes. For each ε > 0 one edge constant gives Oε(nE) edges with common natural additive error at most n^(3/7+ε)/E^(9/7). The multiplier is one. beta_zero covers the linear-size specialization. The conditional algorithm below follows a separate construction.

## Lemmas 13–14 · 570–735
Potential, Selection, ExactRadii and BalancedConflict use the real starting β and the first successful growth test. The output radius is floored once. At balanced β = 4/3, possible for every n ≥ 3, literal doubling cannot give the required integer at any stage. Both balls agree exactly if each selected doubled potential is integral. Coverage and doubled volume survive the repair. RealGrowth repairs the preceding-volume inference by using current volume. The classification permits either qualifying label and any qualifying layer.

## Theorem 15 and Lemma 16 · 736–823
Theorem 15 is attributed to BW16. DenseLocal and SharpInner supply the needed local guarantee with d²E ≤ 16m for an m-vertex cluster, using the independent unconditional spanner result at fixed slack and a dense-graph tree construction. This changes the proof order. For every allocation, LiteralInit constructs an implementing initialization before the query list. Boundary costs use the explicit conjecture.

## Lemmas 17–19 · 824–1001
Excursion and Segments supply the avoiding geodesic and ordered maximal pieces, covering every missing edge and charging distinct large centers. Correctness.lemma_nineteen repairs the endpoint step using a last good prefix and a corresponding suffix. Eligible proves that one visit per distinct reachable unordered pair of non-bottlenecked endpoints suffices. Quantifiers over executions use the specified tracks and the chosen implementing initialization.

## Lemmas 20–23 · 1002–1215
RealEnds verifies whole-piece minimal ends at quota β^(5/3)E, disjointness for purchased paths, sufficient union sizes, service and the fresh-side property. EventCounts bounds actual charges including repetitions. The auxiliary reserve in LiteralScales supplies the quota while retaining the strict real price comparison. Volume, Sides, Gain and PrintedGain give the underlying multiplicity and score estimates.

## Lemma 24 and balance · 1216–1345
LiteralSweep and ReserveCost give at most 2K 4^a n + 8K 4^a n^(5/3)/(β^(14/9)E) replacement edges. LiteralBalance.balanced_literal sets β = n^(3/7)/E^(9/7) and slack η = ε/26. Under the explicit conjecture the resulting sweep gives Oε(nE) total edges and additive error ≤ 129β n^ε for sufficiently large n. This statement allows all legal center ties and classifications, then chooses an initialization, then covers every counted execution visiting the eligible pairs.

## Section 3.4 · 1346–1752
The single-term numerical formula follows from its specified uniform preserver premise for 3b−a+1 > 0 by Better.Balls.single_positive in General.lean. For a > 1 the proof uses comparison with the independent unconditional bound. Rectangle and Necessary establish required exponent inequalities. The zero denominator is undefined. Better.Balls.unqualified_formula_fails in Denominator.lean checks a counterexample at (a,b) = (5,1). The concrete applications have positive denominator. The mixed preserver bound is handled separately. This ledger covers the mathematical statements and documented corrections without asserting that every intermediate line of the printed derivations is valid.
