# Statement map for arXiv 2102.11360v1

Greg Bodwin, Michael Dinitz and Caleb Robelle. [Pinned paper](https://arxiv.org/pdf/2102.11360v1). Line numbers in source.json refer to the PDF reader's extraction. The v1 page stamp reads 22 Feb 2021, the title page is dated February 24. No other edition used.

See the [author correction crosswalk](Author.md) for the complete split proof, direct expectation, polygon equivalence and approved fault domain.

| Lines | Claim | Obligation or provenance |
|---|---|---|
|58–63 | Definition 1 | Nonnegative weighted undirected subgraph on the original vertices. For each subset of at most f input edges and each ordered vertex pair, preserve distance within factor t, including infinity. VFT variant is background. |
|82–85 | Theorem 1.1 | Prior work [6], polynomial EFT/VFT, stretch 2k−1, size O(f^(1−1/k)n^(1+1/k)). Unused. |
|156–158 | Theorem 1.2 | Prior work [5], VFT lower bound conditional on girth conjecture. Unused. |
|163–178 | Theorem 1.3 | Prior work [5] plus regular graph observation, conditional EFT bound. The dense general claim is a benchmark. The linear term is proved directly in Regular.lean for f ≤ N and N ≥ 2. |
|187–200 | Theorem 1.4 | All n,f,k positive. Construct EFT by Algorithm 1. Target m ≤ C k f n or m^k ≤ (C k²)^k f^⌊k/2⌋ n^(k+1). |
|221–226 | Conjecture 1.5 | Open question, not a theorem. Needs range restriction on f. |
|243–256 | Theorem 1.6 | Algorithm 2, same EFT conclusion. Substitute (2k−1)f for f in 4.1. Also need polynomial cost. |
|279–285 | Greedy overview | Graph.same_scan proves equivalence to Algorithm 1. Graph.triangle_survives proves the girth-three example. |
|329–333,369–402 | Auxiliary structural result | Structural.implication proves the odd-k reduction. Structural.seven uses the proved lower bound, with the proposed upper bound hypothetical. Structural.via_moore and Structural.vertex_implication spell out the other conditional arguments. |
|310–316,338–346 | Definitions 2,3 | Pairs of distinct edges blocking every cycle of length ≤ t. Strong version requires one member to be the unique last edge. |
|397–399 | Theorem 2.1 | k=7. The reference to 1.3 includes fN. For f = Ω(N^(1/11)) the approved range is 1 ≤ f ≤ N. The uniform extension holds exactly through f = O(N). |
|888–895 | Theorem B.1 | Infinite family for k=7. Only Ω(f^(3/7) N^(8/7)) is asserted. Within the same growth regime this holds uniformly exactly through f = O(N²). |
|410–422,1043–1056 | Algorithm 1, Lemmas 3.1 and C.1 | Greedy nondecreasing order. Add iff a ≤ f edge deletion gives distance strictly above t w(e). Prove stretch and ≤ f m strong blocks. |
|429–454,1057–1072 | Algorithm 2, Lemmas 3.2 and C.2 | Ordered scan with unweighted hop cut approximation. YES certifies cut size ≤ tf, NO excludes every cut size ≤ f. |
|457–473 | Theorem 4.1 | For every graph with a strong 2k-blocking set of size ≤ fm, same size bound as 1.4. |
|476–483 | Definitions 4,5 | Even-position peaks including last edge if even. Blocked iff both members occur anywhere. |
|487–509 | Reductions | Remove high block incidence edges. Sparse regime paid by additive term. Equitable splitting preserves the strong witness by projection. The alternative proof omits splitting. Total order breaks ties. |
|515–529 | Lemma 4.2 | ≥ kn edges gives an edge-simple alternating length k walk, n>0. |
|531–538 | Lemma 4.3 | ≥ 2kn edges gives ≥ kn such walks. |
|542–613 | Lemma 4.4 | With d ≥ 32fk, ≥ n (c d/k)^k unblocked simple alternating paths. |
|617–637 | Lemma 4.5 | For fixed endpoints, ≤ kf+1 possible maxima across positive lengths ≤ k after incidence reduction. |
|638–748 | Lemma 4.6 | For each j ≤ k and fixed endpoints, at most (C k² f)^⌊j/2⌋ unblocked simple alternating paths. |
|749–end §4 | Combination | Sum over n² ordered pairs, combine upper and lower counts and cancel. |
|924–931 | Theorem B.2 | Cited as [25], proved here with the repair. Infinitely many n with Θ(n^(10/11)) lines on n points, degrees Θ(n^(1/11)), line sizes Θ(n^(2/11)), no *distinct-line* polygons of sizes 2 through 7. |
|935–946 | Corollary B.3 | Incidence graph bipartite, girth ≥16 and Θ(n^(12/11)) edges. |
|947–1027 | Blow-up | Multiplicities a,b with ab ≤ f+1 and b ≍ n^(1/11)a. Count vertices and edges and round. |
|1028–1041 | Lemma B.4 | Delete all sibling copies. A ≤14-hop bypass projects to a forbidden bypass in the incidence graph. Hence every copy is forced even at stretch 14. |

## Declaration index

Unless qualified otherwise these names are in PartialEFT.Graph. Lean uses natural powers and integer division. All graph statements range over finite vertex and edge types where cardinalities are needed. The ambient edge type contains at most one label per unordered pair. D is the actual input edge set.

| Statement | Formal declaration and scope |
|---|---|
| Definition 1 | Link, Walk, InGraph, cost, dist, EFT, scale. The nonnegative reals embed in the extended nonnegative reals used throughout. Every fault subset of D is quantified before the endpoints. |
| Definitions 2–3 | PartialEFT.Blocking, Strong, PartialEFT.blocking, Strong.detour. Distinct pairs are stored in decreasing order. |
| Definitions 4–5 | Alt, Free, Good and Good.simple. The empty path is permitted in the recursion. |
| Algorithms 1 and 2 | greedy, scan_spec, greedy_spec, test₁, test₂, cutTest_spec. The executable instance uses choices, table, search, decideCut, timedScan, run. The two modified scans may make different legal path selections. |
| Lemmas 3.1, C.1 | exact_spec, correctness, lemma31. Each retained edge contributes at most f pairs. |
| Lemmas 3.2, C.2 | modified_spec, lemma32, decideCut_spec, theorem16. Each retained edge contributes at most (2k−1)f pairs. |
| §4.1 | prune_both, degree_normalization, Projects.subcycle, Projects.strong, weightOrder, sorted. The alternative prune uses only incoming participation. |
| Lemmas 4.2–4.3 | trim, Alt.snoc, lemma42, lemma43_bound and lemma43. Positive n and k. |
| Lemma 4.4 | three_mean, alpha_bound, two_mean, sampled_strong, Good.simple and lemma44_direct give the approved direct estimate. The alternative uses fibers, mass, sample_bound, expectation, sampling_arithmetic and lemma44. For q ≥ 2f and 4knq ≤ m every covering family contains at least knq^k members. |
| Lemma 4.5 | Candidate, Peak.parts, lemma45. Arbitrary unblocked trails of length ≤ k with a maximum, without alternation. |
| Lemma 4.6 | Peak.odd, Good.parts, tiny, lemma46 and global. Covers of cardinality ≤ ((kf+1)·2k)^⌊j/2⌋ for every j ≤ k. |
| Theorem 4.1 | theorem41_split uses direct_combine and split_arithmetic with an absolute factor 8 in the size parameter. The alternative uses combine, arithmetic, theorem41 and Size. If m exceeds 32knf, then m^k ≤ (48k²)^k n^(k+1) f^⌊k/2⌋. |
| Theorem 1.4 | both_split and the alternative theorem14 and main, including construction of a weight-compatible order. |
| Theorem 1.6 | both_split, theorem16_size, theorem16, polynomial, PartialEFT.algorithm. Same Size with f replaced by (2k−1)f. The list realization also includes sorting, all recursive list work, bounded callbacks and a final degree-six bound. See Review.md for the cost model. |
| Theorem B.2 | PartialEFT.Incidence.ReeTits and Data retain the directions needed for the spanner result. B2 and Octagon are the point-count premise. Window clears the eleventh roots in its bounds. chooseScale, window_scale, normalize and fromB2 derive FullData and the weaker ReeTits input. Incidence.theoremB2 proves B2 8 and Suzuki.Return.ree_tits supplies ReeTits 8 directly. |
| Corollary B.3 | PartialEFT.Incidence.graph, parity, corollaryB3_girth, corollaryB3. The additional fullB3 proves both edge count directions and the side sizes from FullData. polygon_iff checks the converse. copied_counts proves both directions after copying. |
| Lemma B.4 | PartialEFT.Incidence.lift, project, siblings, sibling_size, lemmaB4 and forced. The conclusion applies to all stretches ≤ 14. |
| Theorems B.1, 2.1 | PartialEFT.Incidence.rounded, theoremB1, theorem21 and Lower. PartialEFT.isolate and linear_term supply the fn term for 2 ≤ N and f ≤ N. PartialEFT.Incidence.selectExact and joint21 give a single graph at the same final size. fixedCopies, smaller, crossing and prescribed add preassigned monotone budgets under eventual growth and cap hypotheses. See lower21 and budget21 for conclusions with the geometry supplied. |
| Witnesses | PartialEFT.literal_fails, repeated_deletion and dependent. |

Theorems 1.1–1.3 are cited context in v1. Their general claims are neither imported nor re-proved. Theorems 1.4, 1.6 and 4.1 do not accept prior spanner or counting results as arguments. The [final ledger](Ledger.md) covers the conditional structural argument, equivalence of the two greedy tests and unnumbered claims. The survey table, open conjecture, figures and historical statements are context.

## Executable and parameter refinements

| Location | What is checked |
|---|---|
| Meter.lean | first, collect, reverse, size, contains, ins, sort, remove. Equations for results and bounds on clause counts, including deduplication. |
| Layer.lean | lookup, cross, best, build, hop. Table construction equals the finite-set search on sorted lists. The cost includes row scans and the final lookup. |
| Driver.lean | cut, loop, execute. Deletion, repeated searches, insertion, reversal, sorting and both loops. execute_value identifies the actual sorted edge list with the finite-set output. execute_cost bounds its own work component. |
| Costed.lean | degree_six, costed, costed_all, weighted and costed_nat. Either a compatible comparator or weight order is provided. Natural weights have executable comparisons. |
| Exponents.lean | printed₁, printed₂, both. For each output, the sparse alternative is explicit, and the dense alternative uses f^(k−k%2) in the power 2k. All parameters are positive. |
| Normalize.lean | B2 C means unbounded point counts with one fixed comparison factor C and distinct-line polygons excluded. Given C > 0, fromB2 supplies ReeTits (C·(2C)^11) to theorem21, joint21 or prescribed. |
| Budget.lean | Given ReeTits c, positive C, monotone F and N ≤ (C F(N))^11 with F(N) ≤ N beyond a threshold, prescribed yields arbitrarily large N with both bounds at exactly F(N). The constant in the dense power inequality is 4³(2c(2C)^11)⁸. |

For complete Lean signatures see [verification/Statements.log](verification/Statements.log). The [repair register](Repairs.md) separates proof changes, conventions and scope qualifications.

The [machine-readable crosswalk](verification/crosswalk.json) links 54 groups of statements and definitions to 386 Lean source locations. Regenerate it with verification/crosswalk.py.

## Auxiliary algebra for B.2

[Algebra.md](Algebra.md) traces the additional steps inspired by the geometry literature. The five auxiliary entries in the index refer to B.2 as motivation. The coordinate identities and the orbit formulation are additional work beyond the statements in v1.

| Declaration | Verified scope |
|---|---|
| binary_card, twist, twist_inv | Field, automorphism and inverse at every required order. |
| norm_zero, skew, no_third, decode, pair_unique | Exact equations, unique normalized solution and secant exclusion. |
| sound, every_ray, orbit_eq | Equality between the four-coordinate orbit and all nonzero solutions. |
| complete_line, incident, standard, Chart.apex_degree, Chart.generator_degree | Local projective lines, cone incidence and the closed neighborhood degrees. |
| flags_order, from_orbits | Conditional implication from a closed chart and one global labeling per orbit. The final proof follows a direct route through Wilson.Data. |

## Global distance calculation for B.2

The four further entries in the crosswalk point to [Filtration.md](Filtration.md). They concern the cited geometry beyond the paper's own argument. The new proof derives the old labeling hypothesis from conditions on an action.

| Declaration | Verified scope |
|---|---|
| Apartment.neighbors, cover, descend | All orbit vertices lie in the indicated classes. The predecessor is unique at every positive level below eight. |
| Apartment.gradingAt, girth, certified | Transport the labeling to all roots. Recover LocalOrder with a closed Chart. |
| root_table, mirror_table, reflTrack, positiveTrack | The indicated sparse generator actions preserve or transport the coordinate filtration. |
| height_move, base_height, Data.track, Data.rank | The formula gives levels zero through eight on the path representatives and is constant under the preserving subgroup. |
| Data.apartment, Data.girth | A generated action with two stabilizer factorizations and sparse involutions satisfies the global grading and girth rules. |
| Lifts.point, Lifts.pencil, Lifts.factor, from_lifts | A closed chart with the specified generator lifts supplies the factorizations and hence the required geometry. The matrix proof supplies Data and the two degrees directly. |

## Geometry refinements

[Geometry.md](Geometry.md) gives the external references and the distinction between the hypotheses.

| Declaration | Verified scope |
|---|---|
| Layers, Layers.grading, rooted_girth | Local unique descent rules imply no short bypass. |
| Regular.edges, down, next_level, Layers.lines | Count edges between successive levels, including the special first layer. |
| LocalOrder, order_counts, order_data, Geometry.ree | Exact cardinalities and the constant 8 at scale q. Suzuki.Return.family provides the input at every q = 2 · 4ⁱ. |
| Graph.pad_dist, Graph.pad_eft | Distance and fault preservation when adding isolated vertices. |
| Witness, quartic | Both lower terms at every exact order 2 ≤ N ≤ f⁴ with f ≤ N, using just the rectangle construction. |
| pickScale, size_bracket, atScale, exact_order | Both lower terms for every N ≥ 2²⁹, 2 ≤ f ≤ N, N ≤ (Cf)¹¹, using the chosen octagon or the actual family. The stronger scale availability goes beyond B.2 as printed. |

## Closing the orbit and proving existence

[Return.md](Return.md) describes the auxiliary proof. The geometry names below lie in PartialEFT.Suzuki.Return. The last three lie in PartialEFT.Incidence.

| Declaration | Verified scope |
|---|---|
| same, pull_row, diag_row | Soundness of the characteristic-two mask test, binary substitutions and the twisted weight calculation. |
| book, verified, seed, preserve | The finite certificate holds and propagates from both seed pairs along every word. |
| six_support, five_support, equations, return_word, stabilizer | Return of the first column to the initial one-space forces exactly the twisted ray condition on the second column modulo the first. |
| no_extra, all_planes, binary_closed, binary_regular | The diagonal flag orbit has precisely the indicated pencil, of size q²+1. |
| generators, right_factor, left_factor, actionData | Both stabilizer factorizations hold for the matrices, supplying the global grading. |
| left_regular, octagon, family, ree_tits | The opposite degree is q+1. LocalOrder holds at every field size in the family, giving ReeTits 8. |
| exact_lower | Exact-order witness on N vertices with the thresholds above. |
| theoremB2, lower21, budget21 | Corrected B.2 at unbounded point counts and the joint and monotone-budget statements without an external premise. |

## Exact lower-bound ranges

[Scope.md](Scope.md) explains the parameter correction at v1 lines 397–399 and 888–895. All entries below are in PartialEFT.Incidence in [Sharp.lean](PartialEFT/Sharp.lean).

| Declaration | Verified scope |
|---|---|
| Achieves, sizeFactor | Exact order and spanner-size predicate, explicit coefficient depending only on the lower-growth constant. |
| small_order, all_orders | Extend the combined witness to N ≥ 2, f ≥ 1, f ≤ N and N ≤ (Cf)¹¹. |
| saturated | At arbitrary f in this growth regime cap the first budget at N² and the second at N. Both bounds use one graph. |
| capacity, dense_limit, linear_limit | The full graph is an eligible spanner. Its edge bound forces the two upper limits on f. |
| compare_min, transfer, uncapped_dense | Remove caps under a fixed upper multiple and weaken a numerical requirement on the same witness. |
| sharpB1, sharp21 | Necessary and sufficient growth limits over any specified relation of final orders and budgets. For an infinite family choose unbounded orders. |
