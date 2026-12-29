# On the Structure of Unique Shortest Paths in Graphs

Lean verification and source review of [arXiv 1804.09745v3](https://arxiv.org/abs/1804.09745v3).
This checkpoint targets the finite setting and covers the directed and undirected flow and reduced-system characterizations, the LP feasibility reduction and both forbidden-system arguments for finite polygon incidence data. It now includes surface realization and both obstruction arguments for the geometric presentations specified below.

From the repository root with its pinned toolchain and mathlib dependencies available, run

```sh
lake build UniqueShortestPaths
bash "On the Structure of Unique Shortest Paths in Graphs/check.sh"
```

The second command builds the target, audits each imported declaration defined in this library against the standard Lean axiom list and replays the modules with leanchecker. On a new checkout, fetch the pinned mathlib cache first. Default targets for other papers are unchanged.

## Formal scope

The public declaration `UniqueShortestPaths.theorem_3_5` quantifies over finite V and I and a family P of nonempty paths indexed by I. The paths are simple and I has cardinality at least two. An enumeration of a finite path set is an instance. It requires no consistency, prior graph, sign restriction on the real weights or assumption of split-free flows. `Strong` quantifies over loopless directed graphs, allows all proper walks as competitors and compares costs strictly. Loops can be dropped from a witness for simple paths. `Rigid` compares ordered real nonnegative loads, preserving first boundaries individually and total arc use exactly. `Rival.support` proves containment in the graph of used arcs. A singleton contributes zero arc flow. The demand is a parameter, so no value is extracted from a circulation.

Greg confirmed that both V and Π are finite throughout v3. See the [claim register](CROSSWALK.md) for all 44 numbered items and 143 supporting entries, and the [review](REVIEW.md) for corrected proofs, counterexamples and scope. InfiniteScope records an out-of-scope diagnostic kept for continuity. The paper remains unchanged.

## Statement register

| v3 | Scope | Entry point |
|---|---|---|
| 1.5 | Checked for Figure 2 on six nodes by switching all four middle vertices | figure_two |
| 2.1 | Checked on the used-arc graph | positive_witness |
| 2.2–2.5 | Directed boundary definitions, finite real combinations and cost identity | boundary_squared, Path.cost_boundary |
| 3.1–3.4 | Nonnegative real demands and indexed rival flows, arbitrary nonnegative path weights | IsFlow, Rival, weightedMultiflow_formula, weightedMultiflow_isFlow, weightedMultiflow_unit |
| 3.5 | Checked in both directions and via the comparison matrix | theorem_3_5, via_alternative |
| 3.6 | Finite real row and column sets, by mathlib separation | gordan |
| 3.7 | Any finite family, loopless comparison rows | complete_graph, feasible_simple, lemma_3_7 |
| 3.8 | Positive path and cycle extraction, including equal endpoints | decompose, Decomp.boundary_sum |
| 3.9 | From a rival to a nonzero nonnegative kernel vector | not_rigid_certificate |
| 3.10 | Graph-hosted words without adjacent repeats and at least two commodities, including nonsimple words | lemma_3_10, hosted_not_rigid, certificate_not_rigid |
| 1.4 | Common ambient ground set. Deleted vertices remain isolated | theorem_1_4, u_inherit |
| 2.6 | Both directions for simple consistent finite systems | Reduction.short_iff, Reduction.discard_short |
| 2.7 | Existence for nonnegative real weights and the equivalence for simple consistent unweighted systems | fact_2_7_weights, fact_2_7_unweighted, reducedOn_univ |
| 1.6–1.7 | Finite circular readings and induced directions from the geometric data below | Surface.cycle_reading, Surface.Seam.opposite, Surface.round_sign, Surface.Decomposition.extract |
| Remark after 3.5, p. 20 | Exact rational rival exists whenever a real rival differs from the unit prescribed flows | rational_rival |
| 3.11 | Checked including preprocessing and a single 0/1 objective. Appa [1] is unnecessary | LP.dimensions, LP.preprocess_correct, LP.attained, LP.corollary_3_11 |
| 3.12 | Checked for reduced families of ≥2 paths including copies and arbitrary reduced real-weighted rivals, including simple cycles | theorem_3_12, multipath_3_12, group_copies, alternative_reduced |
| 1.6–1.8, 1.10 | Checked with local chart compatibility. Boundary order and signs are derived | geometry_1_8, geometry_1_10, CWCells.toDecomposition |
| 1.15, §4.3 | New proof of the undirected versions of 3.5 and 3.12 and the two-orientation criterion | undirected_3_5, undirected_3_12, corollary_1_15, orient_independent |
| 1.12–1.13 | Checked with independent face directions, including nonorientable inputs. Connected orientable witness for the converse | geometry_1_13, undirected_cells |
| 4.1, 4.4 | Checked for simple consistent targets, including general vertex filtering | ShadowSafe, Shadow.projected, lemma_4_4 |
| 1.17, 4.8 | False as stated. See six-vertex example below | Examples.printed_shift_counterexample |
| 4.7, corrected 1.17 and 4.8 | Both systems acyclic, independent orders. Approved statement change | Acyclic, Shifts, corrected_1_17_4_8 |
| 4.2 | Maximal vertex count with fixed endpoint pairing. No parallel ordered ordinary sides and shadow safety | lemma_4_2 |
| 4.3 | Approved alternative construction. The prescribed fixed-matching split fails in a checked example | simple_replacement, simple_obstruction |
| 4.5–4.6 | Both directed and undirected equivalences, with minimality under path and vertex deletion | lemma_4_5, directed_4_6_minimal, undirected_4_5, undirected_4_6_minimal |
| 1.14 | Positive weights for all arcs of a complete loopless host, via the authorized algebraic proof | corollary_1_14 |
| Unnumbered assertion, pp. 7–8 | Only the colorful image is forbidden. Boundary may be empty. Both implications, using the positive-weight proof of 1.14 | Surface.Bordered.extract, bordered_criterion, positive_bordered, bordered_iff_closed |
| 1.16 | Checked for the six paths of Figure 8 in all 64 orientations | FigureEight.corollary_1_16 |

## Reading and decisions

* Printed p.16, immediately before Lemma 3.7, “Let χ be the set of simple cycles over V.” Read “Let χ be the set of simple cycles in the complete directed graph (V, P₂[V]).” The proof itself uses this graph. The sequence (a,a) allowed by the general cycle definition on pp.10–11 would otherwise give a zero row by Definition 2.2. See diagonal_cycle and zero_row_infeasible.
* Printed pp. 16 and 18, Lemma 3.10. Greg clarified that “hosted by a graph” excludes adjacent repeated vertices. Longer cycles are allowed. If consecutive repeats from §2.1 are admitted, the opening assertion about all nonsimple systems fails. On {aab, cd}, Definition 2.2 ignores aa. The competitor ab gives a zero comparison row. Only the two disjoint arcs ab and cd carry mass and conservation fixes their commodities, so the flow is rigid. This diagnostic was checked by hand. Theorem 3.5 assumes simplicity. Under the clarified convention, Path.removable finds a nonzero circulation bounded by the offending word's flow. Transferring it to any other commodity gives a different feasible multiflow.
* Printed p.27, §4.3. Identifying opposite arcs is incompatible with the oriented first boundary in Definition 2.3 on p.12. See no_undirected_incidence. The author authorized a new proof of the transfer, described below. Theorem 1.13 is checked under the conventions below.

The direct proof uses the extra-lap and decomposition cost arguments. The second proof follows the paper's chain via Lemmas 3.6, 3.7, 3.9 and 3.10. Normalizing by total coefficient mass is a valid simultaneous scaling in Lemma 3.10. All top-level mathematical declarations are in namespace UniqueShortestPaths.


## Facts 2.6 and 2.7

On printed pp. 13–14 the paper removes short paths and reduces weighted systems. The proof of Fact 2.6 restores one short path using flow rigidity. PrintedTests.gap_test refutes the suggested bound on the price perturbation. SkipAudit.counterexample refutes preservation under unrestricted skip merges. Descent.infinite_run exhibits an infinite legal real run, and RationalSteps.terminates bounds the run for integral copies after rational scaling. Repeated application preserves strong metrizability after discarding all short paths. For a simple consistent system, the remaining paths are already skip-free. ReducedOn S W records the vertices in the positive support as S, keeping the same ambient coordinates for boundary equality and strong metrizability. With S equal to the full vertex set it agrees with Reduced.

For real weights in footnote 5, the author approved a new existence proof. First decompose walks into simple paths and cycles. Among nonnegative weights on this finite family having the same boundary, minimize total arc use. After deleting zero-load terms, each coefficient is bounded by total arc use, so the search can be restricted to a compact box using the starting load as a bound. Any skip lets us splice a positive amount and decompose again with strictly smaller load. Half the smaller weight suffices even if both terms are the same. Removing zero-load terms gives the result. This proves existence without claiming termination of all reduction sequences or reachability by a particular algorithm.

## Directed reduced systems

Segments proves the plain contiguous-segment consistency and simplicity consequences of uniqueness. Weights uses all nontrivial semisimple support members, allowing zero weight outside support. The omitted diagonal cycle is a trivial two-node path. Reduced explicitly requires nonnegative coefficients, length at least three on support, all vertices participating, and no overlap of used arcs and endpoint pairs. See covered_iff and separate_iff. Theorem 3.12 uses an injective enumeration solely for the prescribed path set. The extension on p. 23 is now checked in multipath_3_12 using the multiplicity vector of the prescribed words.

## Additional proofs in §§4.1–4.2

Theorem 1.4 uses a common ambient vertex type. Splits are contiguous. Weighted vertex contraction keeps the cheaper direct or two-step arc and isolates the deleted vertex. If deletion empties a singleton path, remove that path first. Set membership ignores multiplicities. Reversing an undirected representative is free, and splitting removes both representatives of the original.

In §4.1 p. 24 the assertion that every path has at least three nodes is absent from Definitions 1.6–1.7. Pages 4 and 6 describe this as optional. Pairing counts geometric side occurrences, even with parallel edges, short paths, repeated labels and noninjective vertex maps. The face index pairs the endpoint sides. The gray face is read backwards. If the colorful paths are uniquely shortest, every gray path is feasible with the same endpoints as its partner. Matching the remaining sides gives equal total costs. Pairing.coincide forces equality face by face before any deletion, hence equal set images. Independently, no_skip excludes a skip under simplicity and consistency, and Pairing.survives proves distinctness after deleting one- and two-node paths on both sides. It does not assert preservation after arbitrary reductions. Isolated vertices do not occur in the path sets.

For §4.2 pp. 25–27, use the comparison matrix on the original finite simple consistent system. Integral obtains a nonzero nonnegative integer dependence. A rational linear functional from the reals to the rationals preserves positivity on the finite positive support and preserves all integer relations. Clear denominators. Give each positive cycle copy an incident prescribed path by cycle_anchor. Add this path on both sides, with a detour on the gray copy. This replaces the printed attachment step and preserves the cost comparison vector. All gray labels are outside the entire prescribed set by consistency, including after taking any nonempty component. No appeal to Lemma 4.4 is needed.

Match pairs the actual side positions using equal fiber cardinalities. Pairing.component selects a minimal nonempty collection of endpoint pairs closed under these matches. Corners treats each corner occurrence separately. Sew uses the alternating link permutation, identifies only corners on the same cycle and constructs both face families on this vertex quotient. Pairing.project maps their vertices back to the original labels. Directed packages the two implications. The construction never assumes that distinct faces have distinct labels. The path set of each color is its range, and Definition 1.9 is entrywise relabeling. The repeated-path claim following Theorem 3.12 is unnecessary for these new proofs.

Unordered permits independent local reversal at each side. Nonoriented tests set equality after including both orientations. For the converse apply the directed construction to both orientations. The gray labels are absent in both directions, so distinctness survives passage to reversal classes. An orientable witness is allowed by Definition 1.12.

## Surface realization and extraction

Greg clarified Definition 1.6 on printed page 3. Both local sides of each open edge must have opposite colors. The two occurrences of a bridge incident twice to one face would violate the convention. No paper statement was edited.

The earlier intermediate model uses explicit traces. The domain of surface_1_8 and surface_1_10 is Cellulation.Oriented. The domain of surface_1_13 is Cellulation.Unoriented. Both use an actual compact, connected, Hausdorff, second countable surface covered by plane charts. Vertex points, embedded open intervals and open disks partition it. Each disk has a continuous characteristic map. Every vertex occurs on a colorful boundary. The face index enumerates the perfect matching of closing edges, with repeated readings allowed. The path sets are the ranges. The geometric edges have their own index, independent of endpoint labels.

Traces represents each boundary occurrence by two continuous arms on the source circle. Each starts at a corner and the two meet. Positive parameters run in a single open edge. Together their images cover the closed edge. The arms cover their source circles and separate different visits away from corners. InOrder checks that successive arcs join on the source circle and that their angles increase in path order, reversed for gray on oriented surfaces. In the unordered test, each face may choose either direction.

The local color condition is equivalent to the existence of arbitrarily small neighborhoods in which the two disjoint open colors each meet the neighborhood in a nonempty connected set. WeakFaces tests closedness for subsets of the colorful open interiors and excludes other preimages of those interiors. These hypotheses imply finite faces. OneSide.fiber and Reading.bijective prove that each edge has exactly one occurrence per color. This counts the closed pieces over a mark, allowing more than one disk preimage within a piece. The proof constructs the ordinary side matching. Finite indices, coverage by closed face disks and the full weak-topology test follow in DiskCover.

The oriented input includes an atlas with face charts and local homotopies of nonzero displacements on chart overlaps. It separately records the induced direction of each edge by requiring that both path readings follow corresponding halves on open parameters after reversing gray. Continuity forces the ordered endpoints. The unordered proof obtains the unordered pair directly from the whole closed image. Gluing.ordered_surface constructs all these data, including cyclic corner links and source-circle joins, from a connected ordered pairing.

CyclicReading proves a separate extraction result. Skeleton.weak_finite obtains finite vertices and edges from compactness and a closed graph with the weak topology. Surface.cycle_reading uses finite vertices and edges, a finite discrete family of one color in a Hausdorff space, disjoint embedded open interiors, continuous attachments taking rims into the graph and interiors off open edges, and OneSide at every open edge point. For a face incident to at least one edge, Lean derives a cyclic ordering of all its incident edges and continuous monotone or antitone full traversals. Consecutive endpoints agree, including across the cut. Constant intervals over vertices are allowed. No rim subdivision is supplied.

The separate extraction theorem Surface.Decomposition.extract requires a compact connected Hausdorff second-countable space with plane charts, the cell partition, weak-topology tests on the closed graph and on subsets of the colorful interiors, open embedded face disks with rims in the graph, opposite connected local color patches, and one closing edge incident to each matched pair of faces. No numbering of the visits, prior subdivision or induced direction is given. The signs of any two recovered visits on a shared edge are opposite if the atlas has compatible changes of charts and includes the open disk coordinates. Reversing the gray traversal then gives equal signs. The calculation includes loops and parallel edges.

Winding and Collar prove local invariance under the atlas condition and transfer the winding of a small sector to the chart at the shared edge. ArcWinding compares the two contours as observers approach the common seam. Induced avoids all values attained at rational angles of either boundary to find a common point with singleton fibers. This works for a traversal with constant subintervals. Traversal obtains the required separation from the cell partition. None of these results assumes directed agreement of arbitrary preassigned half-arcs.

The geometric statements in Geometry use the general Decomposition above. CWCells.toDecomposition derives its interior and weak-topology conditions from the two-dimensional CW presentation with continuous attachments, disjoint injective interiors, closure finiteness and weak topology. The partition, surface, graph skeleton, local colors and matched closing edges are separate inputs. Decomposition.cw proves the converse for the underlying cell maps. This uses a direct definition in dimension two. There is no comparison with a particular library CWComplex type.

Round.exists_word and Decomposition.read cut the recovered circles at the closing edges. Words.bijective counts geometric occurrences. Reversing gray gives agreeing directions. In the unoriented case each face may be read in either direction. Cellulation.recover proves that the ordered witnesses from the reverse constructions read back to the same lists. Geometry compares ranges, allowing several faces to have the same path, and uses reversal classes in 1.13. The pair must be distinct before and after the vertex map. In 1.8 deleted vertices stay isolated in a common ambient type.

The directed convention requires local orientation compatibility. In Germs, Decomposition.local_iff_directed proves it suffices to compare a chosen face coordinate at each interior point with any one chart of the oriented atlas there. Different points can use different charts. Orientation.extend enlarges the atlas to contain all compatible coordinates. Compatibility means local homotopy of displacement maps through nonzero vectors. Opposite directions follow from winding. There is no separate comparison with a local homology definition of orientation or proof that arbitrary previously fixed face parametrizations can be reoriented.

## Undirected transfer in §4.3 — new proof

UndirectedStrong uses a symmetric loopless host with real symmetric weights. A directed witness for both orientations can be intersected with its reverse and the weights added, giving Corollary 1.15 directly. TwoSheets.oriented_lift also supplies an oriented pair projecting onto the full two unordered image sets. The separate topological covering theorem is background.

Keep each commodity directed with its own first boundary. Compare aggregate arc usage by adding opposite directions. For a finite simple system of at least two paths, doubling a rival and averaging a doubled rival back give the two implications of undirected_3_5. Nonnegative loads with the prescribed simple path as their average are confined to its support. Conservation forces each load there.

For undirected_3_12 use finite reduced sets of at least two paths, one representative per reversal class. Consistency is checked on both orientations. Rivals have arbitrary nonnegative real weights, positive on support, with equality measured by class mass (orbit_eq_iff also covers reversal-fixed classes). The symmetrized boundary commutes with orbit addition. Averaging preserves the existence of a different competitor because a competitor supported entirely on the prescribed paths must coincide with the original under simplicity and consistency. The geometric obstruction test is stated in Geometry, with the earlier explicit trace model in SurfacePairs.

## Definition 4.1 and Lemma 4.4, pp. 27–30

Greg approved a new proof of preservation under node deletion. FiniteSteps.longer_lift shows the printed same-length step fails on the identity map for {abc, axd, dc}. Deleting x creates a competitor adc for abc. Its sole original counterpart axdc is longer. No change to the statement is needed.

ShadowSafe tests arbitrary lists of the required endpoints, with each adjacent pair present as a contiguous pair in the source. The shadow test asks for a subsequence of a target path. The endpoint conditions exclude empty lists. The simple consistent target is indexed by an arbitrary type. In the shared ambient type the function is only evaluated on surviving nodes. Shadow.replace proves that a shadowed interval can be exchanged for any shadowed route with the same endpoints. Simplicity and consistency guarantee that the full contiguous target intervals coincide. For vertex filtering, trim to the first and last surviving nodes and expand each shortcut into an original segment. This preserves shadow membership and filtering recovers the exact competing route. Original shadow safety then forces equality. Contiguous splitting uses the same interval exchange.

## Corollaries 1.17 and 4.8, pp. 8 and 31

Counterexample to both statements in v3. Each digit is one vertex.

| Original | Circular shift | Rival with the shifted endpoints |
| --- | --- | --- |
| 0123 | 1230 | 1450 |
| 2345 | 3452 | 3012 |
| 0145 | 5014 | 5234 |

Give the union of the original directed arcs unit costs. All arcs strictly increase. The only other original route between prescribed endpoints is 012345 for 0145, of length five instead of three. Each pair of shifted paths shares two nodes, always in opposite orders. Thus the shifted system is consistent. Each column of the last two uses the directed arcs 01, 12, 14, 23, 30, 34, 45, 50, 52 once each. Any realizing graph must contain them all. Adding the three required strict inequalities contradicts equality of the total costs. There is no requirement that the shifted system be acyclic or that the shifts have a common offset. Checked by direct enumeration, independent review and now Examples.printed_shift_counterexample in Lean. The main geometric results do not depend on these claims.

## Author-approved correction of Corollaries 1.17 and 4.8

V3, printed pp. 8 and 31, says “and let S′ = (V, Π′) be a directed path system”. Greg approved changing this to “and let S′ = (V, Π′) be a directed acyclic path system”. This is a substantive change. The original counterexample above remains valid. Definition 4.7 is formalized with a linear order on the vertices. Each shifted word comes from some original word. The two orders may differ. No equal-length, common-offset, injective correspondence or minimum size condition is imposed.

Shifts.lean uses the existing integral comparison certificate via sew_witness. It counts every arc occurrence of a closed word, including its closing arc. Recut each rival at a minimum in the original order. The aggregate number of nonascending occurrences forces every recut rival to be increasing. In the shifted order, the original rival before recutting was increasing on its ordinary sides by exact matching. Thus equality to any selected prescribed word after recutting would already imply equality before recutting. This contradicts disjointness. Charge each forward arc its cost and each closing arc the negative optimal cost of its prescribed path. Equal total charges contradict strict optimality. Singleton words have a single nonascending closing occurrence. This new proof does not use the equal-face-count argument on p. 31.

## Lemmas 4.2 and 4.3, pp. 27–29

Replacement.lean first fixes the endpoint pairing by indexing paired faces together and maximizes the number of corner orbits over ordinary matchings. A global maximum satisfies this condition. Swapping two matched occurrences splits their common start orbit. At a maximum it must merge separate end orbits. Induction on the remaining word proves uniqueness of any lift of a simple word with specified endpoints. Thus lemma_4_2 proves shadow safety and excludes repeated ordered ordinary colorful sides, even for duplicate input faces. No claim concerns parallel closing edges or opposite directions.

Following matched corners identifies the whole link cycle. Keeping all incidences fixed would leave every corner in that cycle at the same vertex. Greg approved an alternative construction. simple_replacement takes a nonempty paired family with colorful words of length at least three mapping to a simple consistent system. Each paired gray image must differ from its own colorful image, as after common-path cancellation in §4.2. simple_obstruction derives these inputs using sew_witness for an arbitrary finite simple consistent system with no trivial paths that is not strongly metrizable.

Choose a minimal nonempty set of pairs admitting different projected competitors within the colorful arc capacity. Insert simple cycles from any unused integral circulation until all arcs are used. A proper nonempty predecessor-closed subfamily would contradict minimality. Every matched side then lies on a return walk between face indices. Adding the walks gives positive integral increments whose paired totals agree. Duplicate each face on cyclic sheets with modulus larger than the maximum total. Increasing prefix sums separate every visit and the matched totals preserve closing arcs. Select one connected component and take its actual corner quotient. Its gluing has the surface realization g.ordered_surface and the readings g.cells.recover.

Both colors have simple faces with at least three vertices. Every new colorful word projects to an old colorful word. All gray images lie outside the prescribed system. Distinct ordinary colorful side occurrences and any initial shadow safety survive. This proof may select and duplicate colorful faces, reroute gray walks and change the matching. It proves no literal split of one vertex with fixed incidences, preservation of multiplicities, original gray projections or surjectivity onto the old vertex set.

## Shadow transfer and minimality, p. 30

Lemma 4.5 pulls the target distances back to the used arcs. The distance is the cost of a unique optimal segment of a prescribed target path. Joining the segments expands arbitrary competing walks, including walks with repeated vertices. Equality would make the expanded competitor identical to the optimal target segment, so shadow-safety forces the original words to agree.

Directed Theorem 4.6 uses the connected simple replacement construction. minimal_shadow minimizes a natural number formed from the sum of squared word lengths over the path set and the number of vertices. It counts a duplicate only once and detects deletion of isolated vertices. A competing subsystem can have its own finite vertex type and any embedding into the original type. It only has to participate in a directed polyhedral pair. Lemma 4.4 transfers shadow-safety.

UndirectedShadow checks shadow-safety using both orientations, so each step of a competitor can use either direction. It proves Lemma 4.5 and the necessary condition of Theorem 4.6. Given an undirected obstruction with a shadow-safe map to a simple consistent system, minimal_u_shadow obtains a minimal such obstruction. Each split acts on both orientations, which are distinct by simplicity for any splittable word. Strictness is measured on sets closed under reversal and includes vertex deletion. The switch in Lemma 4.2 uses identical ordered labels. A rival can follow some projected sides in reverse and need not satisfy this condition.

## Figure 8 and Corollary 1.16, pp. 7–8

Cut the six colorful squares at the hashes to obtain abeh, klda, ilgh, kjef, cdgf and cbji. The gray readings adgh, kjba, ijeh, klgf, cbef and cdli have the same endpoints and the same aggregate unordered edge use. The first commodity changes. This contradicts undirected flow rigidity.

The directed check uses an explicit integer weight table and eleven rows of distance labels. With abeh fixed, both orientations of each of the five remaining paths are optimal in the same graph. Each row is tight exactly on its path and strictly slack on every other arc in the graph. The proof checks every competing walk. Transposing the graph covers heba. The check uses the lists from the diagram directly. It does not classify the surface as a Klein bottle or prove a general claim about nonorientable systems.

## Undirected Theorem 4.6, pp. 27–30

Greg approved a new construction for the undirected converse. The statement and the definition of a competitor remain unchanged. Work on both orientations of the target. Choose a minimal nonempty family of paired words for which aggregate colorful arc use dominates gray use. The saturation lemma gives exact ordinary arc matching. There is no smaller nonempty subfamily with that domination property, even for the new gray readings.

Regard each colorful side as an arrow between paired faces, from its own pair to the pair of the matched gray side. This directed graph is strongly connected by minimality. Assign natural increments to the arrows, conserving the total at each pair. For a fixed prescribed face and a candidate list of occurrences with the same projected steps, subtract the signed candidate sum from the prescribed sum. A backwards traversal contributes negatively to the candidate sum.

If the difference vanished on every nonnegative circulation, routing to and from a fixed pair would express its coefficients as tail potential minus head potential. Keep the pairs at or above the prescribed pair’s potential. Each incoming side then has negative coefficient. Hence it is chosen forward by the competitor. Its corresponding prescribed side has positive coefficient and leaves the cut. Simplicity makes this compensation injective. Thus the selected pairs still satisfy domination. Every deviation makes at least one prescribed side leave, contradicting minimality.

A finite avoidance argument chooses a single circulation separating every deviation. Use enough cyclic sheets to avoid wraparound of the two compared natural sums. On the sewn component, the endpoints of a competing walk force congruence by telescoping. Consistency and simplicity force the same projected word. Separation forces the same occurrences in the same directions, and the initial sheet determines the next vertex. This proves shadow-safety, including competitors that change direction. All gray projections are outside the target in both directions, so choosing a connected component preserves distinctness. Minimality now follows from minimal_u_shadow. The proof uses the general surface definition and does not require simple gray boundaries.

## Corollary 1.14, pp. 7–8

The author-approved algebraic proof adds one strict positivity row per directed arc to the comparison matrix. A nonnegative dependence would put a nonnegative circulation on those extra rows, because every original comparison has zero incidence. Fact 3.8 at demand zero expresses the surplus in the original comparison cone. Substitution gives a nonzero dependence there, impossible for a strongly metrizable system. The empty family has the unit-weight witness. This proves the corollary directly. The corrected colorful boundary criterion is proved separately below.


## Additional checks of the printed proofs

* Pages 7–8. A new gray cap would have no matched endpoint edge. OpenPair.extract, agree and colorful prove the colorful-image obstruction at the level of directed side incidences with every gray side matched and ordinary colorful sides allowed to remain unmatched. The sum over gray occurrences costs at most the colorful total for nonnegative weights. Apply corollary_1_14 and theorem_1_4. The separate topological extraction and corrected equivalence are described below.
* Extending the gray-image conclusion of Theorem 1.10 by symmetry to those open boards would fail. Use an annulus between two triangles with corresponding vertices bᵢ and cᵢ. Put aᵢ inside sector i near radial edge bᵢcᵢ. Cut out the gray triangle aᵢbᵢcᵢ leaving the colorful pentagon aᵢbᵢbᵢ₊₁cᵢ₊₁cᵢ, indices modulo three. The marks cᵢaᵢ match. The two boundary cycles are ordinary colorful sides. Annulus.board, boundary, different and gray_strong check the incidence, distinctness and disjoint gray paths. The drawing is a mathematical description outside Lean. Greg approved forbidding only the colorful image on surfaces with possibly nonempty boundary. The closed theorems are unchanged.
* Page 20. Reject nonsimple words, accept any remaining family of cardinality at most one, and otherwise maximize off-path flow in the original LP. All commodities including singleton and two-vertex words can be retained. The rows bound every variable. The prescribed solution attains zero. If the maximum is zero, each commodity is confined to its prescribed simple chain and agrees by conservation. No implementation of a numerical solver is claimed.
* Pages 21–23. Giving the whole matching rival demand to each occurrence would count it repeatedly. group_copies divides a rival term by the positive multiplicity of its owner, then assigns this portion to every copy. The total is unchanged. The hypotheses on reduction and the minimum family size remain.
* Pages 27–28. The directed Lemma 4.2 stands. Its no-parallel conclusion would fail for unordered matches. Use colorful triangles 041,032,152,314,305,425 and reversed gray readings 031,052,142,304,325,415. The endpoint pairs agree and are distinct. The unique ordinary matches 04 and 13 identify the ends of both colorful occurrences of 14 via the marked sides 34 and 01. SwitchExample checks consistency on both orientations, a valid matching and the forced common pair for every lift respecting the marks and matches, hence also at a maximum. Mixed proves the undirected Theorem 4.6 separately.
* Page 31. Equal counts alone leave the original cuts undetermined. Shift.triangle checks the incidence example 012 and 120. For a topological order on the colorful readings, Shift.recut proves that equal counts are equivalent to the colorful marks landing once per gray face. Shift.fixed tests the existing marks by the same order on the gray words. These auxiliary facts do not change the approved correction of Corollaries 1.17 and 4.8.


## Approved correction to the unnumbered boundary criterion

Printed pp. 7–8 of arXiv 1804.09745v3 say “the setting with positive edge weights is characterized by two-colored manifolds whose boundary (if nonempty) consists entirely of non-endpoint edges on the boundary of colorful faces.” Page 8 refers to “forbidden images of polyhedral pairs”. The sketch does not specify which image is forbidden. Greg approved the following reading, distinct from a typographical correction.

For a finite directed path system, positive strong metrizability is equivalent to simplicity, consistency and the following exclusion. For every oriented pair with possibly empty boundary of the prescribed kind, and every vertex map that keeps the two images distinct, the colorful image cannot occur as a subsystem. Require distinct path sets before mapping as in the closed case. The gray image is unrestricted. The closed Theorem 1.10 still excludes both.

Bordered uses the existing compact, connected, Hausdorff and second countable cell model. Points on the boundary have half-plane charts carrying the boundary to the real axis. Compatible plane charts cover the interior. Face orientations are tested locally in those charts. The shared edges embed into all edges. Each open edge is interior exactly when shared. Colorful local patches occur at every edge and gray ones at shared edges. Gray rims lie on vertices and shared edges. Marked sides are shared. These are the local side and boundary conventions, with no assumed traversal or induced directions. The usual weak topology tests give finiteness. The local winding proof needs a plane chart only on an interior edge and inside faces. Lean derives the circular readings, opposite signs and matching of actual occurrences. boundary_iff_unmatched checks the exact boundary condition.

The forward direction uses the already verified positive-weight result and the cost comparison for OpenPair. The converse reuses the closed obstruction produced by reverse_1_10, taking the boundary empty. Thus this is not a second proof of Corollary 1.14 by capping. On simple consistent systems bordered_iff_closed identifies the two avoidance tests. It does not modify any given open witness. No general equivalence with a separate library definition of CW complex or of orientation by homology is claimed.

## Closeout of the v3 statement audit

Scope.lean checks Definition 3.4 for each weighted occurrence and proves that nonnegative weights give the stated flows. Unit weights recover multiflow exactly. For Lemma 3.7, a nonsimple prescription differs from every simple path. Its decomposition under Fact 3.8 would therefore cost strictly more than itself if every comparison row were positive. This proves simplicity from feasibility. The equivalence uses no lower bound on family size. The matrix uses the loopless cycle convention recorded above.

Examples.lean checks the obstruction claims in Figures 4, 5, 6 and 9 by giving equal-load rivals with the same endpoints. It verifies the shifts from Figure 2 to Figure 9, and checks that the map in Figure 7 identifies the two indexed families and leaves a strongly metrizable image. Geometry of the named illustrations is separate. The original circular-shift counterexample and its approved correction now both have Lean proofs.

### Auxiliary constructions on pp. 4 and 7–8

Directions formalizes one direction choice per prescribed index. With one representative per undirected word this is the convention for Corollary 1.16. An oriented source already present without a direction conflict cannot witness the phenomenon in that corollary. Under projection a conflict can occur. Directions.figure_eight proves the existence of an oriented surface obstruction whose colorful images include opposite readings of a nonsymmetric word, although every single direction assignment in the example is strongly metrizable. The informal explanation on p. 7 cannot be used as a necessity claim about arbitrary projected sources. Directions.single_test and Directions.projected give separate tests for the two questions. This makes no assertion classifying the homeomorphism type of a surface or all possible reparametrizations of a decomposition.

Twist.assemble starts with simple, consistent input with at least three vertices per word and failure of strong metrizability. A cyclic rematching followed by a second sheet construction gives simple long faces in both colors on the actual sewn quotient. Each colorful image belongs to the input and each gray image lies outside it. Ordinary colorful side occurrences are unique even modulo reversal, before projection. Closing edges are separate as in Lemma 4.2. A positive auxiliary length function leaves just the prescribed and paired gray words as possible cheapest walks, even allowing backward steps. This is an additional proof, independent of the shadow-safe replacement. Minimality.lean proves that every first proper step yields a strongly metrizable system, so subsequent steps inherit the conclusion. An integral flow certificate supplies a competing routing with every occurrence changed. On expanding the deleted intervals, all ties must be complete gray words. No two successive edges of one colorful word can belong to a single gray word, so no actual shortcut could have occurred. Connectedness forces all parents to have participated. Injective relabeling reflects distinctness and every source vertex is used.

Twist.directed and Twist.undirected in Cosmetic.lean give the two iff statements with all three restrictions on one pair. This resolves the optional restrictions of printed p. 4 under the ordinary-side reading of Lemma 4.2. It does not require shadow safety. The separate minimal shadow tests in Section 4.4 retain their own witnesses.

Directions.conflict_test in Cosmetic.lean also proves a converse for the projected-source distinction. For simple input consistent in both directions and one representative per undirected word, all choices are strongly metrizable iff every projected oriented obstruction with different image sets and colorful image contained in the doubled family has a direction conflict. Restricting to the new simultaneous witnesses still suffices.

The statements use finite systems, including the paper's conventions on loopless hosts, occurrence counts, distinctness and color. Dag.footnote12 proves the cycle description. DiagramChecks verifies the incidence data of the named surfaces. Surface classification, the drawings, cited related work and the runtime of LP solvers remain background. The LP proof supplies a reduction with an attained objective. It does not certify an implementation of an LP solver. The standard Lean axiom audit covers project declarations. Mathlib results enter through checked imports. No cited external paper is used as an added Lean axiom.
