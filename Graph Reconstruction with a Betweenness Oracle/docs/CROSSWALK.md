# Crosswalk to the STACS paper

Page numbers follow the printed article. L ranges refer to the indexed reading in SOURCE.md. Declarations use Oracle, with Oracle.Generic in RowOracle.lean. Clicking a row in the offline companion opens the relevant Lean source. Definitions with no standalone name use the indicated representation.

| Item | Page / lines | Lean module and anchor | Dependencies and fidelity |
| --- | --- | --- | --- |
| Introduction | 5:2–4 L71–190 | DistanceLower.distance_lower | Metric.bet_path supplies the distance criterion with reachability. An exact pair-distance tree on reachable endpoints needs 3k+2 ≥ n. Observations.simulate_bit, Program.simulation and DistanceSearch.single_edge_lower give the distance comparison. The three previews become 9, 21 and 28. |
| 1 Starshaped | 5:4 L199–201 | Metric.Star | Includes center and finite reachability. Closure uses 7 for every shortest-path vertex. |
| 2 Layers | 5:4 L202–207 | Metric.Star.depth_le | Layer i means membership and root distance i. Two-way ancestry inclusion fixes every layer. |
| 3 Spanning tree | 5:4 L208–210 | Split.Spanning | Oriented parent encoding on X. Bridges.Spanning.path and Spanning.acyclic supply shortest paths and strict rank. |
| 4 Shortest path graph | 5:5 L221–226 | Bridges.SPG | Exact deletion of horizontal edges. same_iff_spg proves equivalence to ancestry data under 1. |
| 5 Tree terms | 5:5 L227–240 | Metric.Parent | Reverse arguments for child. Ancestors use Bet, descendants use desc. cover and first implement the step to a child. A leaf has empty child filter. |
| 6 Geodetic | 5:5 L241–244 | Boundary.Geodetic | Unique shortest walks, paths by mathlib. Connectivity supplied separately. Observations.geodetic_tree proves uniqueness and the SPG identity at a fixed center. Main.Spanning.transfer determines ancestry from a learned tree. |
| 7 Betweenness | 5:5 L245–246 | Metric.bet_path | Bet iff a genuine shortest path contains the middle vertex, including endpoints. |
| 8 Ancestry | 5:5 L247–249 | Metric.Bet | Fix the first endpoint. Bet.join and Bet.insert compose and restrict geodesic intervals. |
| 9 Theorem | 5:5–6 L251–267 | General.theorem9 | 10–12, fused root-column batches. At most 4n² for all graphs. Lower.lower gives 2k ≥ n²−n by a different adversary proof. |
| 10 Components | 5:6 L268–274 | General.claim10 | 7 and endpoint. n² queries, including repeated arguments. |
| 11 Pair test | 5:6 L278–290 | General.claim11 | 1–8, fork_exists and Fork.test. At most two queries for vertices in X. Bridges.same_iff_spg justifies the input encoding. LocalLimits.external_pair_lower excludes an external endpoint. |
| 12 Local recovery | 5:6–7 L291–326 | General.claim12 | 11 plus an ancestry batch. At most 3 times the square of the local cardinality. LocalLimits.weak_star_lower excludes vacuous closure alone. |
| 13 Balanced vertex | 5:7 L329–396 | Split.lemma13 | 1,5, cover, unionBound. Maximize depth subject to the lower cutoff. Exact ceilings for D positive. |
| 14 Split | 5:7 L397–406 | Split.Split | With d descendants require n ≤ 4Dd and 2d ≤ n+1. |
| 15 Splitter | 5:8 L420–474 | Splitter.lemma15 | 13–14 plus Random, Sampling and Boost. Replaces the additive estimate with two threshold tests and majority amplification. |
| 16 Spanning algorithm | 5:9–10 L477–479,515–529 | Spanning.lemma16 | 15,17,19,20, base, cut_sizes, span_aux. The base uses all ancestor queries. LocalRates.local16 normalizes the bound for all positive D. WeightedTree.weighted16 proves the following remark under strict positivity. See ZeroWeight.obstruction. |
| 17 Descendants | 5:9 L480–494 | Split.claim17 | 1,5, Bet.insert. Every shortest suffix stays inside. |
| 18 Complement | 5:9 L495–496 | Split.claim18 | Bet.join. Requires a nonroot vertex. Exceptions.root_removed refutes the literal root case. Witness.proper_examples covers strict inclusion. |
| 19 Complement plus pivot | 5:9 L497–499 | Split.claim19 | 18 and strict ancestry. Also holds for the root. |
| 20 Union | 5:9 L500–514 | Split.claim20 | 3,17,19. Glue parent relations at the single shared vertex and shift suffix depths. |
| 21 Theorem | 5:10–11 L534–543,595–615 | Rates.bounded | 12,16,22–27. Centers.theorem21 is parametric. Rates gives explicit query and error bounds. Uses a supplied degree bound. Adaptive.adaptive21 discharges the separate unknown-degree remark by verification and retry. |
| 22 Cluster | 5:10 L544–546 | Cluster.cluster | Closer means strictly nearer than every center. |
| 23 Center reduction | 5:10 L547–563 | RowOracle.lemma23_generic | Any exact bounded-depth row solver, arbitrary query and answer types, 1+8sj centers. Sharp.lemma23 covers randomized betweenness rows via 16. Centers.centers with 1+3sj² centers is used in 21. |
| 24 Enlarged cell | 5:11 L564–566 | Cluster.cell | Near compares against every center. Self-comparison is redundant. |
| 25 Edge cover | 5:11 L567–568 | Cluster.claim25 | 24 and nonempty centers. Minimize the smaller of the two endpoint distances. |
| 26 Size | 5:11 L569 | Cluster.claim26 | 22–24. With cluster cap M, at most 1+D+D²M vertices by a two-step cover. CellLimit.ranged26 absorbs additive terms for s ≤ n. large_parameter refutes unrestricted absorption. |
| 27 Closure | 5:11 L571–594 | Cluster.claim27 | 1,24, triangle inequality. Cluster.local_reconstruction combines 12,25,27. |
| 28 Theorem | 5:11–13 L616–627,717 | Rates.unique_paths | 16,29–33. Main.theorem28 is parametric. Reusing the same tree gives the stronger degree exponent two. Adaptive.adaptive28 removes the degree input with a probabilistic query ceiling. |
| 29 Reduction | 5:12 L628–644 | Reduction.lemma29 | 13,16–18 plus explicit cost and error envelopes for arbitrary boundary solvers. via_reduction instantiates 33. LocalRates.local29 handles large D. Original path uses Geodetic.finish. |
| 30 Crossing layers | 5:12 L647–684 | Boundary.claim30 | 6. Corrected disjunction includes the parent edge into s. Exceptions.counter30 and Witness.proper_examples verify the two-vertex and proper-subset cases. |
| 31 Crossing distance | 5:12 L685–692 | Boundary.claim31 | Corrected 30 and a separate u=s branch. Original conclusion retained. |
| 32 Uniqueness | 5:12 L693–698 | Boundary.claim32 | 31 and uniqueLevel on the path from s to the outside vertex. |
| 33 Boundary problem | 5:13 L700–717 | Boundary.lemma33 | 11,13,17,18,31. route preserves all possible actual neighbors, including s. One final pair test suffices. |

Unnumbered notation on 5:4 uses SimpleGraph V, Fintype.card V, Geodetic.induced, Cluster.nbr and finset unions with set difference. Membership in a center cluster agrees with comparison to the minimum distance for nonempty center sets. The operational statements use Query.Tree and Random.Program. Their indices charge only oracle calls. No cited theorem is introduced as an axiom.


## Revised audit against the archived reading

The types for every anchor above appear in evidence/statements.txt, generated by scripts/Statements.lean. See the declarations in the modules for indices elided by pretty-printing. The earlier direct paper reviews are retained. Revision 3 worked from the archived comparison. Revision 4 checked the linked STACS article again. The public source remains STACS 2016.

* Items 1–8 use finite reachability, internal endpoints and an oriented parent relation. The shortest-path witness and increasing layer invariant are proved. The project does not additionally convert this representation to mathlib IsTree.
* Items 9–12 are exact decision trees. The two local input qualifications and their lower bounds remain essential. Both lower bounds in the introduction concern deterministic trees in the indicated graph classes.
* Items 13–20 prove the structural and randomized conclusions with the documented corrections. Lemma 15 has a trial parameter and an explicit finite error. It is used inside Lemma 16 and specialized by the global rates. The asymptotic diagnosis of the printed additive calculation is a paper argument. The replacement sampling proof is in Lean. Claim 18 is restricted to nonroots.
* Items 21–27 use the instantiated center procedure, rows and local recovery. The separate generic reduction assumes exact deterministic row routines. Claim 26 retains additive terms, with an explicit large-parameter obstruction. The unknown-degree remark is addressed below.
* Items 28–33 use the actual boundary procedure. The generic reduction requires uniform query and conditional error bounds. The specialized proof discharges them with the verified search. The parent exception in Claim 30 preserves 31–33.

### Page 5:11, L610–615 and extension to Theorem 28

1. Certificate.tree_cert_aux and tree_cert use 13, 17, 19, 20, cut_sizes, Same.move and exact individual queries. The candidate fixes the tests. The hidden graph has no assumed degree cap.
2. VerifyGraph.good_centers uses the center program and high21. VerifyGraph.verify21 uses certify_rows and local_reconstruction. VerifyGraph.verify28 uses Spanning.transfer and finish.
3. Meter.checked_attempt runs the generator and verifier. Program.Meter bounds spent queries on each path. Schedule.schedule_step and schedule prove the retry invariant and use Theorem 9 at the last stage.
4. Adaptive.adapt_degree specializes the dyadic indices. Adaptive.adaptive21 instantiates bounded and verify21. Adaptive.adaptive28 packs the adjacency relation from unique_paths as a graph and uses verify28. The degree parameter lies inside the postcondition. These are exact-output, probabilistic-cost statements. They do not follow from a timeout alone.


## Unnumbered statements · revision 4

The source pin still describes the original reader extraction. Page locations and the original line convention remain unchanged. The current PDF reader grouped lines differently.

* Pages 5:2–5:4. Oracle.reply and simulate_bit handle unreachable pairs. Program.simulate translates every unweighted program at triple cost. Program.simulation preserves expectation. distance_transfer specializes to error. Oracle.DistanceProgram.single_edge_lower proves the separate deterministic one-edge search example. The inverse simulation obstruction is Oracle.distance_lower.
* Page 5:5, following Definition 6. Oracle.Spanning.geodetic_arc and geodetic_tree use upward, build and uniqueLevel. The root stays fixed throughout.
* Page 5:10, following Lemma 16, original L530–533. Names below use Oracle.Weighted except for the zero-length obstruction.
* WeightedMetric builds the distance and proves bet_path, Parent.edge and Star.parent. WeightedSplit adapts Claims 17–20 and the balanced vertex argument. WeightedProgram and WeightedSample specialize the finite decision trees, rational expectations, sampling and amplification to the weighted oracle. Their proofs adapt the verified unweighted sources in this archive.
* WeightedTree.Same.move justifies the new base and span_aux glues trees. weighted16 normalizes the finite query and error bounds via earlier arithmetic results. WeightedPaths.Spanning.path and Spanning.acyclic certify the result. Net.same_bits, Program.same_pay and unidentifiable formalize the absolute-scale obstruction.
* ZeroWeight.obstruction is in Oracle.ZeroWeight. Its oracle uses membership in any simple path because every path costs zero. All four labels are supplied, every vertex is reachable and the common root can be any label.
* Page 5:11. The degree-doubling remark is covered by revision 3. The open direction in the introduction, comparative historical assessments and borrowed claims are classified in REVIEW.md.

For the new Lean statements see evidence/weighted.txt.
