# Preserving Distances in Very Faulty Graphs

Lean 4 formalization of [arXiv 1703.10293v1](https://arxiv.org/pdf/1703.10293v1), Bodwin, Grandoni, Parter and Vassilevska Williams, 30 March 2017.

Start with [the numbered results](INDEX.md), [the statement map](#statement-map) or [the aggregate Lean file](Switch.lean). The proof of Theorem 3.6 using the full B.8 family is in [Review36.lean](checks/Review36.lean). Each demand selects a unique copy of the obstacle product. Several demands may share a copy. Each designated shortest route avoids the turns owned by all other demands.

**Scope.** The introductory one-pair, one-fault linear bound applies only to **undirected unweighted graphs**. [The directed counterexample](ONE-FAULT.md) explains the correction. The unweighted sourcewise upper bound treats both edge and vertex failures. Section 4 and the weighted table columns are checked for edge failures. The randomized construction has high-probability correctness and a formal scan count. [Review2.lean](checks/Review2.lean) gives deterministic hitting steps on enumerated families.

**Outside Lean.** [Source interpretation and supplementary mathematics](SourceGate.md) separates the RAM interpretation, the derandomization argument without a runtime bound and the broader weighted vertex-fault reading of Appendix A. No efficient deterministic time bound, external literature comparison, open question or randomized-decoder lower bound is certified.

[The source review](COVERAGE.md) records the current source review, the precise Appendix A edge-fault scope, the Section 2 cost model and the deterministic hitting-set supplement. Earlier reports retain their original scopes.

REVIEW36.md explains the independent all-size reduction using the same near-full family and distinguishes the original AB16 mechanism from the additional routing.

See ROUTING.md for the near-full density result with δ = 1/90000 and exact simultaneous deletion distances. DENSITY.md analyzes the earlier unmodified indexing. OBSTACLE.md gives the unchanged Theorem 3.6 proof through the obstacle product. The new proof keeps that product inside disjoint copies with additional routing.

## Verification record

All Lean files are byte-identical to those in the audited Coverage package. This standalone directory flattens the original source path, updates the Lake source roots and verification scripts, and normalizes workspace paths in logs. The original proof and supplemental ZIP digests are recorded in [the index](INDEX.md). The source interpretation and extra tests come from the supplement. Older notes and logs describe their respective proof stages. The final scope appears above and in [COVERAGE.md](COVERAGE.md) and [REVIEW36.md](REVIEW36.md).

[Release checks](release-checks.json) record the clean standalone build, the fresh replays and the additional tests. The repository-wide workflow builds a separate root project. Use the following commands inside this paper directory to verify this formalization.

## Reproduction

This standalone project contains only the libraries for this paper. The default target is Switch. Use this paper directory, Lean 4.34.0 and mathlib 5ed2965256430c3649e86755f9576b54eca72435. With network access to the pinned dependencies, run

```sh
sha256sum -c SHA256SUMS
lake exe cache get
python3 "checks/fidelity.py"
python3 "checks/source_fidelity.py"
python3 "checks/repairs.py"
python3 "checks/tracks.py"
python3 "checks/pairs.py"
python3 "checks/appendix.py"
python3 "checks/conclusions.py"
python3 "checks/detour.py"
python3 "checks/gluing.py"
python3 "checks/ties.py"
python3 "checks/obstacle.py"
python3 "checks/density.py"
python3 "checks/routing.py"
python3 "checks/check.py"
python3 "checks/coverage.py"
python3 "checks/source_gate.py"
python3 "checks/review2.py"
lake env lean -DwarningAsError=true -DautoImplicit=false "checks/Review2Trace.lean"
python3 "checks/review36.py"
lake env lean -DwarningAsError=true "checks/Review36Trace.lean"
python3 "checks/selector_review.py"
sha256sum -c checks/ROUTING-SHA256
lake env lean -DwarningAsError=true "checks/RoutingTrace.lean"
lake env lean -DwarningAsError=true "checks/DensityTrace.lean"
lake env lean -DwarningAsError=true "checks/Trace.lean"
python3 "checks/challenge.py"
python3 "checks/review.py"
```

The explicit target is Switch. It imports the unchanged Density, Obstacle, Ties, Ledger, Detour, Conclusions, Auxiliary and VeryFaulty aggregates. TIES.md records the new prescribed-route and greedy proofs. IDENTIFIED.md explains the earlier verification of B.4, B.7 and the two shared-vertex arguments. ONE-FAULT.md reports the directed counterexample and correction. SCOPE.md explains the earlier scope review. AUTHOR-REVIEW.md and review.log document the preceding review. Other repository papers and CI targets are unchanged and are outside this audit. The checker discovers source modules, checks aggregate coverage, looks for placeholders, builds, audits all project declarations by defining module, and replays the exact aggregate with dependencies from a fresh kernel environment. Resource lines give subprocess wall nanoseconds, user and system CPU seconds, and Linux wait4 maximum RSS in KiB. This RSS is not a sum of simultaneous child processes.

The reviewed main project has 128 unchanged Lean modules and 3,452 declarations. The separate Review36 module adds 17 reviewer declarations. Both underwent strict compilation, recursive three-axiom audit and fresh replay. See verification.log, review36.log, review36-trace.log and routing-identity.log. The predecessor also reran the B.8 and original Theorem 3.6 traces and their finite tests in routing-trace.log, trace.log, routing.log and obstacle.log. The additional selector interface tests are in selector-review.log. Remaining logs are earlier evidence preserved from the frozen archive for their original scope.

The Coverage pass adds only the Section 2 supplement, with 27 declarations, strict compilation, fresh replay and a recursive axiom audit. See review2.log, review2-trace.log and coverage.log. The frozen project and Review36 evidence are inherited. The earlier RoutingReview input ZIP has SHA-256 57046e217cf9ee0c90df59c3de6a6633052280e0b113029a054c8a7702467218.

## Pin and provenance

The arXiv web reader returned 25 pages, lines L0 through L1929. L47 contains the v1 stamp and date. Pages numbered 9 and 12 were separately rendered for visual review. The text digest is SHA-256 b493229614a558e62d22c3a3409269d9d8ef3ea756b1b7bf6f3be4878aca02a7, 95734 bytes. To reconstruct that input from the same web reader, use UTF-8 records retaining the L-number, @P-page or page-range prefix, colon and text, ordered by line number, one LF after each including the last. This is extraction-specific. The pin authenticates the extraction only. No raw PDF digest is available. No other manuscript version was substituted. The archive omits the manuscript. No matching project appeared in a title and identifier search of the checkout and saved files or a public Lean formalization search. These searches cannot prove global absence.

## Statement map

References below use v1 numbering and printed page numbers. Library names are under VeryFaulty. W denotes Weighted, D denotes Weighted.Directed and Appendix denotes Unit.Appendix. The separate checks/Review.lean uses the Review namespace. Theorems with natural lower bounds construct graphs using integer weights, a subclass of the nonnegative real model. No unproved literature theorem is a Lean assumption.

| Location | Claim and scope | Declaration or gap |
| --- | --- | --- |
| Abstract L25–35 and introduction L123–127 | Strongly subquadratic size requires error Ω(εf) | Unit.Tradeoff.linear_error proves the rational-power formulation at εf≥4. See SCOPE.md for quantifiers and the real-exponent interpretation. |
| Abstract L36–40 | Directed weighted f≥2 | Digits.directed_edges forces floor(n/2)² actual directed arcs. The whole graph has at most n² arcs. |
| Introduction L87–88 | Unweighted single pair with one fault | W.theorem41 covers the undirected upper bound at unit weights. Detour.no_linear refutes the directed O(n) statement. Detour.repaired specializes 2.1 to the same exact directed one-fault model. A chain gives the elementary lower bound. |
| Introduction L137–144 | Exact weighted oracle space | W.Records.one_fault gives a linear record upper bound. Digits.square_states and linear_states count states for variable weights in both directions. Digits.charge handles variable-length codes. Storage units are discussed in SCOPE.md. |
| 1.1, pp. 1–2 | Pairwise additive preservation after at most f edge failures | FT and Walk in Walk.lean use both orientations of each stored undirected edge. distance_spec proves that threshold sets are empty or principal. FT.exact gives equality. W.FT uses real thresholds, W.Route uses ordered arcs or unordered Sym2, W.project forgets hop counts. |
| §1.2 p. 4 | Consistent shortest paths | W.tree, W.shortest give attainment for finite graphs. Source.Tie.lex proves prefix and restriction consistency under an injective priority. Source.Tie.randomized21 supports any fixed Rule. The earlier distance-only proofs avoid global tie assumptions. |
| 2.1, pp. 4–9 | Directed and undirected unweighted sourcewise EFT/VFT, soft-O of f times n² times (S/n)^(1/2^f), O(fnm) time | Source.theorem21 proves size and correctness with factor 32k, k=(floor(log₂ n)+1)(2f+1), in integer powers. Joint edge and vertex failures are supported. Source.randomized21 certifies the sampled version below for nonempty S. Source.full21 includes the empty source set and scan guarantee below. |
| Algorithm 1, 2.2–2.3, p. 6 | Partial BFS rounds, runtime, per-target size recurrence | Source.spine, plan, hitting, round, next_size and target construct the rounds and prove the per-target bound via finite counting. Source.BFS.next and propagate characterize a reverse BFS and a descending marking pass. Source.measured_spec and lemma22_scans give the scan-model bounds below. |
| 2.4–2.7, L459–668 | Prescribed paths, including the next-round suffix and the entire surviving route | Source.Tie.lemma24, last_mem, same_suffix, long, with_sample, full, same_output and randomized21. The checked rule is fixed in advance. The whole graph is kept when L = 1. See TIES.md. |
| 2.4–2.7, pp. 7–9 | Last edges, short detour and sampled long suffix, global correctness | Source.unaffected, charged, divergence, many, recurse and last_edges prove the replacement and assembly arguments. Literal VFT pruning includes the target among short vertices and deletes incoming target arcs. Diagnostics.Diamond.real_choices and blocked cover either possible first path. Diagnostics.Diamond.repaired_branch preserves its alternate. The new pruning exempts t. Last-edge statements need reachable, nonempty walks. |
| 2.8 p. 9 | Unweighted +2 all-pairs, soft-O of f times n^(2−1/(2^f+1)), high probability and time | Source.theorem28 proves size and correctness with factor 36k. Source.augment hits surviving high-degree neighborhoods. Source.randomized28 certifies the sampled version on nonempty graphs. Source.full28 includes augmentation in the scan bound below. The precise machine assumptions and proof boundary are in COVERAGE.md. |
| L739–740 | Derandomization | Source.Review2.hits, suffixRound and neighborhood give deterministic hitting sets for explicitly enumerated scenarios and certify both local applications. No fast deterministic runtime is asserted. |
| 3.1 p. 9 | Single pair, unweighted undirected, 2hq faults, +2q−1, lower bound of order (n/(hq))^(2−2/(h+1)) | Unit.theorem31 constructs exactly n vertices by isolated padding. For n≥6q(h+1)(4(h+1)+1)^(h+1), every H has n^(2h) ≤ (24qh)^(2h) times its edge count to the power h+1. Unit.growth and choose_d prove rounding internally. Unit.hardSeries and repeatBlock handle q independent omissions. |
| 3.2–3.3 pp. 10–11, B.1–B.2 pp. 18–20 | Selector tree counts, finite leaf gap and bipartite core forcing | Unit.lemmaB1 gives d^h leaves, exact height 3((d+1)^h−1) and size at most (3/2)(h+1)(d+1)^(h+1). Unit.Rooted certifies no parent of the root, uniqueness of parents, and the childless vertices. Unit.Comb.Height and height_exact certify reachability and the maximum shortest distance. Unit.Good.choose gives B.2. Unit.lemma33 and omission prove forcing by an explicit feasible potential. Use at most h faults and gap ≥2 as in B.2. Printed 3.2(3) puts +2 on the other side and says exactly h. With d=1 the only leaf can be disconnected by a fault. The displayed d in the chaining argument requires new rounding and capacity checks. |
| 3.4 pp. 11,20–21, B.3–B.5 | 2-FT exact single pair, exponent 11/10−o(1) | Unit.theorem34 proves this for all sufficiently large sizes at each loss 1/(10p) by a direct construction. Separately, Unit.family34 handles exact output sizes under the explicit Premise34. Unit.theorem34_transfer gives a finite reduction under Unit.Forced, with d,e at least the two terminal counts. It forces the entire inner edge count as a lower bound. B.3 cites Bod17a for bipartite graphs with two Θ(√n) terminal sets, common lower distance L and every edge forced by a distance-L terminal pair. B.4 transfers via gluing. B.5 is a discussion of higher h. |
| 3.5 pp. 11,21–22, B.6–B.7 | Two failures and polynomial additive tolerance, superlinear edge count | Unit.theorem35 gives absolute exponents 1/10000 and 1/30734 at every sufficiently large size, using the construction below. Separately, Unit.family35 and Unit.unbounded35 transfer different input quantifiers. Unit.theorem35_transfer uses Unit.Inner to give a finite reduction for every β below gap g, with overhead(d,1,g)+overhead(e,1,g). The formula overhead(d,h,g) = (g+3)(h+1)(d+1)^(h+1) + d^h(g+1) includes private terminal paths. B.6 cites AB16 for Θ(n^(1/2−δ)) terminals on each side, all cross distances ≥L, demands at L and a gap above n^δ on some demand in each o(n^(1+ε))-edge subgraph. B.7 spaces good leaves. Unit.Frame.shield rules out shortcuts via labels on the full graph, using wide selectors, private terminal paths and a truncated multisource potential. This also supplies a version of B.7. |
| B.8 L1805–1817 | Original density and independent survival proved | Unit.Switch.lemmaB8 gives an unbounded family with δ = 1/90000, exact powers for both terminal counts, and the full density quantifier. Unit.Switch.Realizes supplies literal deletion of disjoint owned sets for every bit pattern, with exact distances L and L+g. ROUTING.md explains the split directions and induced matching argument. |
| B.8 L1805–1817 | Limitation of the canonical sphere construction | Unit.Density.sequenceLoss excludes near-full density for canonical subrelations at the reviewed scales. Unit.Density.active gives the occupied-junction bound. Unit.Density.Scalar.encoded treats bounded-dimensional base-Q encodings, with the first interior scalar positions and copy readable from the labels. DENSITY.md gives the scope and proof. The new two-stage routing uses a choice of inner endpoints outside those hypotheses. |
| 3.6 L882–888, L1789–1860 | All sufficiently large orders via the near-full family | checks/Review36.lean, Unit.Review36.audited. The concrete B.8 witness, identified T¹ and T² selectors, and padding force at least N^(21/20) bits at tolerance N^(1/190000). The independent trace rejects the earlier lower bounds as dependencies. |
| 3.6 pp. 11,22–23, B.8 | Three failures and polynomial additive tolerance, superlinear oracle bits | Unit.AB.theorem36 proves v1 through the AB16 obstacle product and identified T¹ and T² selectors. Unit.AB.premise and rates give the corrected simultaneous-deletion premise with δ=1/1902 and fixed density loss Θ(N^−(45/317)). Unit.Switch.lemmaB8 now proves the printed subpolynomial loss with a different fixed δ. Unit.OracleFamily.theorem36 proves the existential lower bound without an external premise by the separate construction below. Unit.selection36 also proves a bound with a 2L−1 loss from Ownership alone. Unit.theorem36_transfer proves the finite bit bound under Unit.Code for 2β < g, with d and e² bounding the two terminal counts and overhead(d,1,g)+overhead(e,2,g). Unit.owned_code gives a sufficient deletion premise. B.8 cites AB16 for unequal terminal exponents 1/2−δ, 2/3−δ, nearly full Cartesian demand count up to n^o(1), common L, disjoint assigned edge sets whose deletion raises each distance by n^δ. A recovery proof needs a short surviving route for every retained demand under simultaneous deletions. Disjoint ownership alone does not state this. Distinct encodings, rather than just different storage sizes, are required. |
| 4.1 pp. 11–12 | Undirected weighted one fault | W.theorem41 gives 3(n−1) edges. W.pairwise gives min of input size and 3(n−1) times the demand count. No connectedness or strict positivity assumption. |
| 4.2 pp. 11–12 | Crossing edge | W.lemma42_pos proves the all-simple-shortest-path conclusion for a positive-cost failed edge. W.bridge and W.no_triangle prove a sufficient replacement using chosen hop-refined shortest trees whenever the source tree is insufficient. Diagnostics.Zero.counterexample checks a two-edge replacement path on four vertices under zero weights. With all real-weight shortest paths quantified literally, neither edge satisfies both side conditions. No refutation of 4.1 follows. |
| 4.3 p. 12 | Undirected weighted one fault and p pairs | theorem43 gives 9 times edge count ≥ min(np,n²) for every n≥2 and 1≤p≤n choose 2. The printed proof ranges j beyond the demand set. Here all left indices cross to min(p,⌊n/2⌋) demanded right vertices. Additional unordered demands pad to p. |
| 4.4 p. 13 | Two faults, one weighted undirected pair | theorem44_edges and theorem44_bits give ⌊n/2⌋² for every n≥2. Crossing.attain and Crossing.separates prove decoding by a threshold potential. A last-index cut is empty. The graph uses direct expensive crossing edges and zero-cost spines. An exact deterministic decoder is shared across all instances and supports at most 2 failures. All variable-length codes up to b bits fit the state-count premise. |
| 4.5 p. 13 | Directed weighted single failure upper | D.DP is the least universal edge budget over n vertices and at most n ordered demands. Review.exactCount proves equivalence to exactly n demands in v1 L1014–1017. D.minimal_base and D.detour derive the off-base subwalk internally. D.lemma45 gives n−1+DP(n), D.linear and D.upper give 2 DP(n). |
| 4.6 pp. 13–14 | Directed lower | D.hard constructs an extremal instance. D.Selector.bound, realize, extract, transfer and D.lemma46 force DP(n) edges on exactly 2n+1 vertices for n≥2. The toll strictly exceeds every finite optimum even for all-zero weights. The invariant allows repeated excursions. D.scale_DP proves the comparison by visible-vertex compression. D.directed_lower forces DP(N)/24³ on exactly N vertices for every N≥9, with isolated padding and no DP regularity premise. |
| Appendix A L1256–1286 | Scope by column | Unweighted sourcewise EFT and VFT. Both weighted columns cover edge faults only. The pairwise column is undirected. The directed single-pair column uses DP(n). |
| §5, Table A pp. 14–18 | Questions, literature bounds and summary | No claims about open questions, prior lower bounds, or the n^(4/3) and n^(3/2) DP comparisons. |
| Greedy selection, L1652–1670 | End-state invariants and T¹ count in all orders | Unit.Identify.Greedy.overwrite, smaller, finish, invariant and complete. Preserve the selected label and mark only the remaining unlabelled neighbors bad. |
| B.4, B.7 pp. 20–22 | Leaf identification, edge necessity and selected-leaf separation | Unit.Identify.lemmaB4, lemmaB7_all, lemmaB7, exact, transfer, viaB3 and additive. For T¹ the two reductions have identified vertices and an assembled size between n and 33n. See IDENTIFIED.md. |
| B.9 pp. 23–24 | 2f faults, +1, product demands, factor (ST)^(1/(f+1))(n/f)^(2−2/(f+1)) | Unit.theoremB9 gives disjoint terminal sets of arbitrary positive sizes s,t, for budgets n≥6 max(s,t)(f+1)(4(f+1)+1)^(f+1), at most n vertices. It proves st n^(2f) ≤ (24f)^(2f) times edge count to the power f+1, so the same inequality holds at the actual vertex count. |

The selector faults for the weighted examples are actual input edges. The original graph and each preserver share weights. These results concern mathematical statements. No empirical performance inference is intended.

Theorems 3.4 and 3.5 now have independent proofs. The new Auxiliary aggregate proves the statements of B.3 and B.6 independently and discharges the premises of the earlier reductions. OBSTACLE.md explains the repaired original construction for 3.6. The separate 3.6 proof constructs an independently decodable family. An explicit B.8 family at δ=1/6 and its consequences are proved below. Unit.Approx permits two-sided additive error via thresholds. Both queries and threshold tests in Unit.readBit are fixed independently of the hidden bit string.


## Sourcewise semantics

A graph is a relation R on a finite type V. With sym false each stored pair is one directed arc, with sym true it represents an undirected edge and both orientations are usable. The size bound counts stored pairs, so even storing both orientations only increases that upper bound. A diagonal fault deletes a vertex via all incident edges. An off-diagonal fault deletes the arc or undirected edge. Faults may include redundant pairs, which strengthens the guarantee. At failed vertices only the empty self-walk persists. Claims for surviving endpoints are unaffected. The results use shortest lengths or all path thresholds, and subgraph inclusion gives the reverse inequality. No negative weights or parallel edges are included.

Source.hitting uses counting with replacement. Source.round picks an arbitrary shortest-path support per source, prunes all incoming arcs at vertices on these supports except t, and prunes each previously recorded last edge. It never needs the same shortest path across subgraphs. It transfers the existence of an optimal last edge. The charge and recovery arguments permit mixtures of edge and vertex faults. The existential proof is noncomputable and does not establish the time needed to find a good hitting set.

## Sampling

Source.runTarget, run and runPlus specify the randomized constructions. Each draw is a uniform finite word of vertex labels with replacement. Targets reuse a random tape, and successive rounds consume disjoint coordinates. Source.sample_success bounds a round by a union over all encoded scenarios. Source.Chance.bind handles adaptation to earlier choices. The total failure probability is strictly below 1/n^c for every natural c, as the WHP definition expresses by exact cardinalities. With n positive, write u = floor(log₂ n)+1. The randomized bounds replace k by u(2f+1) + u(c+1) + f + 2. For fixed c and f≥1 this is O(f log(2n)). No simulation enters the probability calculation. A sample at least as long as the vertex set is replaced by that entire set. The supports now come from the shared BFS successor rule below.

## Rate and scaling checks

Unit.rate34, rate35 and rate36 propagate explicit power inequalities at the output size. The common factor is 1+34C when (g+3)d² and (g+3)e² are bounded by C times the core vertex count, with e³ replacing e² for the two-level selector. This gives the 11/10−1/(10p) exponent for every p with the corresponding input premise, or a 1+1/p exponent and additive scale at least (N/(1+34C))^(1/q) under the stated power hypotheses. These are finite implications. In particular, deriving 3.6 by direct bit recovery would require a superlinear number of independently readable bits. Substituting the printed exponents gives 7/6−2δ before losses, so merely having some positive δ would not suffice without control such as δ<1/12. No assertion is made about the external papers beyond the v1 attributions.

For directed scaling, D.trim takes an edge-minimal ordinary preserver. Partition vertices and demands separately into 24 classes, each with at most floor(n/4) members. A triple of classes selects endpoints of the demand class and both vertex classes. Extend the visible vertices to exactly n. D.Compression allows a shortcut to use arbitrary arcs with an invisible endpoint and only its own named visible arc. Restoring the former for free shows that some local preserver must pay for each critical visible arc. Union over 24³ triples gives the comparison. This argument tolerates ties.

## Work model and scope

Source.BFS.start and next give the initial layer and the incoming-neighbor recurrence excluding all previously visited vertices. Source.BFS.unique and depth bound the scan by n disjoint layers. The hop function chooses a parent at discovery, and BFS.propagate marks these parents in decreasing layer order. BFS.read_near reads the relevant marked layers. These equations characterize the choice-based sets used by runTarget. Source.measured evaluates the same recursion and returns its result together with a work count. Source.measured_spec checks output agreement and the per-target bound.

With m counting directed adjacency entries, the work model charges one inspection per reverse-neighbor entry, two visits per reached vertex, one complete arc scan and three vertex passes per round, at most n sampled labels per round, and an output scan. Source.work_le proves an upper bound (f+1)n(3m+7n) on these units. Source.lemma22_scans gives 34fnm when n≤2m and f≥1. An undirected edge has two adjacency entries. No imperative implementation, hash-table cost, random-bit complexity, or general end-to-end RAM time theorem is asserted. Source.full21 and Source.full28 combine size and correctness with the work bounds for all graphs with n≥1 and f≥1. Each tape costs at most 34fnm and 44fnm units respectively. Source.plusResult charges two extra arc scans and four vertex passes for augmentation. When n>2m, the constructions return the entire input at an edge-list cost m. Empty source sets require no edges or scans. These charges assume the counts and inputs are available, with no charge for preparing the sample space or computing size parameters.

## Proof diagnostics and independent checks

Diagnostics.Ownership.counterexample has seven vertices and two shortest pairs. Each of two distinct owned edge deletions raises both distances from three to four. It refutes the local inference from disjoint ownership to automatic survival under deleting other blocks, not the existence of a better family. The diamond and zero-cost witnesses concern the printed argument. The main existence results survive.

checks/fidelity.py implements a separate integer Dijkstra calculation, using no Lean library code. It exhausts all 1-by-1 through 3-by-3 subcores for both weighted crossing families, and 4096 three-vertex directed graphs with absent, zero, one or three as the four arc choices. For the unweighted core, the script builds two selectors, checks their heights and sizes, and tests the effect of omitting each specific crossing for d,h from one through three. These bounded tests are diagnostic only. The initial statement review and tests were by the same process. A separate Codex reviewer subsequently inspected B.3 and B.6, their reduction premises and their use in the pinned text. No human peer review is claimed.

Run `python3 "checks/source_fidelity.py"` for the supplementary sourcewise check. It constructs from source 0 using reverse queue BFS with two fault rounds and saturated samples. Independent Floyd–Warshall calculations compare the entire source distance row after zero, one or two distinct faults drawn from the graph edges and vertices. This covers every loopless directed graph on four vertices and undirected graph on five vertices. It does not test unsaturated sampling or measure RAM costs.

## Matching the intermediate claims

| v1 | Checked substitute and boundaries |
| --- | --- |
| 2.4 | Source.Covers quantifies over all sources, fault sets up to the remaining budget and positive best lengths. Source.target and Source.run_correct produce a last edge on some shortest surviving path. Source.Tie.lemma24 and last_mem additionally certify each prescribed last edge in the final target set for the rule-aware algorithm. |
| 2.5 | Source.divergence supplies a split with a suffix surviving the pruned network. The short branch in Source.with_sample includes its start in Near. Source.charged and Source.recurse justify the smaller budget and restore a shortest last edge. |
| 2.6 | Source.many proves the long suffix has enough candidates. Source.sample_success and Source.with_sample extract an optimal split on a successful draw. The older induction needs no equality of chosen paths between successive graphs. Source.Tie.same_suffix proves that equality for the selected internal hit. |
| 2.7 | Source.last_edges inducts on the actual best length, including zero, and Source.pack_spec puts the surviving arcs into a subgraph. Source.Tie.full and same_output preserve the selected route. |
| B.3 p. 20 | Appendix.lemmaB3 gives a single family for all sizes. All edges are forced, the graphs are bipartite, and equal disjoint terminal sets have floor square-root size eventually. Appendix.supply34 supplies Premise34. |
| B.6 p. 21 | Appendix.lemmaB6 gives fixed demand sets before choosing the subgraph, ε=1/20000 and δ=1/30734. Appendix.sparse_failure checks the little-o implication and Appendix.supply35 supplies Premise35. |
| B.4 | Unit.Identify.lemmaB4 proves both bullets on the shared-vertex graph, including every original witness after identification. Unit.Identify.exact forces every core edge into the preserver. Unit.Identify.viaB3 bounds the assembled size. The earlier Unit.Frame proof uses links. |
| B.7 | Unit.Identify.lemmaB7_all and lemmaB7 prove minimality and separation for T¹. Unit.Identify.Greedy.complete supplies the packing and covering invariants to Unit.Identify.count. Unit.Identify.transfer and additive handle the two-fault argument with identified leaves and explicit regular spacing. See IDENTIFIED.md. |

## Scope of the new proofs

### Repairs and conventions

* **Vertex pruning.** On the directed diamond from 0 to 3, every nonnegative threshold includes target 3. Literal zero incoming degree at all short vertices leaves no opportunity to add a second incoming edge. Whichever predecessor is chosen first, failure of that predecessor defeats the output. The repair preserves incoming edges at the target except for edges already saved. It also removes outgoing arcs from the target and incoming arcs at other marked vertices. The two-branch check is in Literal.lean.
* **Lemma 4.2.** Section 1.2 specifies consistent tie breaking. Distinguish selected shortest paths from the literal quantifier over all real-cost shortest paths. W.Trace records the actual traversals of the replacement, in reverse list order. W.Uses captures an optimal walk split at a single traversal of the fault, with both sides avoiding it. Every simple path through the fault has such a split. W.lemma42_pos assumes distinct endpoints, an existing optimal replacement, nonnegative costs, and positive cost on the fault. For the same orientation from both ends one could bypass the detour by joining prefixes. For opposite orientations the two swapped suffixes contradict optimality. The failed edge need not lie on a chosen original optimum. For the zero-cost example, Diagnostics.Zero.zero42 uses exactly the same crossing predicate. Diagnostics.Zero.secondary exhibits common secondary weights admitting 0→2→1→3 as a base optimum and 0→1→3 after deleting 2–1. The witness concerns competing paths under the original costs only. A rule selecting just one optimum is a different reading. The robust existence result uses real cost followed by hop count.
* **Lemma B.8.** Diagnostics.Ownership.interaction checks Ownership and the failure of Code on the actual pruned family together. It tests the local implication only. The finite example makes no assertion about the asymptotic terminal exponents. Unit.Ownership.iff_code makes the missing survival requirement necessary and sufficient for this particular choice of pruning and readout. Unit.Ownership.inner retains the full edge lower bound for spanners using block disjointness alone.

### From premises to graph sizes

Unit.Premise34 and Premise35 state the exact metric and power inequalities on the input core of size n. References in v1 are Bodwin, *Linear Size Distance Preservers* (B.3), and Abboud and Bodwin, *The 4/3 Additive Spanner Exponent Is Tight* (B.6 and B.8). These attributions come from v1. The earlier 3.4 and 3.5 proofs certify their inputs independently. The 3.6 supplement explicitly compares the construction with AB16. The inequalities allow constants uniform over the relevant input sizes. With F = 1+34C, Unit.family34 and family35 take the core at floor(N/F), use selectors and isolated padding, and produce exactly N vertices whenever N ≥ F(t+1) and the input is available for every n ≥ t. Unit.restrict_pad checks the fault and subgraph projection. The output edge bounds are
* N^(11p−1) ≤ (2F²)^(11p−1) |H|^(10p) for 3.4.
* N^(p+1) ≤ (2F²)^(p+1) |H|^p with N ≤ 2F β^q for 3.5.

In the conditional transfer, for a vanishing exponent loss the 3.4 input must be available for every positive p, with its own threshold. Unit.unbounded35 uses only arbitrarily large instances, avoiding interpolation between sizes. The 3.5 parameters p,q are fixed positive integers independent of graph size. The direct proofs below bypass those inputs. They do not assert every auxiliary property of B.3 or B.6.

### What disjoint ownership does imply

Given a length-L witness per demand and a positive gap, at most L distinct blocks meet a chosen witness, including its own. On any remaining subset, total incoming incidence equals total outgoing incidence. Some demand receives at most L incidences. Select it and remove all incoming and outgoing neighbors, counting the demand itself only once. Unit.thin and thin_code prove that the selected U satisfies |P| ≤ (2L−1)|U|. Only blocks of U are varied. Unit.selection36 gives a fixed graph frame and a common decoder lower bound of |U| bits, with at most three edge faults and 2β < g. Unit.selection_rate transfers polynomial error and a superlinear rate when, among the displayed hypotheses, |P|^p ≥ (2L−1)^p n^(p+1). This additional inequality is material.

Unit.Subdivision.full_b8 and dimensions construct a family directly. For every d≥2 take d² left terminals and d³ right terminals. Replace each complete bipartite edge by a private length d+2 path. Pad with isolates to exactly n=(2(d+2))^6 vertices. Each demand owns the first edge of its path. Removal increases its distance from d+2 to 3(d+2), exactly n^(1/6) higher. Every retained path survives all other removals. The terminal counts are within factors 16 and 64 of n^(1/3) and n^(1/2). All d^5 pairs are demands. In particular the printed exponents admit δ=1/6, with a sublinear number of independently addressable bits. More precisely there are 2^(d^5) choices and d^5 bits suffice. Unit.Subdivision.scope_b8 proves this exact storage upper bound for every fixed outer frame, even allowing every failure count. The public decoder can reconstruct the graph from an index, with no computational efficiency claimed. This shows that the B.8 conditions alone do not ensure a superlinear number of bits from that indexing argument. Theorem 3.6 is proved by the obstacle product in OBSTACLE.md and independently below.

### Word reads and finite checks

Probes.lean treats the complete answer function as the output of a deterministic adaptive read-only decision tree. A graph-dependent array holds m words of w bits. The program and all other information are shared. Probe.replay recovers its output from the padded sequence of returned words when every execution in the family uses at most t reads. In probes44 both wm and wt are at least k² for k≥1 and 2k≤n. Unit.probes36 proves both quantities at least |U| under the local ownership and selector hypotheses. These measure a batch of all answers. They give no such time bound per individual query.

The separate checks/repairs.py enumerates all simple paths on four vertices with each undirected edge absent or of cost 0, 1 or 2. It tests the crossing conclusion for terminals 0 and 3 and checks the secondary choices by direct enumeration. It also exhausts self-containing incidence matrices of orders one through four and verifies the selection bound by the maximum independent set. Independent queue searches check individual and simultaneous deletions in the explicit subdivision at d=2,3. Results for finite tests appear in the archive logs.

## Direct proof of Theorem 3.6

Theorem 3.6 is now unconditional in the deterministic two-sided oracle model. The proof uses a new family built for the conclusion. No existence lemma from AB16 or Bod17a is imported. All declarations in this section lie under VeryFaulty.Unit.

**Statement.** For every n ≥ 100000^1820, OracleFamily.theorem36 constructs a family on exactly n vertices, with the same two distinct terminals, and a natural tolerance β satisfying n ≤ β^1821. If a common deterministic oracle covers every family member for all sets of at most three input edge failures, with additive error bounded by β, then n^21 ≤ bits^20. The space model allows every binary string of length at most bits. The answer at each query is a threshold set. The two requirements of Approx allow two-sided error and are implied by declaring thresholds at least an estimated distance within the tolerance. Smaller additive error only strengthens these requirements. There is no conjecture about randomized decoders. The very large threshold is a sufficient one.

### Building the routes

For a parameter h, let M=h^16 and D=12. A direction a lies in the integer box [0,M)^D. A starting position consists of a point in that box and one coordinate in [0,DM²). At level i, add i times the vector (a,∑aⱼ²). For a prescribed direction a, the score 2⟨a,p⟩−z increases by ∑aⱼ² under the intended step. A different direction b loses ∑(aⱼ−bⱼ)². Parabola.strictly and off check the strict loss using natural numbers. Rank is zero below the reference score, one at the reference point, and two otherwise. Along every forward step it cannot increase. A step staying at rank one uses direction a. For fixed direction and level, the starting point is recoverable.

Take two such tracks, with separate starts and directions. A message bit is indexed by a copy c, two starts s,t and two directions a,b. All h^128 copies share the initial hubs. Final hubs retain the copy index. At each of h stages the route takes a length h+1 lane in the first coordinate, crosses a unit junction from arrival port a to departure port b, and takes another length h+1 lane in the second coordinate. Tracks.turn enables that junction exactly when a suitable bit is set. For the specified directions, injectivity determines both starts at that junction. Corridor.graph replaces each long lane by its own chain of unit edges. The result is undirected, with a single stored orientation per edge.

### Proving the gap

All left to right distances are at least L=h(2(h+1)+1) by the level label. Tracks.route realizes L when the selected bit is on. For a missing bit the potential adds a bonus between zero and h. Combine ranks by using the first rank unless it is one, then use the second rank. Combined rank zero has bonus zero, and rank greater than one has bonus h. At a rank-one hub the bonus on the designated copy is the stage index i. Other copies have bonus zero at rank one. Initial hubs are shared consistently since i=0.

At the exact junction, the designated arrival has bonus i, all other arrivals have i+1, the designated departure has i+1, and all other departures have i. Thus only the absent turn could violate the unit inequality. On long lanes the bonus cannot increase and its entire range fits within the lane length. Corridor.extend interpolates endpoint potentials to every internal vertex. The inequalities hold in both directions on every available edge. Consequently Tracks.far gives distance at least L+h even for walks with reversals and arbitrary changes of track. Tracks.code proves independent recovery of every bit under simultaneous changes of all other bits.

### Size and padding

For h ≥ 100000 the direction, start and position counts are h^192, at most h^225 and at most h^238. Tracks.bits gives exactly 144 h^960 demands. The shared sources need at most h^450 terminals and the destinations at most h^604. Tracks.core bounds the internal graph by h^800 vertices, including unused places. One selector of depth one and another of depth two with branching h^450 and h^302 cost at most h^910 vertices together with the core by Tracks.total. The queries in readBit depend on the selected demand alone and use at most three legal failed edges. Whenever 2β<h, OracleFamily.concrete therefore requires at least 144 h^960 bits.

Take t≥100000 with t^1820 ≤ n ≤ t^1821 using choose_scale. Put h=t² and β=t. The resulting graph fits n vertices. OracleFamily.extend proves that adding isolated vertices preserves the lower bound by translating queries and projecting walks. Since 1821·21 ≤ 1920·20, the required bit inequality follows. The construction and bounds apply to a common encoder and decoder for the family. A decoder for all graphs at that size must also work on this family.

### Independent finite tests

checks/tracks.py uses a separate shortest-path implementation with D=1, M=2 and two copies at h=1,2,3. For each of 512 demands per case it tests the most adverse on-message with only that bit set and the most favorable off-message with only that bit missing. Monotonicity then covers the intervening edge subsets. For h=3 it also checks eight selected demands in all 256 messages after attaching depth-one and depth-two selectors. Degree-two chains are contracted to equal-length weighted edges in the test only. The Lean graph uses unit edges throughout. The finite tests do not establish the asymptotic bound.

## Direct proofs of Theorems 3.4 and 3.5

Both results concern undirected, unweighted graphs stored with one orientation per edge. The two distinguished vertices are distinct and fixed before the preserver is chosen. FT quantifies over every subgraph that preserves their distance to within the indicated additive error after every set of at most two failed edges of the input graph. It uses all natural distance thresholds and allows disconnection. These constructions prove the existential worst-case lower bounds in v1, lines 872–880, independently of the two cited existence lemmas. No claim of historical novelty is intended.

### Packing demands into matchings

Use vectors with D integer coordinates from 0 to m−1. A squared norm has at most Dm²+1 values, so one sphere has room for R labels if (Dm²+1)R < m^D. For each center c in the box assign the sphere vector v the two labels c+v and c+(m−1)−v, coordinatewise. Each side lies in the box of width 2m. Suppose another center d can use these two labels, possibly with distinct vectors u and w. Adding the two resulting difference equations gives 2v=u+w. Equal squared norms imply u=w=v and hence d=c. Matching.strict and Matching.build verify this induced matching property and the counting argument. It isolates a copy even though many copies can touch a single external terminal.

### Exact preservation with two faults

Tangent uses one matching label per group (a,z), with 0≤a<h and 0≤z<h³. Attach an extra digit r to the left label and s to the right, each in [0,h). Write x=hr+s. In the copy for c the nominated walk at stage i runs through

    (i, x+ia, z+2ax+ia²),   0≤i≤h.

There are two more unit edges, one entering and one exiting the copy. The stage and first-coordinate increment recover i and a from an internal edge. Then x, z, r, s are determined. Tangent.inj counts h⁷ distinct internal edges per copy. Only O(h⁶) vertices per copy are needed. The two digits let h² different paths share just h terminals per side within a group.

To see why a missing edge matters, the layer label forces a walk of length h+2 to move forward throughout. Both terminal labels force the same center and group. At level i the value Y+i a²−2aX is z on every intended point of that group. A step with direction b increases this score by (b−a)². Both endpoints must have score z, so only direction a can occur. Then the initial first coordinate is unchanged after subtracting ia, and the two terminal digits force exactly x=hr+s. Tangent.forward makes this argument local after deleting any designated edge. Its reachable set overestimate tracks the row, the possible column and whether the walk has passed the deleted stage. Tangent.blocked adds one to the layer potential outside that set. This gives a unit Lipschitz bound for all walks including reversals.

For every positive integer p take h=t^(10p), m=t and D=40p+4. For sufficiently large t the sphere accommodates h⁴ labels and (2t)^D ≤ t^(40p+5). Tangent.pack uses one depth-one selector per side and forces t^(110p+4) internal edges. Tangent.fits bounds the assembled size by t^(100p+11). For every sufficiently large n choose t with t^(100p+11) ≤ n ≤ t^(100p+12). Adding isolated vertices preserves the lower bound. The comparison (100p+12)(11p−1) ≤ (110p+4)10p gives Unit.theorem34. For each p and all sufficiently large n every admissible H satisfies n^(11p−1) ≤ |H|^(10p). Thus the loss 1/(10p) can be made arbitrarily small, with a threshold depending on p.

### Polynomial additive tolerance with two faults

Retain the full two-track graph of the three-fault construction, with all bits on. Use one matching label per route, including its internal copy index. For each matching center install a separate copy of that graph. Connect each external label to its assigned endpoint by a private chain of length g+1. The two outer selectors now both have depth one. The extra matching layer is essential to this proof. Simply shortening the original destination selector would give too many leaves.

Tracks.lost examines deletion of all designated turns in a consecutive window of g stages. Its bonus is the stage counter minus the window start, clipped to [0,g], on the intended track. The unit inequalities hold even with all turns outside the window present. A walk loses at least g steps. Therefore at least one distinct turn must be retained for each disjoint window of each demand. Tracks.exclusive and Tracks.rich count these edges. Bundle.small chooses a sparse copy. Bundle.shield extends its distance potential across all the other copies and private chains. A different center touching the selected left terminal cannot touch the selected right terminal, so its potential needs only a constant offset of zero or g. This protects the gap even against walks switching copies at an external terminal. Unit.theorem35_transfer then uses at most one failed edge per selector.

Take h=t^16, g=t² and tolerance β=t. There are 144h^960 routes and at most h^800 vertices in each two-track graph. Each route requires at least t^14 turns. For m=t and D=15364 the sphere has enough vectors once t ≥ 2^15364+3000000. There are t^15364 matching centers. Bundle.fits includes the chains and both selectors in a total budget of t^30733 vertices, while Bundle.concrete forces at least t^30738 edges. Choose t with t^30733 ≤ n ≤ t^30734 and pad. Since 30734·10001 ≤ 30738·10000, Unit.theorem35 proves n^10001 ≤ |H|^10000 and n ≤ β^30734 for every n ≥ u^30733 with u ≥ 2^15364+3000000. The integer tolerance covers the printed real tolerance n^(1/30734). These exponents and thresholds are sufficient and are not optimized.

### Independent checks and scope

checks/pairs.py computes undirected shortest paths without using the Lean potentials. It checks interacting centers from binary spheres. At h=2 it tests all 512 designated internal edge omissions with the two selectors. At h=3 it verifies uniqueness for all 2916 nominated terminal pairs in the exact core. At h=4 and g=2 it checks 192 window deletions across 64 assignments of the additive construction, including overlapping windows. This last test uses a smaller set of starts, one internal copy, and only lanes supporting a route. Private degree-two chains are contracted to equal-length weighted edges in these finite searches. Tests are separate from the asymptotic proofs.

The statements used here require many individually forced internal edges for 3.4 and a gap in some demand of any sufficiently sparse subgraph for 3.5. The Auxiliary extension below handles every edge by pruning and enforces B.6’s common δ by adjusting terminal counts. The proofs target the printed main theorems directly. The B.8 examples concern an inference about the cited assumptions. They do not contradict any of the three lower bounds.

## Original auxiliary statements B.3 and B.6

The separate Auxiliary aggregate imports the 56 Lean modules of the Pairs checkpoint. All those source files remain byte-identical. The digest of the predecessor archive is 30ba5f4372cab6a64f68bafed1df70343f66c5afd4720e278080937d26a8d443. From this paper directory run `sha256sum -c checks/PAIRS-SHA256` to compare its module hashes. The declarations below are in VeryFaulty.Unit.Appendix.

### B.3 · One family and every edge

The pinned extraction, L1540–1547, asks for all n, a bipartite graph, disjoint equal terminal sets of order √n, a common lower distance L and an indispensable shortest-path witness per edge. The edge count is Ω(n^(11/10−o(1))). The outer existential in lemmaB3 selects a single graph family before the loss parameter. At every n the graph has exactly n vertices, a Boolean bipartition, disjoint terminal sets with identical cardinality, and the Forced property. The asymptotic size inequalities hold for every sufficiently large n. A finite initial segment can use empty edge and terminal sets. Neither Θ nor Ω requires a positive lower estimate at n=0 or n=1.

Start with Tangent.inner. Its layer parity witnesses bipartiteness. Exact.sizes proves enough space to add isolated vertices and bring both terminal sets to exactly floor(√n). Core.hard_pad projects any subgraph to its old edges and uses a potential to check separation for new terminals. Unreachable cross pairs satisfy the stated lower distance. No terminal is required to take part in a demand.

Core.prune minimizes edge count among subgraphs preserving every originally length-L terminal pair. The hard-instance bound applies even to this minimum. If an edge could be deleted while keeping all these pairs at L, the minimum would be smaller. Thus each surviving edge, including any surviving connector, is unavoidable on every shortest walk for a witnessing pair. This proof does not presume that the unpruned connectors are all indispensable.

Exact.at_loss builds witnesses for each positive integer p. Theorem best maximizes edge count among admissible floor-size instances separately at each n. A bounded maximum exists since a graph has at most n² stored edges. Consequently the same family works for every p. Eventually n^(11p−1) ≤ |E|^(10p) for each p, and the loss 1/(10p) tends to zero. This is the integer-power formulation of the asymptotic bound.

### B.6 · One exponent for both requirements

The pinned extraction, L1640–1649 and footnote L1671–1672, requires the same δ in the exponent 1/2−δ on terminal size and the strict distance gap above n^δ. Here ε=1/20000 and δ=1/30734. Additive.Sized says d^30734 ≤ n^15366 < (d+1)^30734. Hence both terminal sets have cardinality exactly floor(n^(1/2−δ)), since 15366/30734 = 1/2−1/30734. The sets are disjoint.

Additive.raw takes the matching construction before attaching the selectors. For sufficiently large t its size is at most t^30733, its side count is (2t)^15364, its gap is t², and its sparse threshold is t^30738. Additive.build chooses t with t^30734 ≤ n ≤ t^30735. The raw graph occupies at most half the target size. Enlarging the terminal sets and adding isolated vertices leaves the gap intact. The inequalities 30735 < 2·30734 and 30735·20001 ≤ 30738·20000 give a strictly larger gap and the required edge threshold.

Core.P is the set of all terminal pairs with an original length-L walk. It is fixed by the input graph. Every one of its distances equals L and every cross distance is at least L. Core.Conditions quantifies over every subgraph H with |H|^20000 < n^20001. For some pair in P, every H-walk of length a satisfies n < (a−L)^30734. Disconnection also meets this condition. This strict, pointwise edge threshold is sufficient for little-o. The separate theorem sparse_failure quantifies over sequences of subgraphs using the integer formulation of little-o, and proves the failure for all sufficiently large sizes.

### Relation to the main results

Theorem supply34 uses lemmaB3. Theorem supply35 uses the stronger estimates inside Additive.build, which also proves the existence needed by lemmaB6. Both reindex the terminal sets by finite ordinals and supply Premise34 p 4 n and Premise35 20000 30735 4 n for all sufficiently large n. The latter uses β=t and n ≤ β^30735 for the selector transfer. The original B.6 conclusion itself uses δ=1/30734. The already verified direct Theorems 3.4, 3.5 and 3.6 are unchanged. The B.8 examples still diagnose a distinct issue about simultaneous deletions. They do not contradict B.3 or B.6. These are independent constructions for the pinned statements. The cited papers and their original proofs have not been verified here.

### Independent bounded searches

checks/appendix.py enumerates all 1,024 simple graphs on five vertices and tests pruning on the 996 with a finite cross distance. It checks every one of 256 edge deletions in a small tangent graph, including its connectors and unused terminals. An additive unit graph with four fixed demands and 16 turns is tested on all 11,440 seven-turn subsets, retaining every other edge. Smaller retained sets are covered by monotonicity. These finite searches check the mechanisms. The asymptotic claims rely on the Lean proofs.
