# Bridge Girth v4 source crosswalk

[Exact v4 PDF](https://arxiv.org/pdf/2212.11944v4), 68 PDF pages. The page column uses printed numbers. The link goes to the corresponding PDF page. L is the zero-based line index of the opening identifier in the 5,047-line searchable PDF extraction. Boundary lines sometimes join a preceding footer to a new page. The index covers 83 results including hypotheses and conjectures, 33 definitions, 9 figures and 3 tables. It is a dependency inventory, not a certification of every result.

Use A and B for the corrected ordinary and ordered infinite endpoints. U denotes the original ordinary test. “Checked” identifies Lean proofs at the hypotheses shown. “Reduction” identifies the implication proved. “Paper” marks mathematical deductions in the supporting notes. “Replacement” means the proof uses a different intermediate argument. Earlier erroneous proof steps are not asserted. External results, assumptions and conjectures are labeled separately.

See [corrections](CORRECTIONS.md), [feasible domains](FEASIBILITY.md), [binary cut](BINARY.md), [proof assembly](ASSEMBLY.md), [source deductions](SOURCE.md) and [construction details](DETAILS.md). In the evidence column a file stem locates a Lean module and the following name locates a declaration within it.

## Numbered results

| Source | Page | L | Status | Evidence or dependency |
|---|---:|---:|---|---|
| [Theorem 1](https://arxiv.org/pdf/2212.11944v4#page=4) | 2 | 157 | Background | Multiplicative spanner relation [11]. External. See also T69. |
| [Theorem 2](https://arxiv.org/pdf/2212.11944v4#page=6) | 4 | 276 | Checked A | Same as T37. Definition 11 enforces p≤n² and the multiplicative assertion needs n≥2. |
| [Corollary 3](https://arxiv.org/pdf/2212.11944v4#page=7) | 5 | 358 | Reduction | RP≤3A from T37 and [SamplingFinal.theorem14](Proofs/SamplingFinal.lean) on A via [FiniteScope.ordinaryAll](Proofs/FiniteScope.lean). |
| [Theorem 4](https://arxiv.org/pdf/2212.11944v4#page=8) | 6 | 436 | Checked B | [StrongCore.theorem32](Proofs/StrongCore.lean) and [DPUniform.theorem4Upper](Proofs/DPUniform.lean) under attained-distance and scale hypotheses. |
| [Theorem 5](https://arxiv.org/pdf/2212.11944v4#page=9) | 7 | 492 | Checked reduction | [ProductFinal.theorem5](Proofs/ProductFinal.lean) and [LPFactor.paper](Proofs/LPFactor.lean) on all simple paths. External C41 with d=2 gives the polynomial corollary. |
| [Theorem 6](https://arxiv.org/pdf/2212.11944v4#page=9) | 7 | 515 | Checked reduction | [PathsGap.theorem6](Proofs/PathsGap.lean) and [FlowFinal.theorem6](Proofs/FlowFinal.lean) for every fixed multiple of M(n) and the direct peak under the two eventual external estimates. |
| [Theorem 7](https://arxiv.org/pdf/2212.11944v4#page=10) | 8 | 611 | Checked | [FiniteUpper.theorem7](Proofs/FiniteUpper.lean) under Bertrand, both modes under approved subsystem reachability. See L13 on unspecified cuts. |
| [Theorem 8](https://arxiv.org/pdf/2212.11944v4#page=11) | 9 | 665 | Checked | [SamplingFinal.theorem8](Proofs/SamplingFinal.lean) and [FiniteScope.theorem8_14](Proofs/FiniteScope.lean). |
| [Conjecture 9](https://arxiv.org/pdf/2212.11944v4#page=12) | 10 | 741 | Conjecture | Use reachability-closed finite quantities on the left and A, B at infinity. Theorem 51 is conditional. |
| [Lemma 10](https://arxiv.org/pdf/2212.11944v4#page=15) | 13 | 890 | Checked | [FiniteReach.extremal](Proofs/FiniteReach.lean) for every finite cutoff on the starting system. [OffBase.regularize](Proofs/OffBase.lean) and [StrongClean.regularize](Proofs/StrongClean.lean) for infinity. |
| [Theorem 11](https://arxiv.org/pdf/2212.11944v4#page=16) | 14 | 908 | Checked | [PolyBound.theorem11](Proofs/PolyBound.lean) and [FiniteUpper.theorem7](Proofs/FiniteUpper.lean) under Bertrand. The existential construction uses a specified admissible cut. |
| [Lemma 12](https://arxiv.org/pdf/2212.11944v4#page=16) | 14 | 979 | Checked identities | [PolyDerivative.equal](Proofs/PolyDerivative.lean), reverse and lemma12 give secant equality, reflection of slopes and injectivity. Reflection reverses the circular order. |
| [Lemma 13](https://arxiv.org/pdf/2212.11944v4#page=17) | 15 | 1095 | Checked | [CircularCuts.slots](Proofs/CircularCuts.lean) and arbitraryCuts for arbitrary ties and odd-prime cuts, q=2 corrected. [PolyStart.originalSize](Proofs/PolyStart.lean) provides the construction. [Approved text](BINARY.md). |
| [Theorem 14](https://arxiv.org/pdf/2212.11944v4#page=18) | 16 | 1164 | Checked | [SamplingFinal.theorem14](Proofs/SamplingFinal.lean) proves the printed bound for every printed ordinary input. FiniteScope transfers to the approved class. |
| [Lemma 15](https://arxiv.org/pdf/2212.11944v4#page=18) | 16 | 1186 | Replacement | [SampleMoment.momentCap](Proofs/SampleMoment.lean) gives the needed second-moment inequality. |
| [Lemma 16](https://arxiv.org/pdf/2212.11944v4#page=19) | 17 | 1209 | Replacement | [SampleDyadic.trivialBound](Proofs/SampleDyadic.lean) controls the short rows. |
| [Lemma 17](https://arxiv.org/pdf/2212.11944v4#page=19) | 17 | 1234 | Replacement | [SampleDyadic.band](Proofs/SampleDyadic.lean) applies T80 to a length class. |
| [Lemma 18](https://arxiv.org/pdf/2212.11944v4#page=20) | 18 | 1385 | Replacement | [SampleDyadic.dyadic](Proofs/SampleDyadic.lean) bounds the geometric sum. |
| [Lemma 19](https://arxiv.org/pdf/2212.11944v4#page=20) | 18 | 1424 | Replacement | [SampleMoment.radius](Proofs/SampleMoment.lean) and momentCap handle the intermediate lengths. |
| [Lemma 20](https://arxiv.org/pdf/2212.11944v4#page=21) | 19 | 1518 | Checked | [Thinning.System](Proofs/Thinning.lean).halfKeep and [Thinning.Free](Proofs/Thinning.lean).restrictTo, with the natural padding convention. No 2-cycles after thinning. |
| [Lemma 21](https://arxiv.org/pdf/2212.11944v4#page=22) | 20 | 1637 | Replacement | [SampleVolume.volume](Proofs/SampleVolume.lean) and [SampleMass.witnessMass](Proofs/SampleMass.lean) control support and witness mass directly. |
| [Lemma 22](https://arxiv.org/pdf/2212.11944v4#page=23) | 21 | 1692 | Paper | Source notes give disjoint off-base windows for h≥3 and T80 for bounded heights. [SampleScales.alternative](Proofs/SampleScales.lean) also bypasses L22. |
| [Lemma 23](https://arxiv.org/pdf/2212.11944v4#page=25) | 23 | 1836 | Checked count | [SourceWitness.upper23](Proofs/SourceWitness.lean) and compare23 use the original unoriented R. [SampleMass.witnessMass](Proofs/SampleMass.lean) supplies the strict lower count. |
| [Lemma 24](https://arxiv.org/pdf/2212.11944v4#page=25) | 23 | 1886 | Paper | Split each cell into the two orientations and the diagonal as in the source notes. [ForwardPairs.strict](Proofs/ForwardPairs.lean) checks the strict comparison step. |
| [Lemma 25](https://arxiv.org/pdf/2212.11944v4#page=26) | 24 | 1972 | Checked core | [SourceMoment.lemma25](Proofs/SourceMoment.lean) with literal R and large-mean regime. See the sample inclusion, expectation and threshold conversion in the source notes. |
| [Lemma 26](https://arxiv.org/pdf/2212.11944v4#page=26) | 24 | 2039 | Reduction | Source notes derive the displayed alternatives. SampleBalance and [SampleScales.finish](Proofs/SampleScales.lean) verify direct exponent balancing for T14. |
| [Theorem 27](https://arxiv.org/pdf/2212.11944v4#page=28) | 26 | 2277 | Checked reduction | [MatchingBlocks.theorem27](Proofs/MatchingBlocks.lean) gives A≤54M(p)+4n for p≥2. One-row case elementary. External induced-matching estimate. |
| [Theorem 28](https://arxiv.org/pdf/2212.11944v4#page=28) | 26 | 2317 | Checked B | [StrongBounds.theorem28](Proofs/StrongBounds.lean). Uses the acyclic ordered bound. |
| [Theorem 29](https://arxiv.org/pdf/2212.11944v4#page=29) | 27 | 2343 | Checked B | [StrongBounds.theorem29](Proofs/StrongBounds.lean). The slope construction passes the earlier-only test. |
| [Hypothesis 30](https://arxiv.org/pdf/2212.11944v4#page=30) | 28 | 2451 | External | [OriginPolicy.CycleHypothesis](Proofs/OriginPolicy.lean) for growing ordered cycles only. [StrongHypothesis.obstruction](Proofs/StrongHypothesis.lean) rules out the printed generalization. |
| [Theorem 31](https://arxiv.org/pdf/2212.11944v4#page=30) | 28 | 2467 | Conditional | [OriginPolicy.theorem31](Proofs/OriginPolicy.lean) checks the cubed inequality under the approved uniform external premise. |
| [Theorem 32](https://arxiv.org/pdf/2212.11944v4#page=31) | 29 | 2525 | Checked B | [StrongCore.theorem32](Proofs/StrongCore.lean) with DenseScale, attained distances and the demand cap. |
| [Lemma 33](https://arxiv.org/pdf/2212.11944v4#page=31) | 29 | 2551 | Checked | [IndExtremal.lemma33](Proofs/IndExtremal.lean), [IndPad.sharp33](Proofs/IndPad.lean) for ≤p demands under scalar conditions. Distinguish from L38. |
| [Lemma 34](https://arxiv.org/pdf/2212.11944v4#page=32) | 30 | 2613 | Checked | [DPUniform.lemma34](Proofs/DPUniform.lean) for attained distances. |
| [Lemma 35](https://arxiv.org/pdf/2212.11944v4#page=33) | 31 | 2618 | Checked B | [StrongCore.lemma35](Proofs/StrongCore.lean). Uses transitive order of earlier rows. |
| [Theorem 36](https://arxiv.org/pdf/2212.11944v4#page=33) | 31 | 2659 | Checked | [WeightedFinal.theorem36](Proofs/WeightedFinal.lean) proves DP≤10 SPO and SPO≤20(floor(log₂ n)+1) DP under DenseScale, Translations, attained distances and the demand cap. |
| [Theorem 37](https://arxiv.org/pdf/2212.11944v4#page=34) | 32 | 2713 | Checked A | [OffUpper.theorem37](Proofs/OffUpper.lean) on n≥2 and 1≤p≤n². No reliance on L38. |
| [Lemma 38](https://arxiv.org/pdf/2212.11944v4#page=34) | 32 | 2722 | Checked A | [OriginNetwork.lemma38](Proofs/OriginNetwork.lean) with at most p independent nontrivial demands and at least RP/5 necessary edges. OffOracle refutes the printed exact claim. |
| [Lemma 39](https://arxiv.org/pdf/2212.11944v4#page=35) | 33 | 2781 | Checked | [OffUpper.upper](Proofs/OffUpper.lean) and theorem37 imply RP≤3A≤3U, including for the original ordinary parameter. |
| [Lemma 40](https://arxiv.org/pdf/2212.11944v4#page=35) | 33 | 2788 | Checked A | [OffLower.lower](Proofs/OffLower.lean) and pairs absorb +p. No implication for U in this direction. |
| [Corollary 41](https://arxiv.org/pdf/2212.11944v4#page=36) | 34 | 2802 | Checked reduction | [MatchingTransfer.corollary41](Proofs/MatchingTransfer.lean) transfers the cited external RP bound with exponents cleared. Includes p≥n². |
| [Corollary 42](https://arxiv.org/pdf/2212.11944v4#page=36) | 34 | 2817 | Checked A | [OffBase.corollary42](Proofs/OffBase.lean), all positive n,p. Acyclic representative ≥A/2. Original U comparison unresolved. |
| [Theorem 43](https://arxiv.org/pdf/2212.11944v4#page=37) | 35 | 2854 | Checked | [BitUpper.theorem43](Proofs/BitUpper.lean), both bit inequalities in the deterministic oracle model. Use the stated demand cap. |
| [Theorem 44](https://arxiv.org/pdf/2212.11944v4#page=37) | 35 | 2879 | Checked B | [StrongCore.theorem44](Proofs/StrongCore.lean) with approved n≥2, 1≤p≤n². |
| [Lemma 45](https://arxiv.org/pdf/2212.11944v4#page=37) | 35 | 2885 | Checked B | [StrongCore.lemma45](Proofs/StrongCore.lean) and lemma45Force in the approved regime. |
| [Lemma 46](https://arxiv.org/pdf/2212.11944v4#page=37) | 35 | 2904 | Checked B | [StrongRecord.firstTailRecord](Proofs/StrongRecord.lean) and [StrongCore.lemma46](Proofs/StrongCore.lean) include empty rounds, accounting for exactly p extra incidences. |
| [Corollary 47](https://arxiv.org/pdf/2212.11944v4#page=38) | 36 | 2936 | Checked B | [StrongCore.corollary47](Proofs/StrongCore.lean), all positive n,p including p>n². |
| [Theorem 48](https://arxiv.org/pdf/2212.11944v4#page=38) | 36 | 2970 | Checked A | [OriginPolicy.theorem48](Proofs/OriginPolicy.lean) gives A≤8hp for approved D19. |
| [Theorem 49](https://arxiv.org/pdf/2212.11944v4#page=39) | 37 | 3029 | Checked B | [OriginPolicy.theorem49](Proofs/OriginPolicy.lean) gives B≤15ph for approved D20 with scale and translation hypotheses. |
| [Lemma 50](https://arxiv.org/pdf/2212.11944v4#page=40) | 38 | 3075 | Checked range | [EndpointTransfer.lemma50](Proofs/EndpointTransfer.lean) for approved finite optima, n≥2, 1≤p≤n², stretch 2pk/T≥1. Uses the positive integer subclass. See D21. |
| [Theorem 51](https://arxiv.org/pdf/2212.11944v4#page=40) | 38 | 3109 | Conditional | [EndpointTransfer.ordinary51](Proofs/EndpointTransfer.lean) and [Matching51.orderedMatching](Proofs/Matching51.lean) for corrected optima using M(r)=o(r²). Global comparison premise already fails at stretch two. |
| [Theorem 52](https://arxiv.org/pdf/2212.11944v4#page=41) | 39 | 3173 | Checked reduction | [NetworkBoth.construct](Proofs/NetworkBoth.lean) and [ProductFinal.theorem52](Proofs/ProductFinal.lean). [LPCatalogue.finiteColumns](Proofs/LPCatalogue.lean), [LPIsolates.support](Proofs/LPIsolates.lean), [LPFactor.paper](Proofs/LPFactor.lean) for complete optimal path flows. |
| [Lemma 53](https://arxiv.org/pdf/2212.11944v4#page=42) | 40 | 3202 | External | Cited [37]. Direct edge proofs bypass the vertex reduction. Corrected footnote 16 excludes terminal-only paths. See [VertexTerminals.footnote16](Proofs/VertexTerminals.lean) and [ApprovedInputs.cutDomains](Proofs/ApprovedInputs.lean). |
| [Lemma 54](https://arxiv.org/pdf/2212.11944v4#page=42) | 40 | 3235 | Replacement | [ProductColor.assign](Proofs/ProductColor.lean) and [ProductCover.cover](Proofs/ProductCover.lean) give nearly equal nonempty groups and half coverage. Large-group count by averaging. |
| [Observation 55](https://arxiv.org/pdf/2212.11944v4#page=43) | 41 | 3299 | Checked A | [OffCanonical.canonical](Proofs/OffCanonical.lean) and [OriginProduct.observation55](Proofs/OriginProduct.lean). Choose the DAG before cleaning and allow all row positions at the private terminals. |
| [Observation 56](https://arxiv.org/pdf/2212.11944v4#page=43) | 41 | 3373 | Reduction | Layer separation forces a canonical route to use one vertex per layer. Complete connectors and [DrawFinal.scale57](Proofs/DrawFinal.lean) ensure simultaneous survival outside the exceptional groups. |
| [Lemma 57](https://arxiv.org/pdf/2212.11944v4#page=44) | 42 | 3380 | Checked | [DrawFinal.lemma57](Proofs/DrawFinal.lean) and scale57 prove failure probability ≤2^(−d) with integer layer sizes, approved 0<ε<1. LayerRobust supplies deterministic existence. |
| [Claim 58](https://arxiv.org/pdf/2212.11944v4#page=44) | 42 | 3468 | Checked | [ProductArc.claim58](Proofs/ProductArc.lean) gives exact length in nonterminals under DAG, separation and disjoint layers. |
| [Claim 59](https://arxiv.org/pdf/2212.11944v4#page=45) | 43 | 3491 | Checked | [ProductCount.lost](Proofs/ProductCount.lean) bounds all lost group-vertex pairs, including the heavy fibers. |
| [Claim 60](https://arxiv.org/pdf/2212.11944v4#page=45) | 43 | 3502 | Checked | [ProductColor.assign](Proofs/ProductColor.lean) supplies the initial division, [ProductCover.cover](Proofs/ProductCover.lean) gives coverage at least half the product size. |
| [Claim 61](https://arxiv.org/pdf/2212.11944v4#page=45) | 43 | 3512 | Reduction | [ProductCount.survival](Proofs/ProductCount.lean) combines the two cardinality losses directly without introducing J. |
| [Claim 62](https://arxiv.org/pdf/2212.11944v4#page=45) | 43 | 3537 | Reduction | [ProductCount.productive](Proofs/ProductCount.lean) counts sufficient rows globally instead of group by group. |
| [Lemma 63](https://arxiv.org/pdf/2212.11944v4#page=46) | 44 | 3582 | Checked route | [OriginProduct.lemma63](Proofs/OriginProduct.lean) verifies arbitrary surviving positions, including one layer. [ProductCount.cutLower](Proofs/ProductCount.lean) checks aggregate inequality. |
| [Theorem 64](https://arxiv.org/pdf/2212.11944v4#page=47) | 45 | 3739 | Checked reduction | [ProductFinal.theorem64](Proofs/ProductFinal.lean) with residual projection. [ProductDual.concurrent](Proofs/ProductDual.lean), [LPFactor.paper](Proofs/LPFactor.lean) for optimal concurrent flows with unit shared edge capacities and exact vertex count. |
| [Theorem 65](https://arxiv.org/pdf/2212.11944v4#page=48) | 46 | 3789 | Checked reduction | [FlowFinal.theorem65](Proofs/FlowFinal.lean) and [PathsGap.exactGap](Proofs/PathsGap.lean) give simple path LP and integral comparison with exact padding. Fixed multiples of the threshold include small p. |
| [Claim 66](https://arxiv.org/pdf/2212.11944v4#page=49) | 47 | 3820 | Checked transfer | [JoinGap.claim66](Proofs/JoinGap.lean) plus [Weighted66.support66](Proofs/Weighted66.lean), price66, buy66 and low66 for arbitrary flow weights and unit nonterminal charges. Free terminals have capacity one. |
| [Lemma 67](https://arxiv.org/pdf/2212.11944v4#page=49) | 47 | 3848 | Checked | [FiniteReach.extremal](Proofs/FiniteReach.lean) for every finite cutoff. [OriginEndpoint.sourceDag](Proofs/OriginEndpoint.lean) for the ordinary infinite endpoint. |
| [Lemma 68](https://arxiv.org/pdf/2212.11944v4#page=50) | 48 | 3891 | Checked A | [TerminalG.lemma68](Proofs/TerminalG.lean), [Serving68.serves68](Proofs/Serving68.lean) and starts68 on the selected acyclic source system. Distinct successors for H>2^20. Source cardinality in L67. |
| [Theorem 69](https://arxiv.org/pdf/2212.11944v4#page=57) | 55 | 4200 | Background | Reprise of the multiplicative spanner relation. External [11]. |
| [Theorem 70](https://arxiv.org/pdf/2212.11944v4#page=57) | 55 | 4222 | Background | Ordinary Moore estimate. External. |
| [Theorem 71](https://arxiv.org/pdf/2212.11944v4#page=58) | 56 | 4268 | Background | Weighted girth and spanner lightness. External [50]. |
| [Theorem 72](https://arxiv.org/pdf/2212.11944v4#page=59) | 57 | 4287 | Background | Balanced bipartite girth comparison. External. |
| [Theorem 73](https://arxiv.org/pdf/2212.11944v4#page=59) | 57 | 4313 | Background | Bipartite Moore estimates. External. |
| [Theorem 74](https://arxiv.org/pdf/2212.11944v4#page=61) | 59 | 4412 | Background | Set-system/incidence-graph correspondence. No change. |
| [Lemma 75](https://arxiv.org/pdf/2212.11944v4#page=61) | 59 | 4425 | Checked | [FiniteScope.lemma75](Proofs/FiniteScope.lean) at all finite girth thresholds under approved T≥max(n,p) and positivity. |
| [Lemma 76](https://arxiv.org/pdf/2212.11944v4#page=62) | 60 | 4477 | Checked | [KeepBudget.lemma76](Proofs/KeepBudget.lean) and subsample, integer budgets a,b with a b T≤n p U for either mode. Round up to recover the fraction. |
| [Lemma 77](https://arxiv.org/pdf/2212.11944v4#page=64) | 62 | 4715 | Checked | [FiniteScope.lemma77](Proofs/FiniteScope.lean) under the same approved hypotheses as L75, all finite thresholds. |
| [Theorem 78](https://arxiv.org/pdf/2212.11944v4#page=66) | 64 | 4836 | Checked | [CountRows.rowBound](Proofs/CountRows.lean) and [FiniteUpper.upper](Proofs/FiniteUpper.lean), obtained by counting vertex pairs. |
| [Theorem 79](https://arxiv.org/pdf/2212.11944v4#page=66) | 64 | 4874 | Checked | [CountRows.colBound](Proofs/CountRows.lean) and [FiniteUpper.upper](Proofs/FiniteUpper.lean), obtained by counting row triples. |
| [Theorem 80](https://arxiv.org/pdf/2212.11944v4#page=66) | 64 | 4921 | Checked | [OrdinaryComparison.theorem80](Proofs/OrdinaryComparison.lean) and baseline cases supply the finite O((np)^(2/3)+n+p) estimate. |
| [Theorem 81](https://arxiv.org/pdf/2212.11944v4#page=67) | 65 | 4978 | Checked reduction | RowsBound and [MatchingBlocks.corollary82](Proofs/MatchingBlocks.lean) give ≤27M(n)+2p for n≥2. |
| [Corollary 82](https://arxiv.org/pdf/2212.11944v4#page=68) | 66 | 5017 | Checked reduction | Same as T81, with external induced-matching estimate. Additive +p approved. |
| [Theorem 83](https://arxiv.org/pdf/2212.11944v4#page=68) | 66 | 5026 | Checked reduction | [ThirdCutoff.theorem83](Proofs/ThirdCutoff.lean) constructs both Starting witnesses from every bipartite table without 4- or 6-cycles. Use [102] at the indicated ratios and T80 for the ordinary upper bound. |

## Definitions

| Source | Page | L | Subject | Verification scope |
|---|---:|---:|---|---|
| [Definition 1](https://arxiv.org/pdf/2212.11944v4#page=4) | 2 | 151 | Spanners | Background for T1. |
| [Definition 2](https://arxiv.org/pdf/2212.11944v4#page=4) | 2 | 154 | Graph girth | Background for T1. |
| [Definition 3](https://arxiv.org/pdf/2212.11944v4#page=4) | 2 | 168 | Bipartite girth | T27 uses incidence graph girth >6 for acyclic bridge girth >3. |
| [Definition 4](https://arxiv.org/pdf/2212.11944v4#page=4) | 2 | 176 | Set systems | Background. |
| [Definition 5](https://arxiv.org/pdf/2212.11944v4#page=4) | 2 | 181 | Set-system girth | Background. |
| [Definition 6](https://arxiv.org/pdf/2212.11944v4#page=5) | 3 | 194 | Path systems | Simple sequences, distinct occurrences, incidence length. Empty rows may be refilled for extrema. |
| [Definition 7](https://arxiv.org/pdf/2212.11944v4#page=5) | 3 | 202 | Bridges | Distinct vertices and distinct labels at every finite cutoff, unchanged. |
| [Definition 8](https://arxiv.org/pdf/2212.11944v4#page=5) | 3 | 211 | Approved | Original budget, any sequence of subsystem moves including splitting, no reachable bridge of size ≤k. Ordinary infinity A. |
| [Definition 9](https://arxiv.org/pdf/2212.11944v4#page=5) | 3 | 217 | Ordered bridges | Individual bridges use distinct paths. Compare using strictly earlier original parent tags. |
| [Definition 10](https://arxiv.org/pdf/2212.11944v4#page=5) | 3 | 221 | Approved | Same reachability closure, inherited order tags, ordered infinity B. Ordinary ≤ ordered by inclusion. |
| [Definition 11](https://arxiv.org/pdf/2212.11944v4#page=6) | 4 | 266 | Reachability preservers | [OffLower.Value](Proofs/OffLower.lean), directed, distinct demands, unreachable pairs impose no obligation. |
| [Definition 12](https://arxiv.org/pdf/2212.11944v4#page=8) | 6 | 430 | Distance preservers | Scalar model in DPWalk and DPUniform. Use attained distances. |
| [Definition 13](https://arxiv.org/pdf/2212.11944v4#page=9) | 7 | 483 | Multicut gap | [FeasibleInputs.multicut](Proofs/FeasibleInputs.lean). See D22. |
| [Definition 14](https://arxiv.org/pdf/2212.11944v4#page=31) | 29 | 2531 | Distance independence | IndUnique, IndWitness. At most p in L33. |
| [Definition 15](https://arxiv.org/pdf/2212.11944v4#page=33) | 31 | 2650 | Shortest path oracles | T36. Distinct from unweighted T43. |
| [Definition 16](https://arxiv.org/pdf/2212.11944v4#page=34) | 32 | 2719 | Reachability independence | L38 counterexample in OffOracle. |
| [Definition 17](https://arxiv.org/pdf/2212.11944v4#page=36) | 34 | 2845 | Path oracles | [BitUpper.Exact](Proofs/BitUpper.lean) and Minimum, fixed decoder, simple paths or no path. |
| [Definition 18](https://arxiv.org/pdf/2212.11944v4#page=37) | 35 | 2863 | Online RP | OnlineGame, [OnlineDag.GameValue](Proofs/OnlineDag.lean). p rounds, no distinctness assumption needed. |
| [Definition 19](https://arxiv.org/pdf/2212.11944v4#page=38) | 36 | 2962 | Shortcut sets | [OriginPolicy.D19](Proofs/OriginPolicy.lean) with at most p distinct eligible reachable ordered pairs. |
| [Definition 20](https://arxiv.org/pdf/2212.11944v4#page=39) | 37 | 3007 | Exact hopsets | [OriginPolicy.D20](Proofs/OriginPolicy.lean) with attained finite distances and at most p distinct eligible pairs. |
| [Definition 21](https://arxiv.org/pdf/2212.11944v4#page=40) | 38 | 3070 | Approximate distance | [FeasibleInputs.possible](Proofs/FeasibleInputs.lean) and singleArc. A negative attained demanded distance is infeasible when stretch exceeds one. |
| [Definition 22](https://arxiv.org/pdf/2212.11944v4#page=41) | 39 | 3168 | Multicut gap | [FeasibleInputs.multicut](Proofs/FeasibleInputs.lean) excludes diagonal demands. [LPFactor.Guarantee](Proofs/LPFactor.lean) and [ProductFinal.theorem52](Proofs/ProductFinal.lean) use the feasible family. |
| [Definition 23](https://arxiv.org/pdf/2212.11944v4#page=47) | 45 | 3733 | Sparsest cut | Use nonempty off-diagonal demands and a positive denominator. See [FeasibleInputs.sparse](Proofs/FeasibleInputs.lean). [ProductFinal.theorem64](Proofs/ProductFinal.lean) uses this family. |
| [Definition 24](https://arxiv.org/pdf/2212.11944v4#page=48) | 46 | 3785 | DSF gap | Approved commodity and edge-specific path loads. [FeasibleInputs.steiner](Proofs/FeasibleInputs.lean) checks when finite purchase is possible. See [PathsGap.ExactGap](Proofs/PathsGap.lean). |
| [Definition 25](https://arxiv.org/pdf/2212.11944v4#page=48) | 46 | 3800 | Vertex DSF | Reachable demands. [Weighted66.support66](Proofs/Weighted66.lean) for path flows. Each paid nonterminal appears once, all terminals free. |
| [Definition 26](https://arxiv.org/pdf/2212.11944v4#page=49) | 47 | 3844 | Source restriction | [OriginEndpoint.sourceDag](Proofs/OriginEndpoint.lean) supplies the ordinary acyclic witness. |
| [Definition 27](https://arxiv.org/pdf/2212.11944v4#page=57) | 55 | 4194 | Spanners | Appendix A background. |
| [Definition 28](https://arxiv.org/pdf/2212.11944v4#page=57) | 55 | 4197 | Graph girth | Appendix A background. |
| [Definition 29](https://arxiv.org/pdf/2212.11944v4#page=58) | 56 | 4249 | Lightness | Appendix A background. |
| [Definition 30](https://arxiv.org/pdf/2212.11944v4#page=58) | 56 | 4257 | Weighted girth | Appendix A background. |
| [Definition 31](https://arxiv.org/pdf/2212.11944v4#page=59) | 57 | 4283 | Bipartite girth | Compare D3. |
| [Definition 32](https://arxiv.org/pdf/2212.11944v4#page=60) | 58 | 4343 | Induced matchings | Require a bipartite cut or two vertex copies for the incidence triples. [OffTriples.Induced](Proofs/OffTriples.lean). |
| [Definition 33](https://arxiv.org/pdf/2212.11944v4#page=60) | 58 | 4400 | Set systems | Appendix A background. |

## Tables and figures

| Source | Page | L | Dependency |
|---|---:|---:|---|
| [Table 1](https://arxiv.org/pdf/2212.11944v4#page=7) | 5 | 352 | Numerical applications. Demand cap for RP and online equivalence. C41 uses fixed d. Cite the induced matching argument for the DSF threshold. |
| [Table 2](https://arxiv.org/pdf/2212.11944v4#page=8) | 6 | 420 | Reductions. T43 uses a deterministic decoder. T48–49 use at most p eligible pairs, T52/64 use the corrected terminal arcs and T65 uses edge-filtered loads. |
| [Table 3](https://arxiv.org/pdf/2212.11944v4#page=10) | 8 | 594 | Cutoffs two and three coincide with the printed tests. T27 uses +n and C82 uses +p. Conditional ordered bound requires uniform cycle premise. |
| [Figure 1](https://arxiv.org/pdf/2212.11944v4#page=3) | 1 | 139 | Relations in the introduction. Preserve A≤B under the approved convention and distinguish U≤396B. |
| [Figure 2](https://arxiv.org/pdf/2212.11944v4#page=5) | 3 | 210 | A finite bridge example, unchanged. |
| [Figure 3](https://arxiv.org/pdf/2212.11944v4#page=6) | 4 | 241 | Cycles and bridges, unchanged. |
| [Figure 4](https://arxiv.org/pdf/2212.11944v4#page=11) | 9 | 656 | Use A and B at infinity and the corrected finite cutoffs elsewhere. |
| [Figure 5](https://arxiv.org/pdf/2212.11944v4#page=14) | 12 | 842 | Use asymptotic arrows for constant-factor results. The online equivalence requires n≥2 and 1≤p≤n². Use the theorem numbers in this index where the drawing has stale references. |
| [Figure 6](https://arxiv.org/pdf/2212.11944v4#page=18) | 16 | 1125 | Finite construction supporting L12. |
| [Figure 7](https://arxiv.org/pdf/2212.11944v4#page=22) | 20 | 1614 | T14 random subsystem, separate from L54–57. |
| [Figure 8](https://arxiv.org/pdf/2212.11944v4#page=32) | 30 | 2607 | Distance independence operation in L33. |
| [Figure 9](https://arxiv.org/pdf/2212.11944v4#page=67) | 65 | 4976 | Finite T80 construction. |

## Proof locations outside the numbered opening

[Appendix B, PDF pp. 61–62](https://arxiv.org/pdf/2212.11944v4#page=61) gives L75–76 and L10. [C.1, p. 62](https://arxiv.org/pdf/2212.11944v4#page=62) gives the random layered-graph estimate. [C.2, p. 63](https://arxiv.org/pdf/2212.11944v4#page=63) is the T64 residual argument. [C.3, pp. 63–64](https://arxiv.org/pdf/2212.11944v4#page=63) gives Claim 66. [C.4, pp. 64–65](https://arxiv.org/pdf/2212.11944v4#page=64) gives L77 and L67. The appendix incidence and induced-matching arguments appear on [PDF pp. 60–61](https://arxiv.org/pdf/2212.11944v4#page=60) and [pp. 67–68](https://arxiv.org/pdf/2212.11944v4#page=67).

## Check of the index and boundaries

All 128 distinct numbered links matched the opening identifiers at the indicated zero-based v4 line numbers. The 83 results include conjectures and hypotheses. Lines 1836, 2343, 2854 and 3070 include a preceding footer. This verifies the identifiers and page offsets. The proof column records the narrower scope of reductions and replacements. In particular the proof of T14 does not rely on the printed charge summation in L25. The proof of T11 needs an admissible partition and the approved L13 wording implements exactly that choice at q=2.

For T74, read sets as indexed occurrences and cycles as using distinct set and node occurrences before the repeated start, of length at least two. The incidence graph has one edge for each membership. Alternating the selected node and set vertices turns each cycle of length j into a simple cycle of length 2j. Conversely, start a simple bipartite cycle at a node and read alternate vertices. The two resulting lists have no repetitions before closure and each intervening set contains its two adjacent nodes. This proves the folklore correspondence on paper. T83 has its own direct checked 4- and 6-cycle exclusion.
