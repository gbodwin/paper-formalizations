# Numbered results

Each link opens a proof or supporting declaration. The [source ledger](source-ledger.csv) gives all references, assumptions and corrected readings. The page column links to the pinned PDF.

| Result | PDF page | Scope | Lean entry points |
|---|---|---|---|
| Theorem 1.1 | [4](https://arxiv.org/pdf/2308.13890v4#page=4) | Variant | [`Total.guarded_upper`](Spanning/GuardedUpper.lean#L17) · [`Total.guarded_integer`](Spanning/GuardedInteger.lean#L9) · [`Lower.no_sublinear`](Spanning/WeakLower.lean#L106) |
| Theorem 1.2 | [5](https://arxiv.org/pdf/2308.13890v4#page=5) | Match | [`theorem_1_2`](Spanning/Certificate.lean#L83) |
| Theorem 1.3 | [5](https://arxiv.org/pdf/2308.13890v4#page=5) | Correction | [`CertRead.capped_certificate`](Spanning/CappedCertificate.lean#L7) · [`Lower.no_uniform_certificate`](Spanning/LargeEpsilon.lean#L28) |
| Corollary 1.4 | [6](https://arxiv.org/pdf/2308.13890v4#page=6) | Match | [`Memory.Register.local_physical`](Spanning/InitialOracle.lean#L23) · [`Memory.Register.physical_call`](Spanning/InitialOracle.lean#L15) · [`Random.Port.tiny_lca`](Spanning/LocalOracle.lean#L20) |
| Theorem 1.5 | [6](https://arxiv.org/pdf/2308.13890v4#page=6) | Match | [`Stage.Start.scalar_spanners`](Spanning/StageScalar.lean#L26) · [`Stage.Start.high_spanners`](Spanning/SpannerPaper.lean#L34) |
| Theorem 1.6 | [6](https://arxiv.org/pdf/2308.13890v4#page=6) | Match | [`Stage.Start.scalar_spanners`](Spanning/StageScalar.lean#L26) · [`Stage.Start.high_spanners`](Spanning/SpannerPaper.lean#L34) |
| Theorem 1.7 | [7](https://arxiv.org/pdf/2308.13890v4#page=7) | Correction | [`Levels.paper_family`](Spanning/HigherPaper.lean#L16) |
| Lemma 2.1 | [8](https://arxiv.org/pdf/2308.13890v4#page=8) | Variant | [`Memory.Single.lemma_2_1`](Spanning/SingleLemma.lean#L12) · [`Memory.Single.first_ready`](Spanning/SingleReady.lean#L15) · [`Memory.Single.Ready.next`](Spanning/SingleReady.lean#L32) · [`Memory.Single.Ready.advance`](Spanning/SingleReady.lean#L42) · [`Memory.Single.build_time`](Spanning/SingleLemma.lean#L44) |
| Lemma 2.2 | [9](https://arxiv.org/pdf/2308.13890v4#page=9) | Match | [`Memory.Register.physical_upper`](Spanning/InitialUpper.lean#L12) · [`Memory.Single.bucket_count`](Spanning/MergeCounts.lean#L41) · [`Memory.Single.success_count`](Spanning/MergeCounts.lean#L22) |
| Lemma 2.3 | [9](https://arxiv.org/pdf/2308.13890v4#page=9) | Variant | [`State.ideal_guarantee`](Spanning/Epsilon.lean#L63) |
| Lemma 2.4 | [10](https://arxiv.org/pdf/2308.13890v4#page=10) | Match | [`State.lemma_2_4`](Spanning/Forest.lean#L74) |
| Lemma 2.5 | [10](https://arxiv.org/pdf/2308.13890v4#page=10) | Match | [`State.ideal_guarantee`](Spanning/Epsilon.lean#L63) · [`Total.guarded_upper`](Spanning/GuardedUpper.lean#L17) |
| Theorem 2.6 | [11](https://arxiv.org/pdf/2308.13890v4#page=11) | Variant | [`Out.Drift.holm_bound`](Spanning/DriftIter.lean#L43) |
| Claim 2.1 | [11](https://arxiv.org/pdf/2308.13890v4#page=11) | Match | [`claim_2_1`](Spanning/Cuts.lean#L82) |
| Theorem 2.7 | [12](https://arxiv.org/pdf/2308.13890v4#page=12) | Correction | [`CertRead.capped_certificate`](Spanning/CappedCertificate.lean#L7) |
| Lemma 2.8 | [12](https://arxiv.org/pdf/2308.13890v4#page=12) | Match | [`lemma_2_8_or`](Spanning/Stages.lean#L37) · [`CertRead.robust_certificate`](Spanning/KRobust.lean#L23) |
| Lemma 2.9 | [12](https://arxiv.org/pdf/2308.13890v4#page=12) | Correction | [`State.ideal_k`](Spanning/Rounds.lean#L62) · [`State.lemma_2_9_capped`](Spanning/Rounds.lean#L101) · [`Uncapped.threshold_one`](Spanning/UncappedClique.lean#L166) · [`Uncapped.on_clique`](Spanning/UncappedClique.lean#L216) |
| Lemma 2.10 | [13](https://arxiv.org/pdf/2308.13890v4#page=13) | Correction | [`CertRead.series_time`](Spanning/KFullTime.lean#L17) · [`CertRead.charged_bound`](Spanning/KUpper.lean#L9) · [`CertRead.capped_certificate`](Spanning/CappedCertificate.lean#L7) |
| Theorem 3.1 | [13](https://arxiv.org/pdf/2308.13890v4#page=13) | Variant | [`Lower.Exposure.Blocks.finite_count`](Spanning/BoardCount.lean#L111) · [`Lower.theorem_3_1`](Spanning/WeakLower.lean#L86) · [`Lower.connected_lower`](Spanning/SolidLower.lean#L79) · [`Lower.Exposure.Blocks.upper`](Spanning/BoardCount.lean#L69) · [`Lower.no_square_bridge`](Spanning/RegularBridge.lean#L37) · [`Lower.Guard.direct_sum`](Spanning/GuardDecode.lean#L66) · [`Lower.Guard.simultaneous`](Spanning/GuardDensity.lean#L25) · [`Lower.Guard.excess_sound`](Spanning/GuardDensity.lean#L10) · [`Lower.Exposure.Blocks.ordinary_density`](Spanning/JointBlocks.lean#L128) |
| Theorem 3.2 | [14](https://arxiv.org/pdf/2308.13890v4#page=14) | Variant | [`Lower.Frame.successful_switch`](Spanning/JointSwitch.lean#L36) · [`Lower.Frame.joint`](Spanning/JointSwitch.lean#L62) · [`Lower.strong_count`](Spanning/StrongLower.lean#L12) · [`Lower.theorem_3_2`](Spanning/StrongLower.lean#L66) · [`Review87.Trees.law`](Review87/Trees.lean#L225) |
| Claim 4.1 | [16](https://arxiv.org/pdf/2308.13890v4#page=16) | Variant | [`Regular.assigned`](Spanning/RegularParameters.lean#L39) |
| Claim 4.2 | [16](https://arxiv.org/pdf/2308.13890v4#page=16) | Match | [`Regular.claim_4_2_all`](Spanning/RegularEvery.lean#L8) |
| Claim 4.3 | [17](https://arxiv.org/pdf/2308.13890v4#page=17) | Match | [`Regular.regular_three_whp`](Spanning/RegularLaw.lean#L9) |
| Theorem 4.1 | [17](https://arxiv.org/pdf/2308.13890v4#page=17) | Match | [`Price.theorem_4_1`](Spanning/RealWhp.lean#L39) · [`Price.trade_regular`](Spanning/RegularTrade.lean#L23) |
| Corollary 4.2 | [17](https://arxiv.org/pdf/2308.13890v4#page=17) | Match | [`Price.corollary_4_2`](Spanning/RootRun.lean#L43) · [`Price.trade_regular`](Spanning/RegularTrade.lean#L23) · [`Price.rates_poly`](Spanning/RegularRates.lean#L23) · [`Review87.Proposal.candidate`](Review87/Proposal.lean#L67) · [`Review87.Saturation.above_cutoff`](Review87/Saturation.lean#L87) |
| Claim 4.4 | [19](https://arxiv.org/pdf/2308.13890v4#page=19) | Variant | [`Color.all_scales`](Spanning/Scales.lean#L66) · [`Stage.probePrefix_eq`](Spanning/StageFirst.lean#L29) |
| Lemma 4.3 | [20](https://arxiv.org/pdf/2308.13890v4#page=20) | Match | [`Color.stretch_tail`](Spanning/FromColor.lean#L85) · [`Scan.lemma_4_4`](Spanning/GeneralLaw.lean#L9) |
| Lemma 4.4 | [20](https://arxiv.org/pdf/2308.13890v4#page=20) | Match | [`Scan.lemma_4_4`](Spanning/GeneralLaw.lean#L9) · [`Stage.rounded_cut`](Spanning/GrowthCut.lean#L10) |
| Theorem 4.5 | [21](https://arxiv.org/pdf/2308.13890v4#page=21) | Variant | [`Stage.positive_three`](Spanning/FreeThree.lean#L37) · [`Stage.Word.execute_bound`](Spanning/WordMeasured.lean#L43) |
| Corollary 4.6 | [21](https://arxiv.org/pdf/2308.13890v4#page=21) | Match | [`Stage.corollary_4_6`](Spanning/StageWorst.lean#L45) · [`Stage.Start.scalar_spanners`](Spanning/StageScalar.lean#L26) |
| Lemma 5.1 | [22](https://arxiv.org/pdf/2308.13890v4#page=22) | Match | [`Regular.lemma_5_1_all`](Spanning/RegularEvery.lean#L18) |
| Lemma 5.2 | [22](https://arxiv.org/pdf/2308.13890v4#page=22) | Resolved | [`Regular.regular_five_whp`](Spanning/RegularLaw.lean#L22) · [`Price.positive_regular_five`](Spanning/ClampFive.lean#L28) · [`Regular.positive_lemma_5_2`](Spanning/PositiveRows.lean#L98) |
| Theorem 5.3 | [23](https://arxiv.org/pdf/2308.13890v4#page=23) | Correction | [`Price.theorem_5_3`](Spanning/RealWhp.lean#L45) · [`Price.positive_regular_five`](Spanning/ClampFive.lean#L28) · [`Screen.away_from_zero`](Spanning/ClampSoft.lean#L9) · [`Lower.no_timely_five`](Spanning/DenseFull.lean#L20) · [`ScanObstruction.full_scan`](Spanning/ScanObstruction.lean#L37) |
| Corollary 5.4 | [23](https://arxiv.org/pdf/2308.13890v4#page=23) | Match | [`Price.corollary_5_4`](Spanning/RootRun.lean#L49) |
| Claim 5.1 | [24](https://arxiv.org/pdf/2308.13890v4#page=24) | Variant | [`Color.all_scales`](Spanning/Scales.lean#L66) |
| Lemma 5.5 | [24](https://arxiv.org/pdf/2308.13890v4#page=24) | Variant | [`Color.stretch_tail`](Spanning/FromColor.lean#L85) · [`Scan.lemma_5_6`](Spanning/GeneralLaw.lean#L26) |
| Lemma 5.6 | [24](https://arxiv.org/pdf/2308.13890v4#page=24) | Match | [`Scan.lemma_5_6`](Spanning/GeneralLaw.lean#L26) |
| Theorem 5.7 | [25](https://arxiv.org/pdf/2308.13890v4#page=25) | Variant | [`Stage.trade_five`](Spanning/GrowthTrade.lean#L30) · [`Stage.positive_five`](Spanning/ScreenFive.lean#L10) · [`Stage.screened`](Spanning/ScreenJoint.lean#L14) · [`Stage.combined_poly`](Spanning/ScreenGate.lean#L10) · [`Stage.prefix_charge`](Spanning/ScreenPrefix.lean#L23) · [`Stage.traced_result`](Spanning/ScreenPrefix.lean#L37) · [`Stage.Word.measured_five`](Spanning/WordMeasured.lean#L69) · [`Stage.Word.execute_bound`](Spanning/WordMeasured.lean#L43) · [`Stage.Word.gated_result`](Spanning/WordScreen.lean#L108) |
| Corollary 5.8 | [25](https://arxiv.org/pdf/2308.13890v4#page=25) | Match | [`Stage.corollary_5_8`](Spanning/StageWorst.lean#L48) · [`Stage.Start.scalar_spanners`](Spanning/StageScalar.lean#L26) |
| Claim 6.1 | [27](https://arxiv.org/pdf/2308.13890v4#page=27) | Match | [`Levels.diameter_at_start`](Spanning/LevelPast.lean#L62) |
| Lemma 6.1 | [28](https://arxiv.org/pdf/2308.13890v4#page=28) | Variant | [`Levels.lemma_six`](Spanning/LevelQuery.lean#L39) |
| Lemma 6.2 | [28](https://arxiv.org/pdf/2308.13890v4#page=28) | Correction | [`Levels.paper_size`](Spanning/LevelPaperSize.lean#L34) · [`Levels.paper_miss`](Spanning/LevelPaper.lean#L32) · [`Levels.paper_bound`](Spanning/LevelPaperSize.lean#L8) · [`Levels.Review87.page28`](Review87/Saved.lean#L38) · [`Levels.Review87.stored_bound`](Review87/Saved.lean#L20) |
| Theorem 6.3 | [29](https://arxiv.org/pdf/2308.13890v4#page=29) | Correction | [`Levels.paper_family`](Spanning/HigherPaper.lean#L16) |
