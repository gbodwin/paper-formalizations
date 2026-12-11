# Statement map

Greg Bodwin and Tuong Le, *Improved Online Reachability Preservers*.
The reference is [arXiv:2410.20471v1](https://arxiv.org/abs/2410.20471v1), dated
October 27, 2024. The [versioned PDF](https://arxiv.org/pdf/2410.20471v1) and
[unversioned PDF](https://arxiv.org/pdf/2410.20471) have SHA-256
`9a32d8314cf4f0ab9e00e62577fde0928a58839696aae836c2d40fb1800a1abb`.
The [SODA 2025 record](https://doi.org/10.1137/1.9781611978322.149), pp. 4375–4404,
confirms the rounded online pairwise, restricted, and Steiner rates in its abstract.
The proceedings PDF endpoint returned HTTP 403. The comparison to SODA covers
its abstract and bibliographic record. All section and result numbers below refer to arXiv v1.

## Scope and conventions

- The input is a fixed finite directed graph, with spanning edge subsets as preservers.
  Reachability is reflexive. A zero-length walk answers self-demands. The path-growth search ignores
  unreachable demands. The condensed algorithm can add fixed internal SCC
  connectors at the first request. An edge subset cannot create original reachability.
- An online guarantee is for every prefix. State and choices can use the input and
  demands already seen, with no access to the future trace or its length. The source
  or sink promise is used in the analysis and need not be given to the adaptive algorithm.
  The paper takes demands to be a set. The Lean trace accepts repetitions and
  counts each arrival. For a list of distinct requests, its length is the paper's
  demand cardinality. The index-sensitive rule uses zero-based arrival indices.
- The auxiliary path system is an indexed family of ordered, vertex-simple sequences.
  Its size counts vertices with multiplicity across paths. Its degree counts paths
  containing a vertex. A bridge has distinct path indices, with a river and a chain
  of arcs. A 2-bridge can occur when two distinct paths contain the same ordered pair.
  In an acyclic system all path orders extend a common strict vertex order.
  The [literal exact-count obstruction](OnlineReachabilityPreservers/DistinctPathBudgets.lean)
  shows that a set of distinct nonempty simple paths with half-bridge cutoff
  at least three cannot have exactly \(n^2\) paths when \(n\ge3\).
  Keeping the nontrivial rows gives a distinct set within the budget and
  loses at most one incidence per original row. If repetition within a row
  is allowed, the displayed sequence definition gives an unbounded maximum.
- A growth algorithm uses computable reachability queries and deterministic tie-breaking.
  Correctness, the size bound, and polynomial work are distinct claims. For uniform
  asymptotic bounds the constants are fixed before the input, and for the subpolynomial
  factors every fixed exponent slack has a uniform constant.
- The Steiner application uses a fixed unweighted graph and reachable demands.
  Its optimum is the offline minimum edge count for the original demands. Counting
  nontrivial demands excludes self-pairs and repetitions. Randomized claims need the
  success and cost guarantees and the adversary model of the invoked algorithms.

## Main and background results

| Source | Scope and dependencies | Lean coverage |
| --- | --- | --- |
| Definition 1 | For each demand, equivalence of input and preserver reachability. | [Preserves](OnlineReachabilityPreservers/Online.lean) and prefix correctness. |
| Theorem 1 | Adaptive deterministic polynomial-time pairwise online bound. The sharp terms are \(n^{(2+\alpha)/(3+\alpha)+o(1)}p^{2/(3+\alpha)}\) and \(n^{2-2\alpha+o(1)}p^\alpha\), with \(+n\) and \(\alpha\in(0.700,0.701)\) the middle root of the printed cubic. The rounded upper bound is \(O(n^{.72}p^{.56}+n^{.6}p^{.7}+n)\). Uses Theorem 9, Lemma 10, and Appendix A through Theorem 38. | [Both edge bounds](OnlineReachabilityPreservers/OnlineSharp.lean) hold at every prefix on general digraphs. A single function of the vertex count with limit zero supplies the unrounded slack uniformly over demand counts. The [native SCC-lifted forward run](OnlineReachabilityPreservers/SteinerUnarySccPreserverMachine.lean#L716) computes the same preserver in polynomial transitions per supplied original-input prefix. The [exact output tape](OnlineReachabilityPreservers/SteinerUnarySccNativePrefixes.lean#L109) returns the graph with the [sharp rate](OnlineReachabilityPreservers/SteinerUnarySccNativePrefixes.lean#L124) and the [rounded rate](OnlineReachabilityPreservers/SteinerUnarySccNativePrefixes.lean#L146). The [cumulative transition bound](OnlineReachabilityPreservers/SteinerUnarySccNativePrefixes.lean#L85) is polynomial in the original vertex, arc-row, and arrival counts. |
| Theorem 2 | One of the two endpoint promises \(P\subseteq S\times V\) and \(P\subseteq V\times S\). Adaptive deterministic bound \(O(\sqrt{np\lvert S\rvert}+n)\) on general digraphs, including prefixes, with no advance knowledge of \(S,p\). Uses Theorems 9 and 11. | [Both orientations](OnlineReachabilityPreservers/DagReduction.lean) proved on general digraphs with an explicit finite edge bound. The [native SCC-lifted forward run](OnlineReachabilityPreservers/SteinerUnarySccPreserverMachine.lean#L716) and [native transposed source run](OnlineReachabilityPreservers/SteinerUnarySccSourceMachine.lean#L413) return the corresponding edge sets in polynomial transitions per supplied original-input prefix. Their exact output rows meet the [sink bound](OnlineReachabilityPreservers/SteinerUnarySccNativePrefixes.lean#L161) and [source bound](OnlineReachabilityPreservers/SteinerUnarySccNativePrefixes.lean#L171). The [cumulative transition bound](OnlineReachabilityPreservers/SteinerUnarySccNativePrefixes.lean#L85) counts the empty prefix and every subsequent reveal. |
| Theorem 3, cited [8] | Lower bound \(\Omega((np)^{2/3}+n)\) against the stronger adversary that starts with an empty graph and inserts edges before each demand. Definition 18 of [8](https://arxiv.org/pdf/2212.11944v4) gives the game, Theorem 29 gives the lattice, and Lemma 45 states a general transfer. | [Checked](OnlineReachabilityPreservers/StrongAdversary.lean) for exact counts \(n\ge2\) and \(1\le p\le n^2\), with distinct feasible demands and constant 576. The proof forces every edge of each revealed line directly from its slope. |
| Theorem 4 | Offline deterministic polynomial-time pairwise bound \(O(n^{3/4}p^{1/2}+n^{2-\sqrt2+o(1)}p^{1/\sqrt2}+n)\), also rounded to \(O(n^{.75}p^{.5}+n^{.59}p^{.71}+n)\). Uses the independence construction in Lemma 14 and the Appendix B extremal estimate, with degeneracies and the additive \(p\) handled in the graph bound. | [Both edge bounds](OnlineReachabilityPreservers/OfflineSharp.lean) hold for the constructed preserver on general digraphs. The limiting bound holds with zero exponent slack. The exact greedy deletion evaluator has a polynomial source-level tally. |
| Theorem 5 | Both Theorems 1 and 2 transfer to preassigned simple paths, either with the total \(p\) known or with the arrival index \(i\) as a path-selection input. In the restricted case \(S\) is given. Uses Theorems 15 and 16. Fully non-adaptive path selection with neither parameter is left open. | The [pairwise rates](OnlineReachabilityPreservers/PairwiseNonAdaptive.lean) and [both endpoint promises](OnlineReachabilityPreservers/RestrictedNonAdaptive.lean) are checked for both models on general digraphs. The [path lift](OnlineReachabilityPreservers/PathAssignments.lean) uses a subset of the shared connectors in each simple path. The [pairwise selectors](OnlineReachabilityPreservers/AssignmentListPairwiseWork.lean) and [restricted selectors](OnlineReachabilityPreservers/AssignmentListRestrictedWork.lean) have polynomial source-level tallies per query. Exact all-prefix edge sets and polynomial source-level bounds in both models are checked for the pairwise and both restricted selectors. |
| Theorems 6 and 7, cited [1,15,21] | Prior offline approximation with \(\min(n^{4/7+\varepsilon},p^{1/2+\varepsilon})\) and online competitive ratio \(\widetilde O(p^{1/2+\varepsilon})\) from [21]. | Cited background |
| Theorems 8 and 21 | Same new online unit-cost directed Steiner forest result, randomized polynomial time and competitive ratio \(O(n^{3/5+\varepsilon})\). Theorem 21 uses the early-pair algorithm of [21], all-pairs thick-demand hitting, the thin-pair online rounding from the [24] framework, the two orientations of Theorem 2, and Lemmas 20 and 22. | [The full online algorithm](OnlineReachabilityPreservers/SteinerComplete.lean) checks the expected \(O(n^{3/5+\varepsilon})\) rate against any feasible offline solution on a fixed demand trace, including zero optimum and repeated requests. The first block of distinct non-self requests is chosen independently of the random seeds. Correctness and monotonicity hold on every realization. The [sampled arrival implementation](OnlineReachabilityPreservers/SteinerBinaryArrivals.lean#L329) computes the exact bit budget, draws the seed once before the first arrival, and bounds total recorded work by a polynomial in the input sizes at fixed height. The [guarded binary entry](OnlineReachabilityPreservers/SteinerBinaryWordGuarantee.lean#L126) adds exact word decoding and its polynomial input tally, with the same correctness, prefix and expectation guarantees. The [prepared forest weighted component](OnlineReachabilityPreservers/SteinerUnaryWeightedForestInput.lean#L182) has a native polynomial bound at fixed height, and its [charges and cuts](OnlineReachabilityPreservers/SteinerUnaryWeightedForestInput.lean#L96) agree with the original forest run. The [native ranked candidate solver](OnlineReachabilityPreservers/SteinerUnaryForestRankPriceMachine.lean#L316) computes the exact copied forest weight or absence from one original graph and two canonical ranks in polynomial time at fixed height. [Native ranked attachment checking](OnlineReachabilityPreservers/SteinerUnaryForestRankedAttachmentMachine.lean#L341) gives exact entry or exit membership from the request and the same canonical ranks. The [whole native price column](OnlineReachabilityPreservers/SteinerUnaryForestWeightsMachine.lean#L302) computes the exact classified metric weight of every candidate, in the weighted input’s order, from the original graph and its dimensions. The [fixed weighted fields](OnlineReachabilityPreservers/SteinerUnaryForestPriceFieldsMachine.lean#L461) natively produce the solver’s complete startup price table, paid keys, and intrinsic free flags from the original graph. The [native attachment column](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentColumnMachine.lean#L337) computes all ordered entry or exit verdicts from one original request terminal. The [exact native free-row composition](OnlineReachabilityPreservers/SteinerUnaryForestRequestFreeMachine.lean#L508) combines both original terminal columns with canonical keys and the stored intrinsic flags. The [native terminal rank computation](OnlineReachabilityPreservers/SteinerUnaryForestTerminalRankMachine.lean#L484) produces the exact source and target fields from the original labels and dimensions. The [native request framer](OnlineReachabilityPreservers/SteinerUnaryForestRequestFramesMachine.lean#L461) opens one copy of the dimensions and terminal labels and emits the exact inputs for both rank computations and the free-row machine, with the stored flags. The [native weighted request constructor](OnlineReachabilityPreservers/SteinerUnaryForestRequestPacketMachine.lean#L573) joins the exact source, target and free fields in the weighted solver’s input format. The [native chronological request assembler](OnlineReachabilityPreservers/SteinerUnaryForestChronologicalRequestsMachine.lean#L677) reuses the supplied intrinsic flags and dimensions, reads each request once, and produces the complete ordered weighted request suffix. The [native fixed-field adapter](OnlineReachabilityPreservers/SteinerUnaryForestWeightedStartupMachine.lean#L326) converts the calculated forest size, prices and paid keys into the weighted startup prefix and retains the intrinsic flags. The [native original-graph startup](OnlineReachabilityPreservers/SteinerUnaryForestOriginalStartupMachine.lean#L516) computes these fields and the reusable mask in one run. The [native full weighted input assembler](OnlineReachabilityPreservers/SteinerUnaryForestOriginalWeightedInputMachine.lean#L593) joins the exact startup and chronological request words from one original graph and arrival list. The [full native weighted forest phase](OnlineReachabilityPreservers/SteinerUnaryForestOriginalWeightedTraceMachine.lean#L302) runs the solver on this live input and returns the exact chronological cuts and final table in polynomial time at fixed height. The [native table extractor](OnlineReachabilityPreservers/SteinerUnaryForestWeightedFinalTableMachine.lean#L244) reads that exact output in linear time and returns the ordered stored rows as the table field in the [capacity request format](OnlineReachabilityPreservers/SteinerUnaryForestWeightedFinalTableMachine.lean#L28). From the shared context and those compact rows, the [native capacity program](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredCapacitiesMachine.lean#L286) computes the exact signed capacity table in polynomial time. For the [intrinsic context](OnlineReachabilityPreservers/SteinerUnaryForestIntrinsicCapacities.lean#L38) using the [exact paid scale](OnlineReachabilityPreservers/SteinerUnaryForestIntrinsicCapacities.lean#L58), the signed table [agrees on every copied pair](OnlineReachabilityPreservers/SteinerUnaryForestIntrinsicCapacities.lean#L181) with the reference forest units clipped at scale. The [native intrinsic-key selector](OnlineReachabilityPreservers/SteinerUnaryForestIntrinsicFreeMachine.lean#L319) produces those ordered permanent free keys from the counted size and the actual price mask in cubic time. The [linear startup extractor](OnlineReachabilityPreservers/SteinerUnaryForestCapacityStartupFieldsMachine.lean#L321) reads the exact native original-graph startup word and retains both the boot prices and counted mask. The [native controls machine](OnlineReachabilityPreservers/SteinerUnaryWeightedRoundingControlsMachine.lean#L292) runs the boot program on the price word and returns the exact binary ceiling and unary supply. The [native context serializer](OnlineReachabilityPreservers/SteinerUnaryWeightedRoundingContextMachine.lean#L251) combines the counted size, permanent keys and both controls so that appending the compact rows gives the [exact capacity input](OnlineReachabilityPreservers/SteinerUnaryWeightedRoundingContextMachine.lean#L33). The [combined context program](OnlineReachabilityPreservers/SteinerUnaryForestRoundingContextFromStartup.lean#L564) runs both operand computations and the serializer in polynomial time from the live startup result. The [native original-graph context](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundingContextMachine.lean#L177) mounts both stages so the shared prefix starts from the original graph word. The [combined compact-table program](OnlineReachabilityPreservers/SteinerUnaryForestOriginalFinalTableMachine.lean#L171) runs the weighted phase and its table extractor directly from the original graph and arrivals. The [native original-trace capacity program](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacitiesMachine.lean#L499) computes that signed table from one original graph and its arrivals, with polynomial output size and time at fixed height. The [linear capacity-cell adapter](OnlineReachabilityPreservers/SteinerUnarySignedCapacityCellsMachine.lean#L301) converts those signed rows to the ordered binary cells used by indexed reads. The [original-trace cell program](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacityCellsMachine.lean#L269) runs that adapter in place. The [ranked cell identity](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacityCellsMachine.lean#L75) identifies the exact clipped rounding units at each copied forest address. The [forward history recurrence](OnlineReachabilityPreservers/SteinerForestHistoryWidths.lean#L201) reduces the exact clipped-capacity trial to a running width minimum and a seed comparison at each step. The [linear bit-length reader](OnlineReachabilityPreservers/SteinerBinarySignificantWidthMachine.lean#L161) computes the significant width of each supplied binary word, including padded cells. The [native history step](OnlineReachabilityPreservers/SteinerUnaryForestHistoryWidthStepMachine.lean#L572) returns that minimum and the draw verdict in linear time from the supplied widths. The [composed binary-word step](OnlineReachabilityPreservers/SteinerUnaryForestHistoryBitStepMachine.lean#L474) reads both significant lengths natively and gives the [exact original cutoff test](OnlineReachabilityPreservers/SteinerUnaryForestHistoryBitStepMachine.lean#L524) at a nonroot history with its supplied tier state. The [native counted table reader](OnlineReachabilityPreservers/SteinerUnaryCountedCapacityReadMachine.lean#L352) takes that table and the two ranks and returns the [exact clipped capacity word](OnlineReachabilityPreservers/SteinerUnaryCountedCapacityReadMachine.lean#L34) for each copied forest pair. The [original-trace capacity query](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacityReadMachine.lean#L368) runs that lookup on the live table from one original graph and chronological arrival word, with the two supplied ranks. The [native original-trace ancestor step](OnlineReachabilityPreservers/SteinerUnaryForestOriginalHistoryBitStepMachine.lean#L743) feeds that selected word and the supplied draw to the history recurrence and returns the [original forest cutoff verdict](OnlineReachabilityPreservers/SteinerUnaryForestOriginalHistoryBitStepMachine.lean#L56) with the next ancestor code, given the scale-derived exponent, permitted tier and exact parent code. The [forward history scan](OnlineReachabilityPreservers/SteinerForestHistoryBitScan.lean#L190) over the actual original-trace words gives the original leg decision, and the [root activation](OnlineReachabilityPreservers/SteinerForestHistoryBitScan.lean#L207) completes the exact tier test. The [native full-history loop](OnlineReachabilityPreservers/SteinerUnaryForestHistoryBitScanMachine.lean#L607) runs the scan in quadratic time on supplied capacity and draw records. Its [output theorem](OnlineReachabilityPreservers/SteinerUnaryForestHistoryBitScanMachine.lean#L42) identifies the original forest-leg decision and minimum on the exact history words. The [native ranked history framer](OnlineReachabilityPreservers/SteinerUnaryRankedHistoryRowsMachine.lean#L695) reuses a supplied counted capacity table across the ranked draws. Its [correspondence theorem](OnlineReachabilityPreservers/SteinerUnaryRankedHistoryRowsMachine.lean#L759) identifies the resulting rows with the original history sequence at the canonical ranks. The [original-trace ranked history machine](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedHistoryMachine.lean#L637) computes one capacity table, reads it for all supplied ranked draws, and scans the complete history. Its [output theorem](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedHistoryMachine.lean#L65) gives the original leg decision and minimum for canonical ranked draws at a supplied tier. The [native ranked tier-leg program](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierMachine.lean#L423) installs the verdict from the supplied binary root draw before scanning the same original trace. Its [output theorem](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierMachine.lean#L87) gives exactly the root activation and leg selection at one tier on the canonical ranked draws. The [forward address recurrence](OnlineReachabilityPreservers/SteinerForestAncestorAddresses.lean#L158) computes the canonical copied edge and child rank at every nonroot prefix. The [indexed seed correspondence](OnlineReachabilityPreservers/SteinerForestAncestorAddresses.lean#L259) computes exactly the canonical tier packet from those ranks and the original seed positions. The [native prefix-rank update](OnlineReachabilityPreservers/SteinerUnaryHistoryRankAdvanceMachine.lean#L508) computes the remaining block and next rank from supplied unary fields. The [prefix correspondence](OnlineReachabilityPreservers/SteinerUnaryHistoryRankAdvanceMachine.lean#L38) identifies its result with the exact canonical child rank. The [native prefix-rank scan](OnlineReachabilityPreservers/SteinerUnaryHistoryRankScanMachine.lean#L778) processes a supplied history label stream and emits all [canonical nonroot prefix ranks](OnlineReachabilityPreservers/SteinerUnaryHistoryRankScanMachine.lean#L865). The [address correspondence](OnlineReachabilityPreservers/SteinerUnaryHistoryRankScanMachine.lean#L889) identifies those ranks with the history fields used for the copied capacity and seed positions. The [native prepared-seed converter](OnlineReachabilityPreservers/SteinerSeedEarlyLowCellsMachine.lean#L288) rewrites the early field into low-first cells with the same values and keeps every later field and unread tape byte for byte. The [native graph-and-tape startup with low-first cells](OnlineReachabilityPreservers/SteinerUnaryGraphSeedLowCellsMachine.lean#L287) produces that lookup-ready seed packet on the original input in fixed-height polynomial time. Its [source correspondence](OnlineReachabilityPreservers/SteinerUnaryGraphSeedLowCellsMachine.lean#L373) identifies the output with the original typed seed decoder after a complete sample. [Sampling exhaustion](OnlineReachabilityPreservers/SteinerUnaryGraphSeedLowCellsMachine.lean#L106) returns empty, and decoder exhaustion retains the external suffix marker and tape. The [fixed-width cell correspondence](OnlineReachabilityPreservers/SteinerForestRankedTierSeedCells.lean#L103) proves the exact tier decision and capacity code for draws read at the canonical positions of the original seed decoder. The [native seed-cell lookup](OnlineReachabilityPreservers/SteinerSeedLowCellLookupMachine.lean#L352) reads a supplied list of seed positions from a successful prepared packet in order and leaves every later field unchanged. The [combined native reader](OnlineReachabilityPreservers/SteinerUnaryGraphSeedLowCellLookupMachine.lean#L505) obtains the same selected words directly from the original graph and fair tape once the positions are supplied. The [original decoder projection](OnlineReachabilityPreservers/SteinerUnaryGraphSeedLowCellLookupMachine.lean#L579) identifies the selected words on every complete sampled prefix, including decoder rejection. The [ordered seed positions](OnlineReachabilityPreservers/SteinerForestSeedPositionBatch.lean#L23) give the gate and all nonroot prefix coordinates. With those positions supplied to the original-input reader, the [reply correspondence](OnlineReachabilityPreservers/SteinerForestSeedPositionBatch.lean#L112) identifies the full ordered reply prefix and the tier decision and capacity code from its words. The [native root-position program](OnlineReachabilityPreservers/SteinerUnaryForestSeedBaseMachine.lean#L478) computes the exact root seed slot from supplied unary dimensions and trial, root, and tier indices, with [canonical position correspondence](OnlineReachabilityPreservers/SteinerUnaryForestSeedBaseMachine.lean#L57). The [native address batch](OnlineReachabilityPreservers/SteinerUnaryForestSeedPositionBatchMachine.lean#L467) produces the lookup address prefix from a supplied base, side offset, and rank stream. Its [canonical correspondence](OnlineReachabilityPreservers/SteinerUnaryForestSeedPositionBatchMachine.lean#L24) identifies the resulting positions with the original seed coordinates. The [composed native query program](OnlineReachabilityPreservers/SteinerUnaryForestSeedQueryMachine.lean#L459) computes the base and rank stream from the supplied dimensions and history labels and writes the address prefix. Its [coordinate theorem](OnlineReachabilityPreservers/SteinerUnaryForestSeedQueryMachine.lean#L59) identifies the output with the exact decoder coordinates for the canonical dimensions, side offset, and history. The [native original-input seed reader with computed positions](OnlineReachabilityPreservers/SteinerUnaryForestSeedLegLookupMachine.lean#L326) uses this address prefix to look up all root and history draws from the original graph and tape, using the supplied dimensions and coordinate fields. The [source theorem](OnlineReachabilityPreservers/SteinerUnaryForestSeedLegLookupMachine.lean#L39) identifies the read on the canonical inputs. The [native dimension program](OnlineReachabilityPreservers/SteinerUnaryGraphSeedHistoryDimensionsMachine.lean#L356) produces the [history count, vertex count, distinct arc count, and proposal width](OnlineReachabilityPreservers/SteinerUnaryGraphSeedHistoryDimensionsMachine.lean#L36) directly from the original graph. The [native query framer](OnlineReachabilityPreservers/SteinerUnaryForestSeedQueryFrameMachine.lean#L528) builds the exact input for the native address calculation using that [dimension word](OnlineReachabilityPreservers/SteinerUnaryForestSeedQueryFrameMachine.lean#L59) and the supplied direction and leg coordinates. The [original-input native seed reader](OnlineReachabilityPreservers/SteinerUnaryForestOriginalSeedLegMachine.lean#L528) combines dimension calculation, framing, addressing, and lookup from one original graph, tape, and leg. Its [typed execution theorem](OnlineReachabilityPreservers/SteinerUnaryForestOriginalSeedLegMachine.lean#L599) gives exactly the source replies for the root and each nonroot prefix. The [native reply framer](OnlineReachabilityPreservers/SteinerForestSeedReplyFrameMachine.lean#L337) distinguishes the [three original formats](OnlineReachabilityPreservers/SteinerForestSeedReplyFrameMachine.lean#L129) and separates the root word while keeping the remaining replies and unread fields. The [native copied block offset](OnlineReachabilityPreservers/SteinerUnaryForestCopyRankOffsetMachine.lean#L287) computes the [base rank of a root and direction](OnlineReachabilityPreservers/SteinerUnaryForestCopyRankOffsetMachine.lean#L23) from the supplied history count and leg coordinates. The [native copied address scanner](OnlineReachabilityPreservers/SteinerUnaryForestCopiedRankPairsMachine.lean#L584) uses that block offset and the successive relative history ranks for the direction-dependent row and column fields. Its [exact address identity](OnlineReachabilityPreservers/SteinerUnaryForestCopiedRankPairsMachine.lean#L23) gives the copied edge at each nonroot prefix. The [native join](OnlineReachabilityPreservers/SteinerUnaryForestRankedDrawJoinMachine.lean#L516) combines those fields with the live successful seed replies. Its [original correspondence](OnlineReachabilityPreservers/SteinerUnaryForestRankedDrawJoinMachine.lean#L24) gives the exact ranked requests used by the tier program and the join retains the root and later seed fields. The [native tier framer](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierFrameMachine.lean#L544) assembles the [exact worker input](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierFrameMachine.lean#L62) from this joined reply, the supplied width and tier, and the original graph and arrivals. The [composed native tier worker](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierJoinedMachine.lean#L354) executes that frame and keeps the later seed fields with the verdict and code. Its [source correspondence](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierJoinedMachine.lean#L64) identifies the result from original decoded cells with the typed tier decision. The [combined copied address program](OnlineReachabilityPreservers/SteinerUnaryForestCopiedAddressMachine.lean#L443) runs the offset and prefix scans and computes each row and column directly from the supplied counts, root, direction, and labels. Its [source correspondence](OnlineReachabilityPreservers/SteinerUnaryForestCopiedAddressMachine.lean#L52) gives the original copied edges with the exact history and vertex counts and a canonical root and history. The [native address framer](OnlineReachabilityPreservers/SteinerUnaryForestCopiedAddressFrameMachine.lean#L396) constructs that exact input and retains the proposal width and tier. Its [graph handoff](OnlineReachabilityPreservers/SteinerUnaryForestCopiedAddressFrameMachine.lean#L416) accepts the native graph dimension word with the original leg coordinates. The [native original-graph address machine](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCopiedAddressMachine.lean#L480) mounts the dimension, framing and copied address stages on the original graph and leg coordinates. Its [address correspondence](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCopiedAddressMachine.lean#L43) identifies the returned rows and columns for every canonical leg. The [combined original seed reply program](OnlineReachabilityPreservers/SteinerUnaryForestOriginalSeedReplyMachine.lean#L188) reads the graph and finite fair tape and directly frames the actual reply. The [encoded reply theorem](OnlineReachabilityPreservers/SteinerUnaryForestOriginalSeedReplyMachine.lean#L180) ties the result for each canonical leg to the original query. The [original ranked draw program](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedDrawMachine.lean#L747) combines the two raw views of the original graph and leg with the fair tape. Its [successful decoder correspondence](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedDrawMachine.lean#L40) identifies the canonical joined packet without a separate premise about the number of draws. The [native original-input tier program](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedTierMachine.lean#L572) carries the joined success packet and original chronological arrivals to the solver. Its [successful decoder theorem](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedTierMachine.lean#L583) runs one canonical tier with exactly the decoded root and history draws and retained seed suffix. The [native enumeration header](OnlineReachabilityPreservers/SteinerUnaryForestRoundingDimensionsMachine.lean#L484) derives the [four precise counts](OnlineReachabilityPreservers/SteinerUnaryForestRoundingDimensionsMachine.lean#L21) for histories, roots, tiers and trials from the original graph. The [Execution on original copies](OnlineReachabilityPreservers/SteinerUnaryForestRoundingLegMachine.lean#L442) produces the exact original leg coordinates from each trial and tier with that copied-vertex rank. The [Native enumeration](OnlineReachabilityPreservers/SteinerUnaryForestRoundingCopyEnumerationMachine.lean#L329) lists the original copied-vertex ranks in order, given their unary count. The [Native execution from the graph](OnlineReachabilityPreservers/SteinerUnaryForestRoundingCopyFrameMachine.lean#L559) computes that copied-rank stream from the original graph and preserves all three scheduling counts. The [Early online graph](OnlineReachabilityPreservers/SteinerEarlyLegEnumeration.lean#L164) is exactly the expansion of accepted nonempty legs over the processed prefixes, with the original permanent fallback. The [Native execution](OnlineReachabilityPreservers/SteinerUnaryRoundingPrefixRowsMachine.lean#L432) repeats the copied rows over each supplied ordinal group, ready for adding the tier and trial fields. The [Graph-frame interface](OnlineReachabilityPreservers/SteinerUnaryForestRoundingJobsMachine.lean#L515) emits all original trial, tier and copied-rank triples from the graph-derived frame in this order. The [Native scheduling from the graph](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundingJobsMachine.lean#L218) generates the full schedule directly from the graph. The [Exact expanded round graph](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundingJobsMachine.lean#L83) proves what applying the original decisions to these jobs produces. The [Native original job correspondence](OnlineReachabilityPreservers/SteinerUnaryForestRoundingJobLegMachine.lean#L569) decodes the first live job and preserves every later scheduled job. The [Native original packet correspondence](OnlineReachabilityPreservers/SteinerUnaryForestOriginalTierPacketMachine.lean#L314) builds both views for the tier worker from one coordinate word and the fixed original input fields. The [Native original tier](OnlineReachabilityPreservers/SteinerUnaryForestOriginalTierFromPacketMachine.lean#L202) runs the resulting worker with one original coordinate word and retains the same success and exhaustion behavior. The [Native schedule-to-packet framing](OnlineReachabilityPreservers/SteinerUnaryForestScheduledTierFrameMachine.lean#L448) combines the live decoded job with the original input and preserves the complete continuation. The [Native scheduled tier](OnlineReachabilityPreservers/SteinerUnaryForestScheduledTierRunMachine.lean#L392) executes one decoded job and keeps its complete continuation available for expansion and the next iteration. The [native early replay](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedEarlyReplayMachine.lean#L250) returns the exact early purchase trace from the original graph, finite tape, and full arrival list, with a polynomial clock at fixed height and the late data retained. The [native late decision](OnlineReachabilityPreservers/SteinerUnaryOriginalLateDecisionMachine.lean#L737) computes the exact seed outcome and, after successful decoding, the late routing decision for one revealed original request in polynomial time at fixed height. The [native hub leg formatter](OnlineReachabilityPreservers/SteinerUnaryLateHubLegsMachine.lean#L297) turns its live hit reply and demand archive into the two [exact Section 5 requests](OnlineReachabilityPreservers/SteinerUnaryLateHubLegsMachine.lean#L28) for one hit. The [native hub purchase worker](OnlineReachabilityPreservers/SteinerUnaryLateHubPurchaseMachine.lean#L468) computes both restricted preservers from the original graph and supplied chronological leg lists, whose [exact joined edge set](OnlineReachabilityPreservers/SteinerUnaryLateHubPurchaseMachine.lean#L24) agrees with `hubPreserver` for the two admitted-hit projections. The [native hub coverage check](OnlineReachabilityPreservers/SteinerUnaryLateHubCoverageMachine.lean#L214) uses the original dimension and the purchased rows to return the [exact Section 5 flags](OnlineReachabilityPreservers/SteinerUnaryLateHubCoverageMachine.lean#L18). The [native prior-purchase queries](OnlineReachabilityPreservers/SteinerUnaryLateHubPriorMachine.lean#L368) feed the purchases computed from the previous leg histories directly to that coverage worker. The [native hub admission gate](OnlineReachabilityPreservers/SteinerUnaryLateHubAdmissionMachine.lean#L193) reads the resulting flag and gives the [two append operations](OnlineReachabilityPreservers/SteinerUnaryLateHubAdmissionMachine.lean#L20) of the late phase. The [native hub step](OnlineReachabilityPreservers/SteinerUnaryLateHubStepMachine.lean#L455) builds the query from the archived original demand and uses the resulting live coverage flag to return exactly the [new leg lists](OnlineReachabilityPreservers/SteinerUnaryLateHubStepMachine.lean#L438). The [exact chronological leg replay](OnlineReachabilityPreservers/SteinerLateHubLegReplay.lean#L55) proves that maintaining just the two ordered leg lists gives the hub projection of the phase rule after the early quota at every revealed prefix. The [original-input native hub step](OnlineReachabilityPreservers/SteinerUnaryOriginalLateHubStepMachine.lean#L460) routes one original request with the finite seed tape and passes the live graph, route, and request to admission, returning the [exact two leg additions](OnlineReachabilityPreservers/SteinerUnaryOriginalLateHubStepMachine.lean#L444). The [linear native late-request framer](OnlineReachabilityPreservers/SteinerUnaryLateHubFrameMachine.lean#L208) reads one row from the original chronological queue and emits the exact decision input while retaining the saved graph-and-seed frame and remaining queue. The [native chronological hub replay](OnlineReachabilityPreservers/SteinerUnaryLateHubReplayMachine.lean#L743) uses the live original-input admission step for each reveal and returns both complete histories in polynomial time at fixed height. Its [history correspondence](OnlineReachabilityPreservers/SteinerUnaryLateHubReplayMachine.lean#L770) applies at every revealed prefix once the seed is accepted and the early quota is reached. The [native chronological hub purchase run](OnlineReachabilityPreservers/SteinerUnaryLateHubReplayPurchaseMachine.lean#L532) computes both orientations from the original graph and the live histories, returning their exact joined rows in polynomial time at fixed height. The [Section 5 correspondence](OnlineReachabilityPreservers/SteinerUnaryLateHubReplayPurchaseMachine.lean#L178) identifies that set with the hub preserver after the early quota and successful seed decoding. The [native thin candidate gate](OnlineReachabilityPreservers/SteinerUnaryLateThinCandidateMachine.lean#L330) uses the supplied late reply and original request to produce an oriented candidate in either no-hit mode if the endpoints differ. Its [phase correspondence](OnlineReachabilityPreservers/SteinerUnaryLateThinCandidateMachine.lean#L28) identifies the additional duplicate check against the preceding thin history after the early quota. The [duplicate-aware thin replay](OnlineReachabilityPreservers/SteinerLateThinReplay.lean#L92) shows that prepending each new candidate to a newest-first history and reading it in chronological order gives the paper’s thin history at every late prefix, after the early quota and successful seed decoding. The [original-input native candidate program](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinCandidateMachine.lean#L306) feeds its live routing reply and request archive directly to the gate. It returns the [exact bare candidate row](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinCandidateMachine.lean#L290) or the empty word in polynomial time at fixed height. The [native thin history update](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinInsertionMachine.lean#L441) passes the live candidate to the membership and insertion worker, returning the [exact updated newest-first history](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinInsertionMachine.lean#L420) in polynomial time at fixed height. The [native chronological thin replay](OnlineReachabilityPreservers/SteinerUnaryLateThinReplayMachine.lean#L544) computes the exact history in newest-first row order from the original queue, saved graph and finite seed, and supplied history in polynomial time at fixed height. A [linear native row reversal](OnlineReachabilityPreservers/SteinerUnaryReverseCutRowsMachine.lean#L202) restores chronological order while preserving the direction of each request and the output suffix. The [native thin-cache reader](OnlineReachabilityPreservers/SteinerUnaryThinCacheFieldsMachine.lean#L238) separates the original graph and early and hub archives from the live keyed sample stream. Its [shortage branches](OnlineReachabilityPreservers/SteinerUnaryThinCacheFieldsMachine.lean#L269) preserve the canonical keys and any unread external bits and use the distinct sampler and decoder shortage tags. The [native paired-sample converter](OnlineReachabilityPreservers/SteinerUnaryThinCacheSamplesMachine.lean#L386) writes the [canonical rounding samples](OnlineReachabilityPreservers/SteinerUnaryThinCacheSamplesMachine.lean#L411) and [bare canonical arc keys](OnlineReachabilityPreservers/SteinerUnaryThinCacheSamplesMachine.lean#L435) in separate byte-reversed archives, preserving the following cache word. The [native cache stage](OnlineReachabilityPreservers/SteinerUnaryThinCachePacketMachine.lean#L246) passes the live keyed rows directly to the converter on a decoded reply and preserves the [exact shortage branches](OnlineReachabilityPreservers/SteinerUnaryThinCachePacketMachine.lean#L283). The [original-input cache worker](OnlineReachabilityPreservers/SteinerUnaryThinCacheOriginMachine.lean#L200) computes that cache from the original graph and finite bit tape in polynomial time at fixed height. It preserves the exact [sampling shortage](OnlineReachabilityPreservers/SteinerUnaryThinCacheOriginMachine.lean#L228) and [decoding shortage](OnlineReachabilityPreservers/SteinerUnaryThinCacheOriginMachine.lean#L243) results. The [native graph field reader](OnlineReachabilityPreservers/SteinerUnaryThinGraphFieldsMachine.lean#L303) computes both graph counts from the original header and the exact canonical cache keys, preserving the original graph order and following tape. The [canonical prepared thin trace](OnlineReachabilityPreservers/SteinerUnaryCanonicalThinTrace.lean#L32) starts with the exact dense zero table and gives the [formal Section 5 fractional loads](OnlineReachabilityPreservers/SteinerUnaryCanonicalThinTrace.lean#L73) on feasible requests. The canonical samples yield the [rounded arc set](OnlineReachabilityPreservers/SteinerUnaryCanonicalThinTrace.lean#L113) and [exact miss flag](OnlineReachabilityPreservers/SteinerUnaryCanonicalThinTrace.lean#L134) at any encoded load table. The [native zero-cell writer](OnlineReachabilityPreservers/SteinerUnaryThinZeroTableMachine.lean#L185) creates the exact delimited zero table from the supplied unary count and width and preserves a following suffix. From supplied unary vertex and distinct arc counts, the [native dense table builder](OnlineReachabilityPreservers/SteinerUnaryThinDenseZeroMachine.lean#L268) computes the cell count and width and writes one exact zero cell for every ordered pair. The [native rounding-factor worker](OnlineReachabilityPreservers/SteinerUnaryThinFactorMachine.lean#L190) produces the exact factor from the supplied unary threshold and original binary dimension. The [shared thin field layout](OnlineReachabilityPreservers/SteinerUnaryThinTraceLayout.lean#L103) reconstructs the exact two solver fragments for one revealed demand. Its [trace identity](OnlineReachabilityPreservers/SteinerUnaryThinTraceLayout.lean#L130) reconstructs the chronological encoding from one initial table. The [native single-request serializer](OnlineReachabilityPreservers/SteinerUnaryThinPacketWriterMachine.lean#L241) emits those exact marked fragments from the nine reversed field tapes in linear time, preserving each input field and any output continuation. The [native numeric worker](OnlineReachabilityPreservers/SteinerUnaryThinNumericFieldsMachine.lean#L300) computes the exact rounding factor and capacity ceiling from the two supplied unary graph counts, preserving them. The [native live thin solver](OnlineReachabilityPreservers/SteinerUnaryThinLiveSolveMachine.lean#L244) serves one supplied packet using the actual previous table and writes the exact new load table in reverse byte order and prepends the byte-reversed service record to the saved archive. Its [transition bound](OnlineReachabilityPreservers/SteinerUnaryThinLiveSolveMachine.lean#L233) is polynomial in the size of the current framed request and table. The [one-request native composition](OnlineReachabilityPreservers/SteinerUnaryThinPacketServeMachine.lean#L232) passes the writer’s actual packet to the solver and returns the exact updated load table and record. The [tape-layout theorem](OnlineReachabilityPreservers/SteinerUnaryThinPacketServeMachine.lean#L329) shows that clearing just the two endpoint tapes restores the persistent layout for the next arrival. The [native dense inputs](OnlineReachabilityPreservers/SteinerUnaryThinDenseInputsMachine.lean#L251) give the initial zero-load table and its ordered keys from the same two unary graph counts. The [native first-row reader](OnlineReachabilityPreservers/SteinerUnaryThinQueueFrameMachine.lean#L151) supplies the packet writer’s two directed endpoint fields while preserving the exact later queue and the separate saved word. The [native queue step](OnlineReachabilityPreservers/SteinerUnaryThinQueueStepMachine.lean#L333) serves one reveal and updates the live table and archive while preserving any later requests. Its [chronological fold](OnlineReachabilityPreservers/SteinerUnaryThinQueueTraceMachine.lean#L130) executes the supplied ready trace with one initial table in polynomial time. The [original-input initializer](OnlineReachabilityPreservers/SteinerUnaryThinCacheDimensionsMachine.lean#L265) passes its live accepted cache to the graph reader and returns the [exact counts](OnlineReachabilityPreservers/SteinerUnaryThinCacheDimensionsMachine.lean#L355) and [original graph, canonical keys, and sample words](OnlineReachabilityPreservers/SteinerUnaryThinCacheDimensionsMachine.lean#L371), with both seed-shortage cases checked. The [shared count stage](OnlineReachabilityPreservers/SteinerUnaryThinParametersMachine.lean#L214) returns the four solver parameters, and the [original-input composition](OnlineReachabilityPreservers/SteinerUnaryThinOriginalParametersMachine.lean#L334) obtains them from the actual graph and finite seed in polynomial time with the exact shortage replies. The [exact original-input startup words](OnlineReachabilityPreservers/SteinerUnaryThinOriginalStartupFields.lean#L53) identify the live graph and shared fields, with the initial table and canonical keys in the reveal program’s required byte order. The [native archive pass](OnlineReachabilityPreservers/SteinerUnaryThinStartupArchiveMachine.lean#L159) preserves every original tape while making the five reversed copies. The [native replay from the original graph and finite seed](OnlineReachabilityPreservers/SteinerUnaryThinOriginalPhase.lean#L45) passes those fields into the chronological worker for an already selected thin sequence. Its [native archive and fitted table](OnlineReachabilityPreservers/SteinerUnaryThinOriginalPhase.lean#L62) have the exact byte orientations, and under feasibility the [load correspondence](OnlineReachabilityPreservers/SteinerUnaryThinOriginalPhase.lean#L83) gives the formal fractional fold and cap. The [native late-prefix composition](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinPhaseMachine.lean#L238) supplies the actual filter output to the thin replay from the original graph and accepted finite seed. The [late trace match](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinOnline.lean#L48) identifies the selected rows from the start of the late phase with an empty thin history, and [the prefix sum bound](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinOnline.lean#L27) certifies polynomial work over all reveals at fixed height. The [service record alignment](OnlineReachabilityPreservers/SteinerUnaryThinServiceReplies.lean#L38) identifies the native records in chronological order. Under feasibility the [exact thin purchase identity](OnlineReachabilityPreservers/SteinerUnaryThinReplyRound.lean#L241) selects the original graph on any miss and the union of all rounded batches otherwise. The [native record fold](OnlineReachabilityPreservers/SteinerUnaryThinReplyFoldReplay.lean#L110) extracts that rounded stream and the [exact miss indicators](OnlineReachabilityPreservers/SteinerUnaryThinReplyFoldReplay.lean#L87) in linear time in the serialized records. The [native graph decision](OnlineReachabilityPreservers/SteinerUnaryThinReplyChooseGraphMachine.lean#L129) selects the original archived graph on a miss. The [original-input native purchase composition](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinPurchases.lean#L81) feeds the actual service archive and canonical original arc word into these workers under an accepted finite seed. It [returns the exact thin graph](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinPurchaseOnline.lean#L46) for feasible revealed arrivals, with a [polynomial total bound at fixed height](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinPurchaseOnline.lean#L77) across same-seed replays on revealed prefixes. The [native original-prefix program](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixMachine.lean#L270) takes one revealed prefix and finite seed, including both exhaustion outcomes. Its [single output tape](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixMachine.lean#L304) [represents the exact source graph](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixOutput.lean#L268) on feasible requests. The [same-seed prefix graphs](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixOnline.lean#L106) only add edges and preserve the revealed requests. Their [total native transitions](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixInputSize.lean#L66) are polynomial in the input counts at fixed height. The [native output expectation](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixOnline.lean#L193) uses one uniformly chosen fixed-length tape and gives the Theorem 21 rate. The [combined native guarantee](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixInputSize.lean#L173) fixes the same height for all inputs, requires the exact graph-dependent length of the fair tape, and gives native prefix outputs, irrevocable purchases, the expected rate and a single [original-input work bound](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixInputSize.lean#L111). It charges the graph-to-budget transitions, one fair-bit request per tally, one unit per written input symbol, and the native prefix replay transitions. The budget depends on the graph and height before any demands arrive. |
| Theorem 9 | A DAG algorithm with an arbitrary pointwise edge budget \(f(n,p,\sigma)\) lifts to general digraphs with at most \(2n\) additional edges. The displayed contraction in the proof can shrink the demand and endpoint counts. | The [exact original-label reduction](OnlineReachabilityPreservers/DagOriginalLabels.lean#L108) keeps the distinct demand list and all budget parameters, including either endpoint count. Its [prefix theorem](OnlineReachabilityPreservers/DagOriginalLabels.lean#L66) gives online monotonicity. The graph replaces each quotient edge by all corresponding original-label edges. The [four-vertex example](OnlineReachabilityPreservers/DagOriginalLabels.lean#L124) shows the source count can decrease under direct contraction, even when demand pairs remain distinct. The [contracted variant](OnlineReachabilityPreservers/DagReduction.lean#L202) still applies to monotone budgets. The [metered deduplication](OnlineReachabilityPreservers/AlgorithmSearchWork.lean) uses at most \(p^2\) pair-equality tests on a projected trace. The [native condensation](OnlineReachabilityPreservers/SteinerUnarySccCondensationMachine.lean#L505) returns the exact directed quotient and original crossing archive. The [combined native program](OnlineReachabilityPreservers/SteinerUnarySccLiftConnectorsMachine.lean#L341) lifts a supplied selected quotient list and computes both connector families with the same canonical label table. Its [edge set theorem](OnlineReachabilityPreservers/SteinerUnarySccLiftConnectorsMachine.lean#L392) gives the exact union when each selected pair has distinct endpoints. The [canonical connector lists](OnlineReachabilityPreservers/SteinerForestScheduledLegEndpoints.lean#L285) have the exact connector edge set and at most twice the original vertex count in rows. The [original-graph connector program](OnlineReachabilityPreservers/SteinerUnarySccOriginalConnectorMachine.lean#L365) computes the component table and both ordered connector lists from the original graph, while keeping the canonical graph orientations and the original graph archive. The [native quotient replay](OnlineReachabilityPreservers/SteinerUnarySccDemandReplayMachine.lean#L449) starts from the original graph and requests, then runs either checked priority rule on the computed condensation. The [native original-graph preserver](OnlineReachabilityPreservers/SteinerUnarySccPreserverMachine.lean#L716) lifts those same purchases and adds the internal connectors. Its [edge bound and preservation](OnlineReachabilityPreservers/SteinerUnarySccPreserverMachine.lean#L61) and [prefix guarantee](OnlineReachabilityPreservers/SteinerUnarySccPreserverMachine.lean#L52) identify the checked original-graph behavior. The [transposed native replay](OnlineReachabilityPreservers/SteinerUnarySccSourceMachine.lean#L413) gives the [exact Section 5 source-preserver edge set](OnlineReachabilityPreservers/SteinerUnarySccSourceMachine.lean#L22), with all crossing representatives chosen in the transpose before converting the output to original directions. |
| Algorithms 1 and 2, Lemma 10 | Forward and backward growth prefer a previously bought feasible edge at every vertex. Ordered compression keeps new-edge tails and the terminal in the forward case, or the origin and new-edge heads in the backward case. The family is acyclic, its size is exactly \(m+p\) on reachable processed requests starting with an empty preserver, and it excludes bridges with the first or last arc earlier than the river, respectively. | [Growth](OnlineReachabilityPreservers/Growth.lean) and [ordered compression](OnlineReachabilityPreservers/Bridges.lean) checked. The [native forward search](OnlineReachabilityPreservers/SteinerUnaryPriorityRawGraphPathMachine.lean#L378) derives both the vertex ranks and the search budget from the full graph word and returns the exact `forwardPath` result from the given purchased adjacency, using the least eligible rank in the preferred adjacency. The [native forward replay](OnlineReachabilityPreservers/SteinerUnaryPriorityForwardReplayMachine.lean#L510) consumes the requests in order and feeds each purchased adjacency into the next search. The [native backward replay](OnlineReachabilityPreservers/SteinerUnaryPriorityBackwardReplayMachine.lean#L540) runs the dual search in the transposed graph, with the same arrival order, then returns the purchased arcs in the original directions. |
| Theorem 11 | DAG upper bound for both endpoint promises. The printed proof uses Lemmas 12 and 13 when the average degree is large. | [Both orientations](OnlineReachabilityPreservers/Restricted.lean) use a direct count of collisions between new-edge tails, which uses the same earlier-edge conflicts as the forbidden-bridge proof and handles shared endpoints. The exact bound also covers small average degree. |
| Lemma 12 | Reverse-arrival insertion has a path with at least \(\ell/4\) vertices of degree at least \(d/4\) at insertion. | [Checked](OnlineReachabilityPreservers/RestrictedIncidence.lean) for any positive-mass finite family. The degree counts the current path and all previously inserted paths. The statement uses exact integer inequalities with denominators cleared. |
| Lemma 13 | For distinct sink-restricted requests and sufficiently large average degree, the compressed size satisfies \(\ell d\le O(\lvert S\rvert)\). | [Checked](OnlineReachabilityPreservers/RestrictedIncidence.lean) with constant 24 and \(d\ge2\), by combining the exact new-edge-tail estimate with \(p\le n\lvert S\rvert\). The checked argument uses the compressed mass including the terminal of each request. |
| Lemma 14, cited [8] | Independence lemma connects bridge-free path systems to extremal offline preserver size. The constructive direction uses minimally necessary edges and shortcutting, with tightness in the extremal sense. | The [DAG upper direction](OnlineReachabilityPreservers/OfflineIndependence.lean) and [exact acyclic lower construction](OnlineReachabilityPreservers/AcyclicOverlay.lean) are checked. The [general upper direction](OnlineReachabilityPreservers/OfflineBridgeExtremalUpper.lean#L56) bounds the actual lifted preserver by \(3M\) for positive budgets, with \(|E(H)|+p\le M+2n\) and \(M\) the unrestricted fully bridge-free maximum in the indexed simple-path convention. The [acyclic extremal lower bound](OnlineReachabilityPreservers/OfflineDemandLower.lean) uses exactly the original vertex and distinct-demand counts. The exact-count DAG lower constructions use Definition 1, which permits padding with unreachable pairs. The [unrestricted converse](OnlineReachabilityPreservers/OfflineBridgeConverse.lean#L315) gives a single DAG on exactly \(n\ge2\) vertices with exactly \(0\le p\le n^2\) distinct demands whose every preserver has at least \(M/24\) edges. Here \(M\) is the maximum over all fully bridge-free indexed simple path systems. The [consecutive-chain bound](OnlineReachabilityPreservers/OfflineConsecutiveEndpoint.lean#L197) applies after each vertex restriction. The [common-order subsequences](OnlineReachabilityPreservers/OfflineBridgeConverse.lean#L209) lose at most two incidences per vertex and keep every original last vertex. The [ordered-block reduction](OnlineReachabilityPreservers/OfflineOrderedBlocks.lean) gives an exact-count DAG lower bound within factor \(12b\) of the mass of any simple nonempty full-bridge-free family whose paths each have at most \(b\) increasing blocks in one order. One common numbering with at most one descent per path gives factor 24. If that numbering exists after pruning opposite intersections, the original mass is bounded within factor 48. [Coordinate triangles](OnlineReachabilityPreservers/TriangularCoordinatePaths.lean#L485) give fully bridge-free families requiring arbitrarily many blocks in any common numbering after pruning. The [subsequence reduction](OnlineReachabilityPreservers/OfflineOrderedBlocks.lean#L69) also uses the total mass retained by arbitrary increasing subsequences in a common order. The [component-visit construction](OnlineReachabilityPreservers/OfflineOrderedBlocks.lean#L184) keeps one vertex per strongly connected component of the precedence graph on each path. If each path meets each component in at most \(b\) vertices, it gives factor \(12b\), with the exact original vertex and distinct-demand counts. One vertex per visit can lose an arbitrarily large factor even after opposite pruning. If the incidence mass satisfies \(M\le C(n+J)\), where \(J\) counts all path-component visits, the [aggregate lower construction](OnlineReachabilityPreservers/OfflineComponentOrders.lean#L246) gives factor \(14C\) for \(n\ge 2\) and \(1\le p\le n^2\). It selects either the spanning path or the component-visit graph. The bound follows by summing [linear incidence caps](OnlineReachabilityPreservers/OfflineComponentOrders.lean#L276) in the separate components and gives [factor \(28C\)](OnlineReachabilityPreservers/OfflineComponentOrders.lean#L314) when the caps are applied after opposite pruning. A [lattice family with private return paths](OnlineReachabilityPreservers/OverlayLowerAudit.lean#L509) gives arbitrarily large \(M/(n+J)\) even after pruning, with every path in one precedence component. A uniform bound on the mass retained by independently ordered subsequences within each component would extend to the whole family. [Component proofs](OnlineReachabilityPreservers/OfflineComponentOrders.lean) The [converse in two demand regimes](OnlineReachabilityPreservers/OfflineConverseRegimes.lean) allows cyclic simple path systems with no full bridge through size four and proves the bound when \(p^2\le K n\) or \(n^2\le Kp\), with factor \(C K\). It combines Theorem 43 with linear lower constructions. The overlay uniqueness step fails [even with unique intersections](OnlineReachabilityPreservers/UniqueSplitAudit.lean). The [unbounded gap for the cited overlay](OnlineReachabilityPreservers/OverlayLowerAudit.lean) shows that even a constant-factor edge lower bound can fail for that graph and those endpoint demands. The [acyclic lattice family](OnlineReachabilityPreservers/OverlayLowerAudit.lean) forces \(L^7\) edges on \(4(L+1)L^5\) vertices with exactly \(L^6\) distinct feasible demands for \(L\ge1\). The [all-sizes lattice lower bound](OnlineReachabilityPreservers/OfflineLatticeLower.lean) gives a DAG forcing \(\Omega(n+p+n^{2/3}p^{1/2})\) edges at every exact count \(n\ge 2\), \(1\le p\le n^2\). A [multidimensional lattice](OnlineReachabilityPreservers/OverlayLowerAudit.lean) uses one coordinate for the squared norm of the slope vector. For any positive number of free slope coordinates, Lean fits the grid to the exact vertex and demand budgets. With \(d-1\) slope coordinates the [lower rate](OnlineReachabilityPreservers/OfflineLatticeLower.lean) is \(n^{2/(d+1)}p^{(d-1)/d}\) for \(d\ge2\), with a constant depending on \(d\). The [all-range comparison with a polynomial loss](OnlineReachabilityPreservers/OfflineConverseRegimes.lean) combines three lattice rates with Theorem 43. Its loss factor is \(C n^{(7-8/\sqrt{2})/10}\). At \(p=n^{6/5}\), the unrestricted collection of normalized lattice powers is bounded by \(n^{13/10}\), which is attained by the two- and three-coordinate rates. |
| Algorithm 3 and Theorem 15 | For a deterministic current-state path rule with a uniform prefix budget \(F\) at \(p>0\), buy paths with more than \(F/p\) missing edges before assigning the remaining paths against the frozen graph. Fewer than \(p\) such purchases, and any \(p\) preassigned paths have union size at most \(2F\). Use the allowed demand domain for the restricted case. | [Checked](OnlineReachabilityPreservers/KnownBudget.lean), with strict integer comparison and preservation of the rule's paths. |
| Algorithms 4–5 and Theorem 16 | Precompute Algorithm 3 at positive dyadic budgets \(q\) starting at a linear-cost threshold. The arrival index chooses its first covering budget. Footnote 4 requires the sum of dyadic bounds to be dominated by the final term and bounded doubling of the bound. For \(p\) below the starting threshold, use the linear term directly. Domains and planned budgets can be capped by the finite pair population or the number of distinct arrivals. | [Checked](OnlineReachabilityPreservers/IndexSensitive.lean) under the two growth inequalities specified by footnote 4, with explicit constants and executable dyadic selection. |
| Theorem 17, cited [24] | Randomized polynomial-time online UDSF with competitive ratio \(O(n^{2/3+\varepsilon})\). | The stronger fixed-trace [finite-tape expected theorem](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixOnline.lean#L193) gives the expected rate with a [total native transition bound](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixInputSize.lean#L66) at fixed height. The original [24] implementation remains cited background. |
| Theorem 18, cited [21] | Early-pair algorithm. The printed \(T^{1/2-\varepsilon}\) conflicts with the \(T^{1/2+\varepsilon}\) exponent used later in Section 5. The cited result [21] gives the latter exponent with graph polylogarithms. | A replacement [unit-cost algorithm](OnlineReachabilityPreservers/SteinerEarlyRound.lean) on fixed feasible traces of distinct non-self requests has an [explicit mean cost](OnlineReachabilityPreservers/SteinerOnlineRounding.lean) and a [standalone expected rate](OnlineReachabilityPreservers/SteinerCompetitive.lean) of \(K(1+\log n)^{h+4}T^{1/2+\varepsilon}\,\mathrm{OPT}\), with one fixed positive height \(h\) and constant \(K\) for each \(\varepsilon>0\). The demand-dependent bound holds for every prefix. The proof uses the [rooted-tree comparison](OnlineReachabilityPreservers/SteinerJunction.lean), [height-reduction intervals](OnlineReachabilityPreservers/SteinerHeightIntervals.lean) and [fractional forest](OnlineReachabilityPreservers/SteinerForestNetwork.lean). It supplies the early phase of Theorems 8 and 21. The [demand-dependent rate](OnlineReachabilityPreservers/SteinerCompetitive.lean#L256) grows as \(T^{1/2+\varepsilon}\) times a graph polylogarithm. The [native early replay](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyInputMachine.lean#L222) starts from the original graph, tape and supplied early arrival prefix with a fixed-height polynomial bound. The original buy-at-bulk algorithm remains cited background. |
| Theorem 19, cited [6] | Randomized polynomial-time online thin-demand algorithm with expected cost \(\widetilde O(\tau)\,\mathrm{OPT}\). | The replacement [cut-cover algorithm](OnlineReachabilityPreservers/SteinerThinCover.lean) and [fixed-threshold rounding](OnlineReachabilityPreservers/SteinerThinRound.lean) check irrevocable feasibility for every realization and the expected edge cost on fixed traces of distinct non-self thin requests. The [separator](OnlineReachabilityPreservers/SteinerCutFlow.lean) uses bounded unit augmentations. The [native original-input thin phase](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinPurchases.lean#L81) and its [cumulative prefix clock](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinPurchaseOnline.lean#L77) use the Section 5 threshold. For arbitrary τ, the [standalone word-work theorem](OnlineReachabilityPreservers/SteinerThinStandaloneWork.lean#L61) checks the expected rate, monotonicity and polynomial recorded work for every feasible prefix with a supplied unique arc list and arc index. All prefixes use the same sample, and the expectation uses the uniform product law. [Theorem 19 for simple routes](OnlineReachabilityPreservers/SteinerThinSimpleTraceWork.lean#L75) proves the same rate, feasible monotone prefixes and the polynomial word bound on fixed feasible traces whose non-self pairs have at most τ simple-route vertices, with repetitions and self-pairs. The proof counts cuts on the simple-route support and the evaluator uses the interval-based cut-cover algorithm. The [Theorem 19 size bound with high probability](OnlineReachabilityPreservers/SteinerThinSimpleTraceWork.lean#L130) has the same asymptotic order and failure probability at most two over the square of the positive vertex count for each fixed trace. The [fixed fair-bit evaluator](OnlineReachabilityPreservers/SteinerThinSimpleFairBits.lean#L53) uses at most \(2|E|^2\) fair bits and retains both guarantees up to a factor of \(e\) in the mean and failure probability. It [charges each residue update](OnlineReachabilityPreservers/SteinerThinFairBitDecoderWork.lean#L39), uses the same array on every prefix, and caps the cutoff at the vertex count. The [native residue block decoder](OnlineReachabilityPreservers/SteinerUnaryThinModuloBlock.lean#L356) reads a supplied big-endian block and returns the exact low-first remainder, retaining the supplied unary divisor and the quotient. The [fair-width transition bound](OnlineReachabilityPreservers/SteinerUnaryThinModuloBlock.lean#L375) uses the prescribed block width and a positive arc count. The [native width computation](OnlineReachabilityPreservers/SteinerUnaryThinModuloWidth.lean#L228) returns that exact width from the unary arc count in linear time, with the source count preserved. The [joined native fixed-word reader](OnlineReachabilityPreservers/SteinerUnaryThinSeedWordFrame.lean#L329) prepares both headers from those counts and parses the supplied raw bit stream with a quadratic transition bound in the arc count. It [returns the exact blocks and untouched suffix](OnlineReachabilityPreservers/SteinerUnaryThinSeedWordFrame.lean#L354) when all prescribed bits are present. A short stream returns the empty result. The [next-block transfer](OnlineReachabilityPreservers/SteinerUnaryThinSeedNextBlock.lean#L91) consumes one marked word and leaves the unread queue untouched. The [joined native modulo worker](OnlineReachabilityPreservers/SteinerUnaryThinSeedBlockResidue.lean#L200) returns the exact low-first residue from that word, and [runs in polynomial time at the prescribed width](OnlineReachabilityPreservers/SteinerUnaryThinSeedBlockResidue.lean#L208). The [exact return tapes](OnlineReachabilityPreservers/SteinerUnaryThinSeedBlockResidue.lean#L245) retain the divisor and return the quotient separately. The [native residue loop](OnlineReachabilityPreservers/SteinerUnaryThinSeedResidues.lean#L374) restores the worker at each block boundary, retaining the divisor and unread input. The [exact reversed archive](OnlineReachabilityPreservers/SteinerUnaryThinSeedResidues.lean#L156) contains the chronological rank encoding in reverse tape order. On the [full fair array](OnlineReachabilityPreservers/SteinerUnaryThinSeedResidues.lean#L396), it returns all the exact residues in a cubic number of transitions in the arc count. The [joined raw-seed machine](OnlineReachabilityPreservers/SteinerUnaryThinSeedRanks.lean#L205) computes the width, frames the supplied raw bits and decodes the complete array on the same tapes. The [return tape layout](OnlineReachabilityPreservers/SteinerUnaryThinSeedRanks.lean#L110) retains the computed width, arc count, unread suffix and rank archive. A [short input](OnlineReachabilityPreservers/SteinerUnaryThinSeedRanks.lean#L225) leaves an empty input tape and preserves the prior archive. The [native pairing worker](OnlineReachabilityPreservers/SteinerUnaryThinSeedArcPairs.lean#L240) combines the supplied arc and rank words in the exact service record format, placing the reversed new records in front of the old archive. Its [bounded-width clock](OnlineReachabilityPreservers/SteinerUnaryThinSeedArcPairs.lean#L278) charges the number of arcs and the endpoint and rank widths. The [joined sample packet machine](OnlineReachabilityPreservers/SteinerUnaryThinSeedPackets.lean#L270) decodes raw bits and pairs the live ranks directly with the supplied arc word. Its [exact return tapes](OnlineReachabilityPreservers/SteinerUnaryThinSeedPackets.lean#L155) preserve any unread bits and prepend the new reversed service records. A [short seed](OnlineReachabilityPreservers/SteinerUnaryThinSeedPackets.lean#L321) leaves the arc queue and prior archive intact. The [original-graph sample machine](OnlineReachabilityPreservers/SteinerUnaryThinCanonicalSeedPackets.lean#L320) computes the distinct arc count and canonical order from the original graph, then returns the exact selector sample archive. It uses [one prescribed-width block per distinct arc](OnlineReachabilityPreservers/SteinerUnaryThinCanonicalSeedPackets.lean#L295) and a [polynomial clock in the original encoded graph length](OnlineReachabilityPreservers/SteinerUnaryThinCanonicalSeedPackets.lean#L372). Its [short branch](OnlineReachabilityPreservers/SteinerUnaryThinCanonicalSeedPackets.lean#L349) preserves the original and canonical graph tapes and prior sample archive. The [joined native interval-thin selector](OnlineReachabilityPreservers/SteinerUnaryThinFairSelection.lean#L269) shares the original graph and live sample archive with this preparation. It uses the supplied raw graph, unary vertex count, cutoff, arrivals and bits on one physical machine and returns the [exact directed graph word](OnlineReachabilityPreservers/SteinerUnaryThinFairSelection.lean#L321). A [short seed](OnlineReachabilityPreservers/SteinerUnaryThinFairSelection.lean#L333) stops before service with the arrival queue retained. The [complete clock](OnlineReachabilityPreservers/SteinerThinNativeFairInterval.lean#L73) bounds this execution in the original input lengths and the [polynomial run](OnlineReachabilityPreservers/SteinerThinNativeFairInterval.lean#L96) returns the exact selected arc word for any supplied prefix. The [fair-bit guarantee on mixed traces](OnlineReachabilityPreservers/SteinerThinNativeFairInterval.lean#L120) assumes a comparison subgraph serves every interval-thin request in the fixed trace. The same prescribed array serves those requests on all prefixes with irrevocable purchases and gives expected-size and exceedance bounds relative to the comparison subgraph. The [probability transfer](OnlineReachabilityPreservers/SteinerThinModuloSampling.lean#L169) compares each bit-sampler event to its uniform-threshold counterpart. The [threshold re-encoding](OnlineReachabilityPreservers/SteinerThinRescaledThresholds.lean#L10) takes the integer floor after scaling by the ratio of two positive factors. It preserves each strict rounding comparison. The [trace equality](OnlineReachabilityPreservers/SteinerThinRescaledThresholds.lean#L73) preserves the service records and updated table. The [native rank worker](OnlineReachabilityPreservers/SteinerUnaryThinScaledRank.lean#L431) computes the natural quotient of the scaled rank with two supplied unary factors. A zero divisor returns zero. Its [return tapes](OnlineReachabilityPreservers/SteinerUnaryThinScaledRank.lean#L449) retain both factors and contain the canonical low-first quotient. Its [transition bound](OnlineReachabilityPreservers/SteinerUnaryThinScaledRank.lean#L457) uses the rank bit width and the supplied rank and factor magnitude bounds. The [unary factor worker](OnlineReachabilityPreservers/SteinerUnaryThinFactorTallies.lean#L195) computes the clipped-cutoff factor from the original cutoff and unary vertex count. Its [dimension version](OnlineReachabilityPreservers/SteinerUnaryThinFactorTallies.lean#L213) takes the binary dimension as cutoff. The [paired factor run](OnlineReachabilityPreservers/SteinerUnaryThinRoundingFactorPair.lean#L247) produces that binary dimension and both unary factors directly from the original cutoff and unary dimension. The [marked-rank worker](OnlineReachabilityPreservers/SteinerUnaryThinScaledRankRecord.lean#L252) scales one input record on its live queue, preserves both supplied factors and the unread suffix, and prepends the reversed output rank and its marker to the old archive. Its [bounded clock](OnlineReachabilityPreservers/SteinerUnaryThinScaledRankRecord.lean#L269) depends on the rank width and the supplied magnitude caps. The [native packet loop](OnlineReachabilityPreservers/SteinerUnaryThinScaledSamplePackets.lean#L304) preserves the endpoint order in every record and returns the exact reversed stream of re-encoded thresholds followed by the old archive. The [joined preparation](OnlineReachabilityPreservers/SteinerUnaryThinScaledPacketPreparation.lean#L230) computes the live factors, re-encodes all the supplied sample ranks, and returns the dimension in binary. The [original-input threshold generator](OnlineReachabilityPreservers/SteinerUnaryThinFairThresholds.lean#L263) generates that input from the original graph and fair seed, shares the sample archive between stages, and preserves the unread seed suffix. Its [polynomial clock](OnlineReachabilityPreservers/SteinerUnaryThinFairThresholds.lean#L347) uses the original input lengths. A [short seed](OnlineReachabilityPreservers/SteinerUnaryThinFairThresholds.lean#L321) leaves the prior archive and cutoff available and halts before computing the factors. The [native simple-route run](OnlineReachabilityPreservers/SteinerUnaryThinServiceSimpleGraphs.lean#L31) accepts supplied re-encoded rows and admits all first non-self requests at the vertex-count cutoff. On that admitted list, its rounding and selected graph equal those with the factor at the clipped user cutoff. The [native output under the simple-route promise](OnlineReachabilityPreservers/SteinerUnaryThinServiceSimpleGraphs.lean#L74) assumes a comparison subgraph serves the fixed simple-route-thin trace. One fixed threshold vector preserves all requests on every prefix with irrevocable purchases. The independent uniform law on the original thresholds before re-encoding gives both the expected-size and high-probability bounds. A [length bound on the re-encoded sample word](OnlineReachabilityPreservers/SteinerUnaryThinServiceSimpleClock.lean#L8) charges each rank by the positive native factor times the arc count. The [native execution clock](OnlineReachabilityPreservers/SteinerUnaryThinServiceSimpleClock.lean#L84) composes the selector polynomial with a cubic bound in the original graph, cutoff, dimension and request lengths. It covers execution with the prepared threshold rows. The [native output under the finite fair-bit law](OnlineReachabilityPreservers/SteinerThinNativeSimpleFairBits.lean#L19) uses one fixed array of at most \(2|E|^2\) bits to determine those rows. It transfers the expected-size and exceedance bounds to the exact native graph and preserves all feasible prefixes. The [complete native simple-route run](OnlineReachabilityPreservers/SteinerUnaryThinFairSimpleSelection.lean#L362) passes the rescaled thresholds and binary vertex count from the original-input generator directly to the selector. The [short case](OnlineReachabilityPreservers/SteinerUnaryThinFairSimpleSelection.lean#L435) keeps the pending raw requests. The [exact output and polynomial clock](OnlineReachabilityPreservers/SteinerThinNativeRawFairSimple.lean#L52) charge the original tape lengths. The [cumulative polynomial](OnlineReachabilityPreservers/SteinerThinNativeRawFairPrefixes.lean#L41) bounds the total when one run is made for each revealed prefix with the same fair array. The [joint original-input theorem](OnlineReachabilityPreservers/SteinerThinNativeRawFairSimple.lean#L72) gives this native run and the bit budget, feasible irrevocable prefixes, expected-size and exceedance guarantees under the simple-route promise on a fixed trace. The comparison subgraph \(Z\) is a subgraph of the input graph and must serve every request. The [expected rate](OnlineReachabilityPreservers/SteinerThinNativeRawFairSimple.lean#L109) is at most \(16e\tau(\lfloor\log_2\max(1,n)\rfloor+1)^2|Z|\), with zero cost at cutoff zero. The [arbitrary-arrival theorem](OnlineReachabilityPreservers/SteinerThinOriginalTraceWork.lean#L175) checks mixed traces whose thin requests are all served by a comparison subgraph, and preserves every thin request on every prefix, including repeats and self-pairs. The [total word bound](OnlineReachabilityPreservers/SteinerThinOriginalTraceWork.lean#L146) charges classification and repeat scans using the original arrival count. The [native original-graph classifier](OnlineReachabilityPreservers/SteinerUnaryLateIntervalOriginalMachine.lean#L484) tests one arrival from the encoded graph and request, an all-vertex probe list, an empty sample and the clipped unary cutoff. The [native binary cutoff conversion](OnlineReachabilityPreservers/SteinerBinaryClippedThresholdMachine.lean#L282) returns that cutoff in time polynomial in the unary vertex count and the supplied cutoff bit width. The [native framer](OnlineReachabilityPreservers/SteinerUnaryThinClassifierFrameMachine.lean#L254) joins four prepared fields, the empty sample and a preserved suffix in the exact classifier input. The [binary-frame composition](OnlineReachabilityPreservers/SteinerUnaryThinClassifierBinaryFrameMachine.lean#L272) passes the native clipped tallies directly into that output from the raw bits, unary cap and other three supplied fields. The [joined admission worker](OnlineReachabilityPreservers/SteinerUnaryThinAdmissionMachine.lean#L339) connects the classifier to the first non-self occurrence check. Its [exact admission flag and polynomial bound](OnlineReachabilityPreservers/SteinerUnaryThinAdmissionMachine.lean#L434) use the supplied graph-query frame and previously admitted history frame. The [single native binary admission run](OnlineReachabilityPreservers/SteinerUnaryThinBinaryAdmissionMachine.lean#L242) assembles that query using the actual binary cutoff decoder, then tests eligibility and novelty. Its polynomial transition bound also charges the supplied cutoff bit width. The graph query fields and the previously admitted history frame are provided. A separate [native history framer](OnlineReachabilityPreservers/SteinerUnaryThinHistoryFrameMachine.lean#L171) joins the encoded next request and chronological history in the exact novelty input with both source words preserved and a polynomial clock. The [connected one-arrival program](OnlineReachabilityPreservers/SteinerUnaryThinBinaryHistoryAdmissionMachine.lean#L195) feeds that output directly to admission, returns the two replies and keeps the encoded candidate and history. Its bound includes both input framers and both admission tests. A separate [native history update](OnlineReachabilityPreservers/SteinerUnaryThinHistoryUpdateMachine.lean#L146) reads the admission flag and computes the exact newest-first word for the updated eligible trace in at most six times the vertex count plus five transitions. The [single native reveal and update](OnlineReachabilityPreservers/SteinerUnaryThinAdmissionHistoryStepMachine.lean#L181) uses the live admission flag, keeps both test replies, and produces the exact saved history for the extended prefix. Its polynomial clock uses supplied encoded graph query fields, cutoff bits, and request and history words. The [native request encoder](OnlineReachabilityPreservers/SteinerUnaryThinRequestEncodingMachine.lean#L178) converts the original request word into the graph query row and preserves the original for the novelty test. It also preserves the order of a supplied list of rows. The [combined native reveal](OnlineReachabilityPreservers/SteinerUnaryThinRawArrivalStepMachine.lean#L336) sends the exact graph-query row directly from the original arrival word to admission and returns the updated history. Its polynomial transition bound includes that conversion, and the encoded graph and vertex probes are supplied. The [native probe-generating reveal](OnlineReachabilityPreservers/SteinerUnaryThinProbeArrivalMachine.lean#L245) copies the unary vertex count, generates the exact diagonal probe rows and writes them directly to the interval classifier’s probe field. Both the request query field and the probe field start empty. The added work is quadratic in the vertex count. The [next-row reader](OnlineReachabilityPreservers/SteinerUnaryThinNextArrivalMachine.lean#L152) transfers exactly one original row from the chronological queue, preserving its order and both unread suffixes. The [native reset](OnlineReachabilityPreservers/SteinerUnaryThinHistoryResetMachine.lean#L118) keeps the newest-first history and empties the other tapes in one transition per erased symbol plus two. The [native archive loader](OnlineReachabilityPreservers/SteinerUnaryThinArchivedInput.lean#L73) copies the saved graph, binary cutoff and unary count into the exact typed reveal frame, preserving the originals, candidate and saved history. Its clock charges the lengths of the three copied words. The [native chronological admission loop](OnlineReachabilityPreservers/SteinerUnaryThinChronologicalAdmission.lean#L539) connects the reader, cached input loader, admission step and reset. It returns the exact newest-first eligible history for every supplied trace, including repeats and self-pairs. A [polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryThinChronologicalAdmission.lean#L565) includes the raw queue length in arrivals, vertex and arc-row counts, cutoff bit width and encoded graph length. The [native chronological row formatter](OnlineReachabilityPreservers/SteinerUnaryThinChronologicalRows.lean#L124) recodes the preserved original history onto the existing row reverser and emits exactly the chronological directed service rows. It also preserves the original history and the typed output suffix. The [native ordered-arrival program](OnlineReachabilityPreservers/SteinerUnaryThinOrderedArrivals.lean#L149) sends that history directly from the admission loop into the formatter. It preserves the input archives and adds a quadratic term to the [transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinOrderedArrivals.lean#L203). The [native raw rounding-factor worker](OnlineReachabilityPreservers/SteinerUnaryThinRawFactor.lean#L293) clips a copy of the binary cutoff at the vertex count and converts a copy of the unary count. It returns the exact factor at that cutoff while retaining the two original words. Its transition bound is polynomial in the vertex count and cutoff bit width. The [combined native rows and factor](OnlineReachabilityPreservers/SteinerUnaryThinOrderedFactor.lean#L148) computes both fields on one frame from the original queue and cutoff. It keeps the graph, cutoff, count, newest-first raw history and carried suffix. The [clipping lemma](OnlineReachabilityPreservers/SteinerUnaryThinOrderedFactor.lean#L214) identifies the admitted trace at the clipped cutoff with the one at the supplied cutoff. A [single polynomial](OnlineReachabilityPreservers/SteinerUnaryThinOrderedFactor.lean#L232) bounds the combined transitions. The [raw graph canonicalizer](OnlineReachabilityPreservers/SteinerUnaryThinRawArcRows.lean#L179) copies the original graph directly to the existing canonical arc worker. It outputs the distinct directed rows in canonical arc rank order and retains the original graph. Its clock adds a linear copy and one halt to canonicalization. A [native arc-row counter](OnlineReachabilityPreservers/SteinerUnaryThinArcRowCount.lean#L187) returns the unary row count and the reversed service word, preserving the original order on its own tape. It uses two scans over the encoded word. The [joined native preparation](OnlineReachabilityPreservers/SteinerUnaryThinGraphPreparation.lean#L192) connects the ordered requests and factor with the live canonicalizer and arc counter, preserving the original graph. It returns the canonical arc word, its byte reversal, and the distinct-arc count in a [polynomial clock](OnlineReachabilityPreservers/SteinerUnaryThinGraphPreparation.lean#L274). The [combined native dense initialization](OnlineReachabilityPreservers/SteinerUnaryThinDensePreparation.lean#L175) uses those two live unary counts to create the initial zero cells and all ordered endpoint keys. The [exact return chart](OnlineReachabilityPreservers/SteinerUnaryThinDenseInputsMachine.lean#L265) includes the saved zero cell and dimension copy. A [quartic addition](OnlineReachabilityPreservers/SteinerUnaryThinDensePreparation.lean#L244) to the previous clock covers this step under the original graph size bound. The [native service word preparation](OnlineReachabilityPreservers/SteinerUnaryThinServiceWords.lean#L210) converts the unary arc count to the exact binary ceiling and copies its byte reversal, together with the reversals of the factor, dense keys and initial table. All source words are restored. The bound charges their actual lengths. The [combined native service preparation](OnlineReachabilityPreservers/SteinerUnaryThinServicePreparation.lean#L187) returns the ordered requests and the deterministic service fields on the same frame. It uses the live arc count, factor, keys and table and retains the earlier tapes. A [polynomial clock](OnlineReachabilityPreservers/SteinerUnaryThinServicePreparation.lean#L266) covers this preparation. The [native original-input service replay](OnlineReachabilityPreservers/SteinerUnaryThinServiceReplay.lean#L325) connects these live tapes and a supplied typed threshold stream to the native service worker. It consumes the admitted queue and returns the exact reversed records and final load table. Its bound adds the queue polynomial at the vertex count plus the encoded service trace length, and one transition. The [quartic bound on the serialized service frame](OnlineReachabilityPreservers/SteinerUnaryThinServiceReplayClock.lean#L74) charges the initial dense cells and all comparison packets by the sum of the original tape lengths. The [original-input polynomial run](OnlineReachabilityPreservers/SteinerUnaryThinServiceReplayClock.lean#L195) composes that bound with the native preparation and queue clocks. The [native prepared service](OnlineReachabilityPreservers/SteinerUnaryThinTraceForFactor.lean#L253) has a polynomial bound in the graph and admitted-request counts and factor width at every supplied factor. A single [prepared native machine](OnlineReachabilityPreservers/SteinerUnaryThinPreparedPipelineMachine.lean#L540) accepts a prepared trace frame, encoded original fallback graph and opaque carry. It moves the actual service archive through collection and graph selection and bounds all of these transitions. Its [exact selected graph](OnlineReachabilityPreservers/SteinerUnaryThinPreparedArrivals.lean#L36) inherits the prefix and expected cost bounds on arbitrary arrivals after typed admission and at the prescribed rounding factor. The [original-input native selection run](OnlineReachabilityPreservers/SteinerUnaryThinServiceSelection.lean#L356) copies the live reverse record archive into the chronological collector and passes the resulting arc and miss words to the graph selector. It returns the exact selected graph word and the miss flags, preserving the replay archives. Its additional clock charges the live record archive and the final halt. On a miss it also charges clearing the rounded arc word and copying the archived original word. The [input-length polynomial for the selection run](OnlineReachabilityPreservers/SteinerUnaryThinServiceSelectionClock.lean#L60) charges the live record and canonical arc words by the number of transitions that produce them. The record archive bounds the rounded word’s length. The [canonical-sample native run](OnlineReachabilityPreservers/SteinerUnaryThinServiceOriginalGraphs.lean#L39) returns the checked graph in the [designated output tape format](OnlineReachabilityPreservers/SteinerUnaryThinServiceOriginalGraphs.lean#L28). The [original-input interval-thin guarantee](OnlineReachabilityPreservers/SteinerUnaryThinServiceOriginalGraphs.lean#L68) assumes a comparison subgraph serves every interval-thin request. Each supplied threshold vector gives preservation and irrevocable purchases over all prefixes. The expected final size bound uses independent uniform thresholds, with the cutoff clipped at the vertex count for rounding. |
| Lemma 20, cited [24] | Terminal incidences give \(\mathrm{OPT}\ge\sqrt p\) for distinct non-self demands. | [Checked](OnlineReachabilityPreservers/SteinerCounting.lean) as \(p\le\mathrm{OPT}^2\) for sets and nontrivial online traces. |
| Lemma 22 | Among \(p'\) nontrivial demands hit by the sampled hubs, each creates at least one previously unsatisfied terminal–hub connection. This implies \(p'\le 2\lvert S\rvert\,\mathrm{OPT}\) using oriented terminal incidence. | [Checked](OnlineReachabilityPreservers/SteinerCounting.lean) for every offline solution, with a monotone preserver and both hub subrequests served. |

The [weighted fractional cover](OnlineReachabilityPreservers/SteinerWeightedCover.lean)
provides a capacity-update routine for explicitly listed binary cuts.
It covers every revealed batch and bounds the update count
and objective by a logarithmic factor times an integral hitting solution,
with an additive baseline of at most one in the normalized objective.
The [integer capacity comparison](OnlineReachabilityPreservers/SteinerRoundedCapacities.lean)
checks an extra normalized cost of at most one. The
[general cut separator](OnlineReachabilityPreservers/SteinerCutFlow.lean)
supports the integer cutoff used for that comparison.
Its `ValidArcFlow.decompose_capacity` extracts a list of simple unit routes
whose incidence on every arc is bounded by that arc's capacity.
The [weighted network run](OnlineReachabilityPreservers/SteinerWeightedNetwork.lean)
uses actual separating cuts and certifies flow in the graph of each request
with its own free attachments. The rounded normalized objective pays an
additive baseline of at most two and a logarithmic factor times the
chosen integral solution.
The [height-block proof](OnlineReachabilityPreservers/SteinerHeightBlocks.lean)
constructs the shortened segments on the original rooted routes, checks
their concatenation, and bounds their weighted cost. The
[inward metric tree](OnlineReachabilityPreservers/SteinerHeightTree.lean)
has depth at most the given limit. Any selected links expand to original
edges at cost at most their weights. The
[forward height reduction](OnlineReachabilityPreservers/SteinerHeightEmbedding.lean)
embeds any inward arborescence with at most \(k\) designated terminals
into the fixed template. The selected links preserve the terminal labels
and cost at most \(4h k^{1/h}\) times the original unit-cost tree size.
The [paired forest](OnlineReachabilityPreservers/SteinerHeightForest.lean)
keeps every group path within one root. A feasible original solution
of size \(M\) gives a forest solution of cost at most
\(12h p^{1/h}(\lfloor\sqrt p\rfloor+1)M\). The
[forest network](OnlineReachabilityPreservers/SteinerForestNetwork.lean)
uses those links to prove feasibility and the cost bound for the actual
fractional online run. Zero-cost metric links are always free. Leaf
attachments are local to the current source and sink groups. The
[flow decomposition on this forest](OnlineReachabilityPreservers/SteinerForestFlow.lean)
assigns each unit path to the same root on both sides. It supplies equal
terminal mass on the two sides of each root, bounded by the capacities
on all ancestor links. With \(H\)
denoting the template vertex set, the capacity scale is at most
\(\max(1,n|H|^2)\). The [tree rounding probability](OnlineReachabilityPreservers/SteinerTreeRounding.lean)
gives a one-sided success probability of at least \(1/(h+1)\) when
the ancestor marginals dominate a unit terminal flow. Its proof uses
independent finite thresholds and the common-prefix second moment.
The [dyadic threshold construction](OnlineReachabilityPreservers/SteinerDyadicRounding.lean)
makes these marginals computable from integer capacities. It caps them
at the active root's scale and takes ancestor minima. The thresholds
give the exact normalized marginals and preserve the one-sided
probability bound when the integer terminal mass fits.
The [paired rounding trial](OnlineReachabilityPreservers/SteinerForestRounding.lean)
selects actual metric links using shared root gates and independent
thresholds within each side of a root. If the fractional state covers
a request, one trial misses it with probability at most
\(\exp(-1/(4(h+1)^2))\). A [fixed-tier cost bound](OnlineReachabilityPreservers/SteinerOnlineRounding.lean)
controls the chance that a paid link is ever selected across prefixes.
The proof counts ancestor capacity profiles and uses the final monotone
capacities. The [early integral algorithm](OnlineReachabilityPreservers/SteinerEarlyRound.lean)
uses independent trials to amplify success, keeps all prior purchases, and falls back to the
input graph on a miss. For a fixed feasible sequence of distinct
requests with positive height, the expected fallback cost is at most
two edges. The [explicit early cost theorem](OnlineReachabilityPreservers/SteinerOnlineRounding.lean)
then adds the expected original expansion cost, using the total paid
fractional capacity and the number of trials, tiers and profiles.
The [early rate](OnlineReachabilityPreservers/SteinerCompetitive.lean)
chooses one height for each positive exponent slack and absorbs the
polylogarithmic loss. The [complete construction](OnlineReachabilityPreservers/SteinerComplete.lean)
uses the first \(T\) distinct non-self arrivals, so the early cost proof
applies to a fixed input trace. Lemma 20 still supplies the offline
lower bound when the late phase starts. The
[sampled arrival implementation](OnlineReachabilityPreservers/SteinerBinaryArrivals.lean#L329)
has polynomial total recorded work at fixed height, including computing
and drawing the prescribed number of fair bits.
The [native original-prefix program](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixMachine.lean#L270)
takes the finite bits as input and has a polynomial transition bound at fixed height.

## Search and sampling work

The [search counters](OnlineReachabilityPreservers/SearchWork.lean)
return the ordinary search outputs, including failed searches. The
[distinct-demand counter](OnlineReachabilityPreservers/AlgorithmSearchWork.lean)
returns the projected first occurrences with at most one pair comparison per
entry of the original list for each processed request.
Reverse search inspects at most \(n|E|\) arcs, and greedy path
growth tests at most \(2n^2\) successor candidates. One weighted
fractional run on the paired height forest \(H\) with \(p\)
requests makes at most \(p((B+1)B+1)\) separator calls for
\(B=\max(1,n|V(H)|^2)\).
Each integer augmentation loop makes at most its supplied number
of path searches. The [separator work](OnlineReachabilityPreservers/SeparatorWork.lean)
bounds residual pair inspections and route tests within each augmentation,
accounts for the final reachability search on a failed flow, and composes
the work over a full weighted fractional run on the paired forest. The
thin separator shares its reachability interval across capacity tests.
Its interval count covers the search inspections and filter, with graph
container construction outside that term. The [thin run counter](OnlineReachabilityPreservers/ThinSearchWork.lean)
also covers reconstruction of the cut to update loads, caching the interval
before its edge filter. Across a feasible
trace it charges at most one separator budget per request plus one per
unit of total load increase, which is at most \(|E|(\lfloor\log_2|E|\rfloor+1)\).
The [thin rounding counter](OnlineReachabilityPreservers/SteinerThinReplay.lean)
composes that budget with the rounded-arc scan and reachability test at
every prefix, including the final evaluation if there is no miss.
The [early rounding counter](OnlineReachabilityPreservers/SteinerEarlyReplay.lean)
shares each prefix's weighted fractional evaluation between its miss test
and the union of metric purchases. It bounds the original-graph route
expansions and reachability checks, including the optional final expansion.
The [distance table](OnlineReachabilityPreservers/SteinerDistanceTable.lean)
records all original hop distances before constructing the paired forest.
The table-backed prefix evaluator uses those values for both orientations
of the template, for arc weights in separation, and for rounding decisions.
It returns the ordinary graph and adds one charge for building the table.
Each stored lookup takes at most \(n^2\) key comparisons.
The [late search counter](OnlineReachabilityPreservers/SteinerLateReplay.lean)
bounds request classification, both projected hub runs, and thin rounding.
The [complete search counter](OnlineReachabilityPreservers/SteinerCompleteReplay.lean)
returns the ordinary seeded algorithm's graph at every prefix of a feasible
trace. Its measured operations have an explicit polynomial bound at fixed
height, including when the whole list of prefixes is evaluated.
The [shared-table replay](OnlineReachabilityPreservers/SteinerDistanceReplay.lean)
adds one distance-table preparation to this bound for the whole list.
The prepared evaluator also shares the paired template, priced and free
links, scale, and separator fuel with every early prefix. The weighted
network loop passes the same scale and fuel through each request update.
The [template work bound](OnlineReachabilityPreservers/SteinerTemplateWork.lean)
counts comparisons in both orientations while checking successive labels
in every candidate history. With \(H\) candidates per root and height \(h\), the
one-time template cost is at most \(2n^3Hh\) table key comparisons.
The replay reports that cost separately from the table's arc inspections.
The [rounding counter](OnlineReachabilityPreservers/SteinerRoundingWork.lean)
counts the original weight reads in a set of integral rounding trials.
It returns the same link union and bounds key comparisons by
\(t|E_F|n^2(1+2(\lfloor\log_2 S\rfloor+1)(h+1)^2)\) for \(t\) trials
at scale \(S\) on the prepared forest \(E_F\). The two ancestor minima per
cutoff use at most \(h+1\) ancestors each. This count is for one rounded
fractional state.
The [rounding replay](OnlineReachabilityPreservers/SteinerDistanceReplay.lean)
includes those comparisons along with the measured searches at every
prefix. Its output graphs agree with the ordinary seeded evaluator.
With \(p\) arrivals, it adds at most \((p+1)^2\) calls' worth of rounding
comparisons to the search budget and reports the preparations separately.
The [route counters](OnlineReachabilityPreservers/RouteWork.lean)
bound arc inspections for SCC labels and shortest routes, and
sum the search work over greedy forwards growth. They also bound
SCC projection and lift calls and the number of thin-flow separators.
The [prune counter](OnlineReachabilityPreservers/OfflineIndependence.lean)
bounds reachability calls by \(2|E|p\). The
[quota counter](OnlineReachabilityPreservers/KnownBudget.lean)
bounds the number of base path-rule calls at each candidate budget
and shares each evaluated candidate across selection and counting.
The [deterministic search budgets](OnlineReachabilityPreservers/AlgorithmSearchWork.lean)
compose the SCC and connector searches with the forward and reverse online
runs and the offline pruning algorithm. The forward budget also covers
evaluating the whole list of arrival prefixes.
The [sample coordinates](OnlineReachabilityPreservers/SteinerSeedCoordinates.lean)
are in bijection with the nested early seed and preserve the
uniform finite probability. The [bit sampling bound](OnlineReachabilityPreservers/SteinerSamplingWork.lean)
represents the early coordinates by fixed-width fair bit words. It proves
the exact uniform target probabilities for independent rejection proposals
for hub and thin draws, with at most two proposals in expectation per
coordinate. The expected number of bits for all three seeds has an explicit
polynomial bound for each fixed height.
The [retry evaluator](OnlineReachabilityPreservers/SteinerRetry.lean)
reads finite fair-bit proposals until the first accepted word. Its checked
first-success events give the uniform coordinate law and the expected
number of bits. The probability of each finite joint attempt event factors,
and the product of the resulting laws is uniform on the complete algorithm's
three seed types. This model takes its fair bits as input.
The [consecutive decoder](OnlineReachabilityPreservers/SteinerBitSeed.lean)
uses a single finite bit list for those choices. It returns the seed, the
individual rejection counts, and the unread suffix when the supplied list
contains a complete sample. The [graph-based replay](OnlineReachabilityPreservers/SteinerBitOrders.lean)
constructs the required bijections for early coordinates, vertices, and arcs.
The [raw-prefix law](OnlineReachabilityPreservers/SteinerBitReplay.lean)
identifies the event for a specified seed and joint rejection counts on
a uniform raw prefix of the corresponding length. Its probability factors
into the early grid probability and the coordinate first-success probabilities.
Additional bits leave a completed result unchanged and remain in the returned
suffix. Successful consumed inputs are prefix-free. The
[joint sum](OnlineReachabilityPreservers/SteinerBitLaw.lean) over all rejection
profiles has the uniform seed law, and the weights over all outcomes sum to
one. The resulting expected edge count agrees with the finite-seed mean in
Theorem 21 for every fixed trace and gives its competitive bound.
The [weighted joint sum](OnlineReachabilityPreservers/SteinerBitLaw.lean)
gives the exact expectation of the lengths of those successful prefixes.
The [product measure](OnlineReachabilityPreservers/SteinerBitMeasure.lean)
assigns those same probabilities to the disjoint first-success events on
infinite fair-bit streams. The decoder succeeds on a finite prefix almost
surely. Its consumed bit count has the fixed-height polynomial bound in
expectation, and the edge integral gives the finite-seed mean on every fixed
trace. A successful decoding feeds the same seed and graph sequence to the
weighted prefix evaluator. The [fixed-budget run and replay](OnlineReachabilityPreservers/SteinerBitBudget.lean)
use a graph-dependent bit budget equal to a bound on the expected number of
bits consumed multiplied by the arc count. Lean bounds this tighter budget
by the preceding polynomial. Exhausting a fixed prefix is almost surely
exactly the event that the consumed length exceeds its budget. Markov's
inequality bounds this probability by the expected consumed length divided
by one plus the budget. The fallback buys the input graph at the first
non-self request, adding at most one edge in expectation. This gives the same
competitive exponent for a uniform finite bit word, with prefix preservation
and zero cost when the offline optimum is zero. The cached replay shares
one distance table and forest plan across budget calculation, decoding,
and prefix evaluation. Its bound on measured searches and table operations
includes preparation on both branches. The fallback computes the prefix
graphs with one scan. The [arithmetic history index](OnlineReachabilityPreservers/SteinerBitOrders.lean)
keeps the canonical seed-coordinate order. The empty history occupies the
first slot. Every first label starts a block of shorter histories with a size
computed by recurrence. Ranking within these blocks avoids listing and sorting
the history space. The cached replay uses sorted vertex and arc arrays.
A [separate comparison counter](OnlineReachabilityPreservers/SteinerSortWork.lean)
follows Lean's native merge schedule for any list representing a set. It
returns the canonical sorted order. The [combined bound](OnlineReachabilityPreservers/SteinerBitOrders.lean)
covers one sort of `m` entries and `q` binary rank lookups by at most
`(m+q)*m.size` key comparisons, where `m.size` is the bit length. Inverse
ranks read the corresponding stored position.
The [bit cursor](OnlineReachabilityPreservers/SteinerBitCursor.lean) reads
the requested positions directly, with a tail-recursive word accumulator. The
[cursor decoder](OnlineReachabilityPreservers/SteinerBitSeed.lean) agrees with
the list decoder on the sampled seed, rejection counts, unread suffix,
and failure. The cursor advances by the exact number of proposal bits read on success. The [replay proof](OnlineReachabilityPreservers/SteinerBitReplay.lean) shows that changing bits outside the consumed interval preserves the seed, rejection counts, and final cursor. A separate reference decoder also reports
the position after the last complete word on exhaustion. Lean checks exact
agreement with the established result and that the reported position stays
within the supplied prefix. A failed positive-width rejection phase consumes
all complete proposals it can read. The cached replay starts at position zero. Integer
arithmetic, finite container operations, and full execution time still
require certification.
The [list-backed forward run](OnlineReachabilityPreservers/DeterministicListWork.lean)
returns the ordinary forward run's edge set on every prefix. It counts vertex
equality tests, minimum comparisons and arc-pair equality tests in reverse
reachability, the two successor scans, the walk, and each edge purchase. For
\(n\) vertices, an input arc list of length \(m\), and \(p\) requests, its
explicit comparison bound is
\[
p\bigl(2n^2m+(n+1)(1+n(m+n^2+2))+n^3\bigr).
\]
The preserver list stays duplicate-free. The forward-run bound measures key
operations in this representation. Each pair equality or minimum call is
one charged operation. General-digraph SCC preprocessing, the implementation
cost of each key operation, other list operations, and arithmetic time are
separate costs.
The [list-backed SCC preparation](OnlineReachabilityPreservers/SccListWork.lean)
builds the exact least-vertex labels using two bounded reverse searches per
vertex. The evaluator shares one transpose and one label table. Projection
looks up each endpoint in that table. The resulting condensation is
exact and duplicate-free. With a complete duplicate-free vertex list,
its comparison count is at most
\[
n\bigl(4n^2m+n(n+1)\bigr)+m(2n+1+n^2).
\]
The same table supplies the demand projection. The condensed forward run
adds at most \(p(2n+B(n,m))\) comparisons, with \(B\) the list-backed
per-arrival forward budget. These counts cover the input condensation and
the forward computation in the quotient. Lifting the selected arcs and
building the internal connectors are separate operations.
The [list-backed lift](OnlineReachabilityPreservers/SccLiftListWork.lean)
chooses the original lexicographically least arc for every selected quotient
arc in the chosen orientation. The source evaluator reverses the input
and reverses its output back. The lift also builds both ordinary shortest-hop
connector trees using the cached labels. One merge of connectors and
representatives yields the exact duplicate-free preserver edge sets. Each nonempty
call uses one label table, charges a second raw-arc projection for the lift,
and charges the comparison work of both connector orientations. Both
all-prefix replay theorems include the cost of rerunning the preparation and
lift at each prefix. The [greedy deletion evaluator](OnlineReachabilityPreservers/OfflineListWork.lean)
sorts the duplicate-free quotient arcs in the same order as the ordinary
offline preserver. It charges the sort, edge filters, and bounded
reachability checks, and the common lift gives the exact offline preserver
with a polynomial key-comparison bound on general digraphs. The original
raw arc list may contain duplicates. These comparison theorems count abstract
key tests in supplied list representations.

The [reverse-search tally](OnlineReachabilityPreservers/DeterministicListWork.lean#L622)
also charges list-cell inspection and construction and loop control. The
[SCC preparation tally](OnlineReachabilityPreservers/SccListWork.lean#L405)
extends this model to the transpose, component labels, and exact
duplicate-free quotient.

The [forward-run tally](OnlineReachabilityPreservers/DeterministicListWork.lean#L753)
adds successor selection and purchases. The
[sink](OnlineReachabilityPreservers/SccLiftListWork.lean#L976) and
[source](OnlineReachabilityPreservers/SccLiftListWork.lean#L999) prefix theorems
return the exact edge set at every reveal. They charge both connector directions,
the lift, and materializing and recomputing all prefixes. The
[offline tally](OnlineReachabilityPreservers/SccLiftListWork.lean#L1021)
includes sorting into the same lexicographic order, all tested greedy deletions,
and the final lift. The model starts from the supplied arc and vertex lists,
counts each composite key operation as one unit, and excludes counter maintenance.
Each bound is an explicit polynomial in the vertex, raw arc, and request counts.
For graphs with vertex keys in `Fin n`, the enumerator constructs a complete
duplicate-free vertex list in exactly \(8n+1\) units of this tally. Both
prefix algorithms and the offline algorithm have bounds that include
constructing this list once. Conversion from other vertex representations,
machine allocation and comparison costs, and bit arithmetic remain outside this tally. The [native SCC-lifted forward run](OnlineReachabilityPreservers/SteinerUnarySccPreserverMachine.lean#L716) and [native transposed source run](OnlineReachabilityPreservers/SteinerUnarySccSourceMachine.lean#L413) count actual transitions for original unary rows.
The preassigned paths and Steiner algorithm have the separate bounds below.
[Vertex enumeration](OnlineReachabilityPreservers/DeterministicEnumerationWork.lean#L46)
· [Sink prefixes](OnlineReachabilityPreservers/DeterministicEnumerationWork.lean#L69)
· [Source prefixes](OnlineReachabilityPreservers/DeterministicEnumerationWork.lean#L84)
· [Offline deletion and lift](OnlineReachabilityPreservers/DeterministicEnumerationWork.lean#L99).

The [preassigned-path counter](OnlineReachabilityPreservers/AssignmentSearchWork.lean)
combines the calls made by quota certification and path selection with the
arc inspections and successor tests in each base rule and lifted path.
This covers known totals and arrival indices in all three endpoint scopes.
The indexed pairwise evaluator returns the ordinary union of all assigned
paths in one prefix and sums their search work. The quota count is bounded
by a polynomial in the graph sizes and the known total or current index.

The list-backed pairwise selectors return the exact path option for a
[known total](OnlineReachabilityPreservers/AssignmentListPairwiseWork.lean#L28)
or an [arrival index](OnlineReachabilityPreservers/AssignmentListPairwiseWork.lean#L104).
They build the all-pairs candidate list, scan the candidates in each
quota simulation, choose the least successful certificate up to the quotient
arc count with that count as a fallback, and replay the selected trace.
The count includes SCC preparation, both
connector directions, the lift, and the final hop-decreasing route.
The indexed selector also charges the square-root scan and dyadic search.
The bounds are explicit polynomials in the input list lengths and the total
or index, with a complete duplicate-free vertex list and the same unit
charges for key operations and natural-number arithmetic.

The [one-arrival update](OnlineReachabilityPreservers/AssignmentPrefixesWork.lean#L47)
selects the current demand's assigned path and inserts its edges into the
accumulated list. It uses the current demand and index and does not consume
any later demand. The all-prefix evaluator applies this update once per
arrival and returns a duplicate-free list representing the exact
assigned-path union at every prefix, including the empty prefix.
The bounds include one complete enumeration when vertex keys are in
`Fin n`. Native execution and bit costs have separate proof obligations.
[Known-total prefixes](OnlineReachabilityPreservers/AssignmentPrefixesWork.lean#L181)
· [Arrival-index prefixes](OnlineReachabilityPreservers/AssignmentPrefixesWork.lean#L197)
· [Known-total with enumeration](OnlineReachabilityPreservers/AssignmentPrefixesWork.lean#L214)
· [Arrival-index with enumeration](OnlineReachabilityPreservers/AssignmentPrefixesWork.lean#L229).

The endpoint-restricted list selectors use a complete duplicate-free vertex
list and a duplicate-free list of allowed sources or sinks. They charge
the projection of allowed endpoints, construction of the quotient candidate
domain, the integer square-root budget, and the prescribed-budget
simulation and replay. The indexed selectors also charge finding the
dyadic quota. The source variants include reversal of the original graph
and the selected path. The path option agrees exactly with the ordinary
selector, including for an empty allowed set.
[Known-total sinks](OnlineReachabilityPreservers/AssignmentListRestrictedWork.lean#L85)
· [Indexed sinks](OnlineReachabilityPreservers/AssignmentListRestrictedWork.lean#L149)
· [Known-total sources](OnlineReachabilityPreservers/AssignmentListRestrictedWork.lean#L213)
· [Indexed sources](OnlineReachabilityPreservers/AssignmentListRestrictedWork.lean#L230).

All four restricted prefix bounds include the endpoint list traversals,
the selected paths, and the insertion at every arrival.
[Known-total sink prefixes](OnlineReachabilityPreservers/RestrictedAssignmentPrefixesWork.lean#L18)
· [Known-total sink prefixes with enumeration](OnlineReachabilityPreservers/RestrictedAssignmentPrefixesWork.lean#L33)
· [Known-total source prefixes](OnlineReachabilityPreservers/RestrictedAssignmentPrefixesWork.lean#L81)
· [Known-total source prefixes with enumeration](OnlineReachabilityPreservers/RestrictedAssignmentPrefixesWork.lean#L98)
· [Arrival-index sink prefixes](OnlineReachabilityPreservers/RestrictedAssignmentPrefixesWork.lean#L48)
· [Arrival-index sink prefixes with enumeration](OnlineReachabilityPreservers/RestrictedAssignmentPrefixesWork.lean#L66)
· [Arrival-index source prefixes](OnlineReachabilityPreservers/RestrictedAssignmentPrefixesWork.lean#L113)
· [Arrival-index source prefixes with enumeration](OnlineReachabilityPreservers/RestrictedAssignmentPrefixesWork.lean#L133).

The [weighted capacity counter](OnlineReachabilityPreservers/SteinerCapacityWork.lean)
prepares one capacity row per ordered pair before a separator call.
Each residual graph scans the stored values directly. Lean checks that
the scan gives the same graph and pair-visit count, including when the
last search recovers the cut. The keys are unique, so the residual graph
is constructed without a deduplication pass. The cut and fractional updates agree with
the ordinary run. With \(N\) network vertices, \(q\) requests, separator
fuel \(f\), \(m_F\) priced arcs, and at most \(B\) comparisons per weight
read, preparation adds at most \(qf(N^2+m_F B)\) to the measured search work. The
[capacity replay](OnlineReachabilityPreservers/SteinerDistanceReplay.lean)
applies this at every early fractional state with weights from the original
distance table. It additionally charges at most \(p(p+1)^2\) times the
per-request capacity comparison polynomial for \(p\) arrivals. The prefix
graphs and one-time preparation charges agree with the rounding replay.
The [complete weight-read replay](OnlineReachabilityPreservers/SteinerDistanceReplay.lean)
also charges the original table reads for the weighted link classes,
scale, and fuel. One shared row per link suffices, so setup adds at most
\(|E_F|n^2\) key comparisons. One fixed-height polynomial covers the
reported searches, capacity table visits, and original table reads across
the whole replay. Finite container operations, arithmetic bit costs, and
construction and application of the finite index enumerations remain separate
runtime costs. The ordinary graph-based bit entry point evaluates the forest
scale and the counts of finite seed coordinates before the measured replay.
The cached bit entry point shares the measured preparation and uses an
arithmetic coordinate count. Index enumeration, allocation, arithmetic in
lookups, and the cost of other container operations still need time bounds.
The [bounded-history rank](OnlineReachabilityPreservers/SteinerHeightIndexWork.lean#L63)
and [unrank](OnlineReachabilityPreservers/SteinerHeightIndexWork.lean#L111)
agree exactly with the lexicographic history index used in the early
coordinate order. With a supplied label converter of tally at most
\(C\), either direction at height \(h\) charges at most
\(6h^2+(C+24)h+7\) source-level operations. The tally includes each
block calculation, list step, and arithmetic operation, with division
and remainder charged as unit operations. For \(n\) vertex labels,
the [block sizes](OnlineReachabilityPreservers/SteinerHeightIndexWork.lean#L38)
fit in \(h\operatorname{bits}(n+1)+1\) bits. These bounds cover
one history conversion with the given label converter.

The [shared history enumeration](OnlineReachabilityPreservers/SteinerHistoryEnumerationWork.lean)
constructs every bounded history once in that same order, with no duplicate
histories. The [paired forest builder](OnlineReachabilityPreservers/SteinerPairedTemplateListWork.lean)
scans this list at each root for both orientations, builds the valid parent
arcs and root links, and produces a duplicate-free list of exactly the
standard forest arcs. The [distance-table instance](OnlineReachabilityPreservers/SteinerTemplatePreparationWork.lean)
uses one supplied original-hop table for both directions. For vertices
indexed by `Fin n`, its fixed-height polynomial covers generating the
roots, enumerating the histories, the table lookups, and the arc list.
The model treats arithmetic and original-key comparisons as unit
operations. Building the supplied distance table has a separate tally.

The [metered decoder](OnlineReachabilityPreservers/SteinerBitSeed.lean)
returns the exact three seed arrays and rejection counts on success and the
same end cursor on both outcomes. It fills a reserved array for each reached
stage. If \(b\) bits are consumed and \(q\) is the sum of the three requested
array lengths, its tally is at most \(24b+29q+55\) after parameter setup. Complete rejected
proposals count toward \(b\), and an incomplete proposal is left unread.
The [fixed-budget decoder](OnlineReachabilityPreservers/SteinerSeedDecoderWork.lean)
also charges calculation of the sizes, proposal widths, and total bit budget.
It has a deterministic polynomial tally for every supplied bit word at fixed
height. The [cached prefix replay](OnlineReachabilityPreservers/SteinerSeedDecoderWork.lean)
performs that decode once, charges the word width from the prepared forest
scale, and returns exactly the ordinary graph and measured search costs at
every prefix. The model charges indexed bit access and natural arithmetic at
unit cost. Constructing and applying the key-index maps and the other unmetered
container, native arithmetic, and allocation costs still require bounds.

The [list-backed initial preparation](OnlineReachabilityPreservers/SteinerFinPreparationWork.lean)
builds the hop rows directly from the input arc list with the checked
list-backed search. It shares the increasing vertex enumeration between
the table and both forest orientations. The rows match the ordinary hop
table in values and order. The duplicate-free forest list enters the
weighted plan without a deduplication pass. The
[fixed-budget prefix evaluator with that preparation](OnlineReachabilityPreservers/SteinerFinReplayWork.lean)
returns the same graph at every prefix for every bit word, including
exhaustion, and preserves the original weight-read and decoder tallies.
It bounds both list constructions together with the previously measured
operations by a single fixed-height polynomial in the vertex, arc, and
demand counts. The evaluator takes the graph, an input arc list with the
same arc set, and the graph's distinct arc count. The arc-list count
includes duplicate input records. Constructing the supplied graph and
count remains a separate operation.

The [weighted plan pass](OnlineReachabilityPreservers/SteinerWeightedPlanWork.lean)
reads each forest arc's two labels and stored hop weight once. It builds
the duplicate-free priced and free lists, accumulates the weight sum
and original comparison tally, and computes the exact scale and
separator fuel. Lean checks the label traversals, lookup charges,
list work and arithmetic at unit cost. The
[weighted preparation and replay](OnlineReachabilityPreservers/SteinerFinWeightedReplayWork.lean)
substitutes that plan in the fixed-budget evaluator and adds its
one-time work to the fixed-height polynomial. The cumulative allowance
retains the old comparison tally as well as the new bound on that pass.
All prefix graphs and existing tallies agree with the prior evaluator.

The [indexed replay](OnlineReachabilityPreservers/SteinerFinIndexedReplayWork.lean)
also prepares the canonical seed indexes for `Fin n` vertex keys. It scans
the raw arc list for each arithmetic lexicographic slot, then reserves and
fills one sorted arc array. Repetitions and arbitrary input order produce
the same canonical array. Vertex keys use their original numeric labels.
The [early-coordinate rank](OnlineReachabilityPreservers/SteinerEarlyCoordinateRankWork.lean)
uses arithmetic blocks for the trial, root, tier, and tree history.
The [array rank](OnlineReachabilityPreservers/SteinerArrayRankWork.lean)
charges each midpoint step on an arc lookup. Both lookup algorithms
produce the canonical rank and have a checked per-call word-work bound.
The replay charges construction of the indexes and preserves every
prior record.

The [streaming trace evaluator](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean)
prepares integer phase cutoffs and the duplicate-free sampled hub set
once for the replay after successful decoding. It maintains first
occurrences of non-self requests in arrival order and reuses the previous
computed record for repeats and self requests. Each new first-occurrence
prefix is split and evaluated once. Lean proves exact agreement with the earlier indexed
replay and bounds the extra phase preparation, split, and trace work.
The exhausted-word branch uses its own measured one-pass fallback.
The previous summed prefix tally is retained as a conservative allowance
when a previous result is reused.

The [early rounding evaluator](OnlineReachabilityPreservers/SteinerRoundingWork.lean)
records one gate read per trial, priced link, and tier, then one seed read
per tested ancestor whenever the gate opens. Free links use no seed
reads. Lean checks the same rounded graph and weight-read tally, and the
[prepared early evaluator](OnlineReachabilityPreservers/SteinerDistanceTable.lean)
sums the reads over the metric purchases it actually computes. The
[fixed-budget replay](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean)
adds these unit read charges to its trace tally with a fixed-height
polynomial bound. It preserves all previous graph and search records.

The [indexed thin decoder](OnlineReachabilityPreservers/SteinerSeedDecoderWork.lean)
retains access to the thin threshold array in canonical arc order, with
the same seed and decoder tally. After successful decoding, the
[threshold cache](OnlineReachabilityPreservers/SteinerThinReplay.lean)
takes one arc and one threshold directly from each stored position. The
[cached replay](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean)
shares these rows across late prefixes, including the thin branch's
reachability checks and final rounding. It preserves all prefix graphs,
earlier search and preparation tallies, and the seeded evaluation count.
The extra \(2m+9\) allowance for \(m\) arcs covers the two reads per row
and dispatch.

The [early and thin array views](OnlineReachabilityPreservers/SteinerSeedDecoderWork.lean)
come from the same fixed-budget bit decode. The [early seed reader](OnlineReachabilityPreservers/SteinerEarlyCoordinateRankWork.lean)
computes the arithmetic rank in the canonical seed order and reads the
word once at each used gate or ancestor test. The [forest work tally](OnlineReachabilityPreservers/SteinerRoundingWork.lean)
adds the returned rank costs while retaining the earlier weight tally.
The [rank-aware replay](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean)
sums these charges over the evaluated prefixes and retains the late
threshold cache. Lean checks a polynomial bound at each fixed height,
using a unit cost for an indexed array read and word-level arithmetic.
The prefix graphs, earlier base tallies, and seeded evaluation count
agree with the cached replay.

The [one-pass threshold builder](OnlineReachabilityPreservers/SteinerThinReplay.lean)
constructs the same cache from the supplied arc count and index. The
finite replay uses the canonical arc order.
Its \(11m+4\) word tally includes index traversal, the two reads per
row, and list assembly. The [replay with cache construction](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean)
charges this work on successful decoding and keeps the same fallback and
tally on exhaustion. The cumulative bound for each feasible trace adds \(11m+21\)
to the preparation and early trace polynomials. Other container work
and bit costs remain outside this tally. The [native thin replay](OnlineReachabilityPreservers/SteinerUnaryThinOriginalPhase.lean#L45) counts actual transitions for its original unary input after canonical seed decoding succeeds, with the supplied chronological thin queue.

The [incremental thin evaluator](OnlineReachabilityPreservers/SteinerThinReplay.lean#L800)
initializes one dense load table for a nonempty thin run, carries it
forward through the thin requests inside each evaluated late prefix, and
uses the rounded graph already computed for the final check when all checks
pass. The
[thin work bound](OnlineReachabilityPreservers/SteinerThinReplay.lean#L869)
covers that initialization, indexed updates on separating cuts, and
indexed rounding with repeated doubling. The [late equality](OnlineReachabilityPreservers/SteinerLateReplay.lean#L284)
preserves the rounded graph and previous search tally for every trace,
including the missed-thick fallback. The [complete replay specification](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L840)
preserves every earlier record and the evaluation count for every fixed
bit sample. With reachable requests, the [prefix bound](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L902)
adds the measured early and late work to the cumulative polynomial for
each fixed height. Remaining time obligations include separator, hub,
and container operations, bit arithmetic, and native array costs. The
inherited computation of the finite vertex count can also traverse the
vertex enumeration in the compiled evaluator.

The [indexed thin separator](OnlineReachabilityPreservers/SeparatorWork.lean#L668)
replaces the signed flow function by one array of ordered pairs for each
cut search. Each chosen augmenting arc increments its forward entry and
decrements its reverse entry. The selected augmenting paths, final flow,
cut and earlier search tally agree. For supply \(m\), the additional charge
per thin separator call is bounded by \(4n^2+m(20n+10)+23\). The
[thin bound](OnlineReachabilityPreservers/SteinerThinReplay.lean#L893)
uses the feasible trace's bound on the number of calls. The [complete replay](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L920)
includes this charge in the fixed-height polynomial and returns the same
prefix graphs on feasible traces. The [record equality](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L857)
also holds on exhaustion and infeasible traces.

The [rounded-list service check](OnlineReachabilityPreservers/SteinerThinReplay.lean#L268)
tests the current request directly on the retained arcs. The graph,
miss decision, and ordinary arc inspection tally agree with the
earlier check. The [thin fold](OnlineReachabilityPreservers/SteinerThinReplay.lean#L1069)
preserves the same graph and inspection tally for every trace,
including an entire-graph fallback after a miss. The [polynomial cap](OnlineReachabilityPreservers/SteinerThinReplay.lean#L1097)
adds the service work at each request on feasible traces with valid
threshold rows. This checkpoint covers the thin run.

The [capacity preparation](OnlineReachabilityPreservers/SeparatorWork.lean#L803)
initializes one pair table per cut search and evaluates a capacity once
for each arc in the demand interval. The [residual scan](OnlineReachabilityPreservers/SeparatorWork.lean#L894)
reads the stored capacity and signed flow at each ordered pair and constructs
the exact residual graph. It reuses one list of pair addresses across
augmentations and the final source-side search. The [separator specification](OnlineReachabilityPreservers/SeparatorWork.lean#L1084)
preserves the returned cut and the earlier search tally for every load
function. The additional work bound uses the load exponents' bound along
feasible thin traces. The [complete prefix theorem](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L966)
includes these charges in a fixed-height polynomial on feasible traces.

The [list route search](OnlineReachabilityPreservers/AssignmentListRouteWork.lean)
builds the same hop-decreasing graph and selects the same shortest route
in every residual graph. It uses the reachable list both to select the
route and to recover the previous successor-test count. The previous arc
inspection count is recovered from the two arc counts and the search depth.
The [cut comparison](OnlineReachabilityPreservers/SeparatorWork.lean#L1240)
also meters finding the terminal source side from the reversed residual
list. It returns the previous cut and search tally for every capacity
table and augmentation supply. The [complete prefix theorem](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1011)
includes these costs in its fixed-height polynomial on feasible traces.

The [arc preparation](OnlineReachabilityPreservers/SteinerFinArcRowsWork.lean#L136)
builds one duplicate-free arc list once per complete replay. The work
bound includes this pass and the earlier seed-index setup. For each
thin request within an evaluated thin run, the [interval construction](OnlineReachabilityPreservers/SteinerIntervalWork.lean#L145)
uses the forward and backward reaches to obtain the same interval vertices
and induced arcs. The [fractional loop](OnlineReachabilityPreservers/ThinSearchWork.lean#L933)
shares those rows across the cut searches and updates. The metered filters
restrict the same residual cut and select the same outgoing arcs for
doubling. Search and evaluation records still agree for arbitrary inputs.
The [complete prefix theorem](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1073)
includes these charges in the fixed-height polynomial on feasible traces.

The late phase also scans the stored arc list to choose the least sampled
hub for each non-self arrival and build the two ordered hub-leg lists.
The same list drives the short-circuit test for a missed thick demand.
The replay has the same graph and search records and the same number of
evaluations for all inputs. On feasible traces, the fixed-height
polynomial includes the new interval and trace-list operations.
[Hub selection and fallback scans](OnlineReachabilityPreservers/SteinerLateIntervalWork.lean)
· [Complete prefix bound](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1154).

The list-backed hub evaluator uses both projected preserver algorithms
and the same reachability decisions on their output arcs. It measures
the two orientations, each hit's service query, merging the two hub-leg
outputs, and merging the result with the thin graph. The count also
includes the late trace and fallback operations. The complete replay prepares
one ordinary vertex list for the hub routing and reuses the ordinary arc
list. On feasible traces it returns exactly the fixed-budget prefix graphs
and the same number of evaluations. The work bound includes the measured
late work, the earlier early search allowance, and the arc-inspection
allowance for the rounded thin service tests.
[Measured routing and service](OnlineReachabilityPreservers/SteinerHubRouteWork.lean)
· [Complete prefix bound with routing](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1506).

The outer union uses a single filter of the late graph against the early
arc set and a disjoint list append. Both operations have explicit
word counts. The complete evaluator uses this union at each evaluated prefix. All graph and search records and the evaluation
count agree with the earlier replay for every input. The fixed-height
bound includes the new union on feasible traces. The remaining thin
service operations, other container operations, bit
costs remain outside this tally. The [native prefix run](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixMachine.lean#L270) counts its actual transitions.
[Exact metered union](OnlineReachabilityPreservers/SteinerPhaseUnionWork.lean#L70)
· [Unchanged records](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1463)
· [Complete prefix bound](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1525).

The weighted run can also consume a supplied list of all ordered pairs
with each pair listed once. It stores accepted cuts in reverse order
for charge reads and returns them in their original order. The
[weighted history evaluator](OnlineReachabilityPreservers/SteinerWeightedChargeWork.lean)
proves equality of all charge values and the full cut list at the
same scale and fuel. Its bound includes explicit membership scans,
charge reads, integer capacity arithmetic with doubling, outgoing
cut selection, and the earlier residual search counts. The proof
also bounds each read of a returned charge.

The [explicit forest-pair enumerator](OnlineReachabilityPreservers/SteinerForestPairKeysWork.lean#L284)
forms the ordered pairs from the finite roots, the two sides, the history
nodes, and the three network labels. The one-time list construction uses
polynomial work at fixed height. The
[metric prefix evaluator](OnlineReachabilityPreservers/SteinerDistanceTable.lean#L1239)
shares this list across its weighted calls and preserves each rounded
early graph and the initial setup tallies. Its old search and weight tally
does not increase. A separate tally covers the measured weighted run and
the seed-access costs, with a
[fixed-height bound](OnlineReachabilityPreservers/SteinerFinWeightedReplayWork.lean#L286)
for every prefix and seed with bounded access costs.

The [complete replay with weighted early work](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1635)
shares the earlier seed decoder, late evaluator, trace normalization, and
outer union. Its prefix graphs and evaluation count agree for every input,
including exhausted seeds. The ordinary search total is no larger. The
[prefix bound](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1667)
includes the one-time key preparation and the weighted work across the
evaluated prefixes on feasible traces. It still uses the earlier search
conventions inside the weighted residual network. This replay version
leaves post-solver charge reads during rounding, request attachments,
remaining service and container operations, and bit and native costs
outside the work bound.

The [charge magnitude bound](OnlineReachabilityPreservers/SteinerWeightedChargeWork.lean#L629)
adds at most one unit per accepted cut to any starting charge. At fixed
separator fuel, the total increase is at most the fuel times the number
of requests. The [measured rounding evaluator](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L1468)
accepts a charge reader that reports its work. At each paid ancestor
capacity query it counts the forest membership test, the weight and
charge reads, and the rounded capacity arithmetic. Under the stated
access bounds, the selected forest links agree with the earlier evaluator.
The two work bounds cover capacity and weight accesses and seed reads.
Tier and cutoff arithmetic, threshold comparisons, finite set assembly,
remaining search and service work, and bit and native costs remain outside
this bound.

The [finite early evaluator](OnlineReachabilityPreservers/SteinerFinWeightedReplayWork.lean#L397)
passes the weighted solver's paired charge reader directly into those
rounding trials. The metric graphs and setup tallies agree with the earlier
seeded evaluator, and the separate count now includes the rounded
capacity reads. The [complete replay comparison](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1712)
keeps all prefix graphs and evaluation counts, including the exhausted
branch. Its [feasible-prefix bound](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1737)
includes the new early rounding count.

The [forest attachment builder](OnlineReachabilityPreservers/SteinerForestAttachmentsWork.lean#L162)
takes a complete duplicate-free list of forest vertices. It scans each
row once for the source and sink leaf groups, charges the traversals for
their depth and terminal label, and forms the two exact arc unions with
the base free arcs. The
[request-list evaluator](OnlineReachabilityPreservers/SteinerForestAttachmentsWork.lean#L210)
keeps the earlier requests, including order and repetitions. It bounds
the recorded work by the number of requests times the per-request
budget, plus the empty-list charge.

The [shared enumeration](OnlineReachabilityPreservers/SteinerForestPairKeysWork.lean#L236)
returns the complete forest rows used on the way to the same ordered
pair keys. At height \(h\) there are at most \(2n(n+1)^h\) rows, with a
fixed extra setup allowance to return them. The
[prepared early evaluator](OnlineReachabilityPreservers/SteinerFinWeightedReplayWork.lean#L445)
uses these rows and the measured request builder at every evaluated
metric prefix before running the weighted solver. The
[complete comparison](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1782)
keeps the exact history replay's prefix graphs and evaluation count
for every trace. The [feasible-prefix theorem](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1806)
bounds the recorded operations with the new attachment costs.

The [measured forest query](OnlineReachabilityPreservers/SteinerForestLabelWork.lean#L49)
reads both terminal labels in one traversal of each history and then reads
the stored metric. It returns exactly the earlier value and comparison
count. The initial [weight plan](OnlineReachabilityPreservers/SteinerWeightedPlanWork.lean#L101)
shares this routine. The [metric prefix evaluator](OnlineReachabilityPreservers/SteinerDistanceTable.lean#L2099)
uses the measured values in the weighted separator and forest rounding,
with one allowance \(10h+8n^2+46\) for either kind of weight query. The
[complete comparison](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1843)
keeps the same prefix graphs and the same evaluation count as the history
replay on all traces. The
[feasible-prefix work bound](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1867)
includes these new query tallies.

The [forest route](OnlineReachabilityPreservers/SteinerForestExpansionWork.lean#L37)
reads both terminal labels, selects the exact original route using the
supplied arc list, and forms its arc set from the verified simple route.
The [standalone expansion](OnlineReachabilityPreservers/SteinerForestExpansionWork.lean#L112)
scans the supplied template rows for bought links and meters the route
selection and unions. Its graph is the expansion of the bought links
present in those rows. With a [complete template for the bought links](OnlineReachabilityPreservers/SteinerForestExpansionWork.lean#L192),
the evaluator returns the earlier expanded graph, including overlapping
routes. Its fixed-height bound uses the lengths of both supplied lists
and the cardinality of the bought graph.

The [early replay](OnlineReachabilityPreservers/SteinerEarlyReplay.lean#L629)
uses that expansion before each nonempty metric prefix check and for the
union of bought links when all checks succeed. The old reachability
checks and fallback decision agree, and the old ordinary search tally is
bounded above by its prior value. The [finite preparation](OnlineReachabilityPreservers/SteinerFinWeightedReplayWork.lean#L583)
supplies the original arc list and the already constructed forest template.
Every bought link belongs to that template. The
[complete comparison](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1904)
preserves all output graphs and evaluation counts for every input trace.
The [feasible-prefix work bound](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1928)
adds the route, union, and label work of both uses of expansion.

The [demand check](OnlineReachabilityPreservers/SteinerIntervalWork.lean#L298)
filters the original arc list for membership in the expanded graph, runs
reverse reachability on those rows, and tests the source against the
result. It computes reachability in the intersection of the supplied
arc set and the expanded graph. The [early preparation](OnlineReachabilityPreservers/SteinerDistanceTable.lean#L2293)
proves that each expanded graph is a subgraph of the supplied arcs and
uses the measured check on every nonempty metric prefix. The
[complete comparison](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1965)
keeps the same prefix graphs and evaluation count for every trace. Its
[feasible-prefix work bound](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1989)
includes arc filtering, reverse searching, and source membership for those
checks.

The [measured prefix assembly](OnlineReachabilityPreservers/SteinerEarlyReplay.lean#L802)
builds successive nonempty prefix lists by reversing the extended history,
uses the new request as the final request, and collects bought links and
validation records. It merges the bought graphs only if all checks pass.
Both branches return the same graph and ordinary search tally as the
prior prefix table. The [prepared evaluator](OnlineReachabilityPreservers/SteinerDistanceTable.lean#L2346)
shares the same metric, expansion, and validation. The
[complete comparison](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2026)
retains all graphs and evaluation counts, and its
[feasible-prefix work bound](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2050)
includes this assembly.

A standalone [capped dyadic routine](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L112)
rounds a positive capacity up to a strictly greater power of two, clips
it at the tier power, and leaves zero at zero. The tier number bounds
the number of halvings. The [cutoff](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L173)
uses the original ancestor minima and can share both powers within a
tier. The [standalone bound](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L203)
includes generating the powers by doubling.

The [ancestor row construction](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L276)
enumerates exactly the prefixes of the stored history in increasing
length. The [list minimum](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L343)
returns the same capped capacity and charges enumeration, supplied
reads, and comparisons. The [cutoff from these rows](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L429)
charges building the parent history and both minima. It gives the
reference cutoff when supplied the two correct powers. The
[forest trials](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L1503)
now charge each gate and use these routines for the reached thresholds.
Each evaluated link and tier shares its two powers across the threshold
checks. The checked graph agrees with the previous charge-based trials.
The word bound includes the tier arithmetic, actual ancestor traversal,
and the parent arcs used as capacity keys. The seed-read bound is separate. The
[subset property](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L1848)
keeps every link in the input forest.

The [prepared arithmetic evaluator](OnlineReachabilityPreservers/SteinerDistanceTable.lean#L2474)
passes the measured charge reader from the weighted separator to these
forest trials at every reached early metric. It uses the same prepared
metric, expansion, validation, and prefix assembly. The
[finite-index instance](OnlineReachabilityPreservers/SteinerFinWeightedReplayWork.lean#L805)
bounds the added word work at fixed height. The
[complete comparison](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2087)
proves exact agreement of prefix graphs and evaluation counts with the
early-history replay for every trace. The
[complete feasible-prefix bound](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2111)
includes the measured rounding.

In the [standalone list-backed trials](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L1750),
a counted halving loop gives the exact tier count. The routine constructs
the trial and tier lists once and scans the supplied duplicate-free
forest links. It keeps a link if one trial selects it. Free links are
kept precisely when there is at least one trial. With a complete link
list, the graph agrees with the earlier forest trials. Seed reads have
a separate bound.
The loop and link assembly have a source-level word bound.

The [prepared metric](OnlineReachabilityPreservers/SteinerDistanceTable.lean#L2537)
uses the duplicate-free template rows for link selection and expansion.
Validation continues to scan the supplied original arcs. The
[finite evaluator](OnlineReachabilityPreservers/SteinerFinWeightedReplayWork.lean#L894)
bounds the measured work at fixed height in terms of the vertex count,
the raw arc-list length, and the demand-prefix length.
The [complete comparison](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2148)
agrees with the early-history replay on every prefix graph and the number
of evaluations for every trace. The
[feasible-prefix polynomial](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2172)
includes the trial, tier, and link assembly.

The [standalone weighted residual search](OnlineReachabilityPreservers/SteinerWeightedChargeWork.lean#L872)
uses the supplied vertex count as its search depth. It keeps the chosen
augmenting paths and computes each residual flow entry using forward and
reverse membership scans. It reuses the capacity rows for every route
search and for the terminal source-side search. When the rows contain
the reference capacity for every ordered pair and the depth equals the
vertex count, its cut decision and vertex set agree with the reference.
The word bound is polynomial in the vertex count and numeric supply.
The [weighted separator](OnlineReachabilityPreservers/SteinerWeightedChargeWork.lean#L947)
uses this search after constructing the capacity table and returns the
reference paid cut. The [weighted cover run](OnlineReachabilityPreservers/SteinerWeightedChargeWork.lean#L1018)
uses the same supplied vertex count at each separator call. It keeps the
exact charge values and chronological cut list, and bounds the run and
each charge read.

The [charge-reader comparison](OnlineReachabilityPreservers/SteinerWeightedChargeWork.lean#L1069)
shows equality of the full reader and the chronological cut list. The
[early metric](OnlineReachabilityPreservers/SteinerDistanceTable.lean#L2600)
uses the measured weighted cover before list-backed rounding. The
[finite preparation](OnlineReachabilityPreservers/SteinerFinWeightedReplayWork.lean#L989)
counts the existing forest vertex list once and uses three times its
length as the exact weighted-network depth. The
[complete comparison](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2209)
agrees with the early-history replay on every prefix graph and number
of evaluations for every trace. The
[feasible-prefix bound](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2233)
includes the setup and the measured weighted search. The trial-count
calculation still enumerates the original vertices at each reached
metric. This enumeration, later service steps, and bit and native costs
remain outside the bound.

The [late evaluator with measured thin service](OnlineReachabilityPreservers/SteinerHubRouteWork.lean#L528)
uses the rounded-list check whenever the late replay runs a thin cover.
The hub routing and thick fallback agree with the earlier evaluator.
The [combined whole-replay comparison](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2330)
preserves every graph, ordinary search tally, setup field, and evaluation
count on every trace, including decode exhaustion and unreachable requests.
The [fixed-height bound](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2389)
includes the measured weighted search and the additional thin service
work for feasible traces. The trial-count enumeration and bit and native
execution costs remain outside this bound.

The [finite trial count](OnlineReachabilityPreservers/SteinerFinWeightedReplayWork.lean#L1076)
uses measured halving on the supplied original vertex count. The
[prepared metric](OnlineReachabilityPreservers/SteinerDistanceTable.lean#L2667)
uses that same count with the same samples at each reached metric. The
[complete replay](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2421)
has identical prefix records and evaluation counts, with only the new
setup tally added to its recorded work. The [feasible-prefix bound](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2437)
adds at most \(7n+12\). This measures the trial-count calculation for
the metric, and bit and native execution costs remain outside the ledger.

The [thin parameter setup](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2477)
halves the supplied vertex and arc counts to obtain the exact thin
update cap and rounding offset. The [late comparison](OnlineReachabilityPreservers/SteinerHubRouteWork.lean#L515)
uses those same parameters and adds the supplied late cutoff to the
offset. The [complete comparison](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2520)
preserves every prefix record and evaluation count on all traces. The
[feasible-prefix bound](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2578)
adds at most \(7(n+m)+19+4(p+1)\) for the setup and reached calls.

The [binary arithmetic](OnlineReachabilityPreservers/SteinerBinaryArithmetic.lean#L45)
evaluates addition with a carry on explicit bit lists. The
[multiplication](OnlineReachabilityPreservers/SteinerBinaryArithmetic.lean#L100)
uses shifts and additions. The [length counter](OnlineReachabilityPreservers/SteinerBinaryArithmetic.lean#L165)
increments a binary word for each input bit. All three preserve decoded
values and bound the output length and recorded work. The
[thin setup evaluator](OnlineReachabilityPreservers/SteinerThinBitArithmeticWork.lean#L22)
combines these operations with a polynomial bound in the input lengths.
On canonical encodings of the two input counts, its
[refinement theorem](OnlineReachabilityPreservers/SteinerThinBitArithmeticWork.lean#L64)
matches the update cap and rounding offset used in the complete replay.
The [binary trial-count evaluator](OnlineReachabilityPreservers/SteinerEarlyBitArithmeticWork.lean#L23)
increments the binary height, squares it, multiplies it by the vertex
width, and shifts by four bits. Its exact
[reference comparison](OnlineReachabilityPreservers/SteinerEarlyBitArithmeticWork.lean#L68)
requires a canonical binary encoding of the vertex count. The height
word permits redundant high zeros. The two bounds apply to setup
calculations on supplied binary lists. Input encoding and bit and native
execution costs for this binary interface remain outside these two bounds. The [native prefix run](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixMachine.lean#L270) counts transitions for the separate original unary interface.

The [binary list access](OnlineReachabilityPreservers/SteinerBinaryIndexedWork.lean#L23)
reads the old cell and optionally replaces it by walking the supplied
list, with a binary zero test and decrement. The
[address calculation](OnlineReachabilityPreservers/SteinerBinaryIndexedWork.lean#L78)
computes the row-major index by binary multiplication and addition.
The [thin load table comparison](OnlineReachabilityPreservers/SteinerBinaryIndexedWork.lean#L112)
matches both the indexed read and the replacement in the list representation.
The bound includes the address arithmetic and list traversal but treats each
stored payload as one cell. Table conversion and native execution costs remain
outside this bound.

A [fixed-width increment](OnlineReachabilityPreservers/SteinerThinBitLoadWork.lean#L15)
charges the carry operations and preserves the width. It gives the decoded
successor whenever that successor fits. A
[single binary load update](OnlineReachabilityPreservers/SteinerThinBitLoadWork.lean#L65)
uses the same computed address for reading and replacement. The
[cut work bound](OnlineReachabilityPreservers/SteinerThinBitLoadWork.lean#L159)
includes the supplied list traversal and the payload increment for each cut
arc. It proves the exact change by multiplicity under a terminal load bound.
For a duplicate-free cut, the [array comparison](OnlineReachabilityPreservers/SteinerThinBitLoadWork.lean#L207)
matches every entry of the existing thin load update. The model assumes
fixed-width cells and supplied binary labels. It does not charge constructing
those encodings or run the separator or complete replay.

The thin rounding test for a sample \(s\), factor \(f\), and load \(\ell\)
is \(s < f\,2^\ell\). The [binary right shift](OnlineReachabilityPreservers/SteinerThinBitRoundingWork.lean#L27)
computes \(\lfloor s/2^\ell\rfloor\), stopping when the threshold word is empty
or the shift count is zero. The [binary comparison](OnlineReachabilityPreservers/SteinerBinaryArithmetic.lean#L332)
uses a subtraction borrow. The [rounding specification](OnlineReachabilityPreservers/SteinerThinBitRoundingWork.lean#L79)
proves the original inequality and a polynomial tally in the supplied word
lengths, including when the load represents a much larger value. This is the
arithmetic for a single row on supplied encodings.

The [decoded load read](OnlineReachabilityPreservers/SteinerBinaryIndexedWork.lean#L158)
selects the encoded cell that represents the reference entry. The
[binary threshold scan](OnlineReachabilityPreservers/SteinerThinBitScanWork.lean#L112)
reads and tests each supplied row, preserving the order and multiplicity
of passing rows. On duplicate-free arc rows the
[reference comparison](OnlineReachabilityPreservers/SteinerThinBitScanWork.lean#L144)
checks exact equality of the rounded arc sets. Its tally includes a list
walk and a binary comparison per row. The finite table and binary inputs
are supplied.

The [binary load initializer](OnlineReachabilityPreservers/SteinerThinBitInitializationWork.lean#L85)
constructs the fixed-width zero payload and all \(n^2\) row-major cells
from binary dimensions. Doubling the partial list directly follows the
[binary repetition bound](OnlineReachabilityPreservers/SteinerThinBitInitializationWork.lean#L30).
The measured work is polynomial in the count of cells, the numeric
payload width, and the lengths of both dimension words. The shared zero
payload is constructed even when there are no cells.

The [binary-label search](OnlineReachabilityPreservers/SteinerBinaryReachWork.lean#L153)
uses bit-by-bit equality on supplied encoded arcs. At any depth the output
is the exact ordered list used by the word-work search, encoded vertex by
vertex. The [Boolean demand test](OnlineReachabilityPreservers/SteinerBinaryReachWork.lean#L186)
agrees with its word-work counterpart. Given injective labels of width at
most \(w\), each sweep costs at most \(1+m(14+2(5w+8)n)\) in the
list-and-bit tally.

The [binary trial evaluator](OnlineReachabilityPreservers/SteinerThinBitServiceWork.lean#L25)
tests the demand on the passing labels at any supplied depth. Each vertex
uses one shared structural encoding, including in the query. With distinct
arc rows, the [reference comparison](OnlineReachabilityPreservers/SteinerThinBitServiceWork.lean#L79)
matches the thin replay's miss flag at depth \(n\). The tally covers the
rounding scan and the reachability check for that trial. Label construction,
load table conversion and counter representation remain outside this tally. The [native thin replay](OnlineReachabilityPreservers/SteinerUnaryThinOriginalPhase.lean#L45) checks the supplied chronological thin queue after canonical seed decoding succeeds.

The [cut-trace evaluator](OnlineReachabilityPreservers/SteinerThinBitCutTraceWork.lean#L74)
uses the same bit table for every supplied cut and query. Each cut's arcs
are distinct. Repeated uses of an arc in different cuts are allowed.
If all initial loads plus their terminal counts fit the payload width,
every intermediate increment fits as well. Lean checks the exact flags
in order and the complete ending load table against the indexed reference.
The [empty-table entry point](OnlineReachabilityPreservers/SteinerThinBitCutTraceWork.lean#L164)
also accounts for the initial binary allocation. The work bound sums the
charges for the supplied cut arcs and trials. Producing cuts from the
input graph and integrating every phase of the replay are separate.

A [planned number of cut-and-query steps](OnlineReachabilityPreservers/SteinerThinBitCapacityPlanWork.lean#L44)
is enough to choose the fixed payload width up front. Each arc appears at
most once per cut. The width is the length of the supplied plan word,
which suffices for every trace of length at most its value. The evaluator
charges this setup and agrees with the same indexed reference.

The [binary outgoing-cut evaluator](OnlineReachabilityPreservers/SteinerBinaryResidualCutWork.lean#L98)
swaps the endpoints of the supplied residual arcs so the reverse search
finds the vertices reachable from the source. It filters the supplied
original arc list in order. At vertex-count depth, the [flow refinement](OnlineReachabilityPreservers/SteinerBinaryResidualCutWork.lean#L138)
gives the exact outgoing cut of the residual source side when the residual
list represents the signed reference flow. Distinct original arcs give
distinct cut arcs. The polynomial tally includes traversal and binary label
comparisons. The residual arc encodings are supplied.

The [signed comparison](OnlineReachabilityPreservers/SteinerBinaryFlowCutWork.lean#L28)
tests a supplied flow word against an unsigned capacity. It accepts high-zero
padding and either sign for zero. The [residual row scan](OnlineReachabilityPreservers/SteinerBinaryFlowCutWork.lean#L103)
retains exactly the encoded rows whose flow is strictly below capacity, in
input order. If the supplied table describes every ordered vertex pair,
the [composed binary flow cut](OnlineReachabilityPreservers/SteinerBinaryFlowCutWork.lean#L151)
returns the exact reference cut and charges both the table scan and the graph
search.

The [signed unit update](OnlineReachabilityPreservers/SteinerBinaryFlowAugmentWork.lean#L20)
adds or subtracts one on an encoded word, increasing its magnitude width
by at most one. It also handles both signs of zero. The [table refinement](OnlineReachabilityPreservers/SteinerBinaryFlowAugmentWork.lean#L155)
checks membership of the arc and its reverse in the supplied path, applies
the two indicators of the reference flow update, and preserves every key
and capacity word in order. Repeated path entries count once by membership.
Both directions contribute opposite updates to the same entry. The tally
includes bitwise label comparisons and arithmetic. Path selection is supplied.

The [tight-cut lemma](OnlineReachabilityPreservers/SteinerCutFlow.lean#L499)
puts the residual source side inside every separating cut whose capacity
equals the flow value. The [canonical source-side theorem](OnlineReachabilityPreservers/SteinerCutFlow.lean#L519)
shows that two stalled valid flows with the same capacities and terminals
have equal values and equal residual source sides. The [bounded separator comparison](OnlineReachabilityPreservers/SteinerCutFlow.lean#L567)
therefore obtains the exact reference response upon reaching the supply or
stalling below it, even if the underlying valid flows differ.

The [binary route search](OnlineReachabilityPreservers/SteinerBinaryPathWork.lean#L298)
tests reverse reachability in increasing depth order, then chooses the first
arc into the previous layer at each step. A returned route is simple and
shortest, and failure means the target is unreachable at the supplied depth.
The tally charges the depth tests, the searches during reconstruction, and
label comparisons on the input arc list. The source and target use the
same injective labels as the supplied arcs.

The [binary augmentation run](OnlineReachabilityPreservers/SteinerBinaryFlowRunWork.lean#L87)
builds residual arcs from the table at each step, selects a simple path,
and applies the signed update. Lean checks the validity and exact value of
the terminal flow and the absence of a residual route when supply remains.
The [zero-flow separator](OnlineReachabilityPreservers/SteinerBinaryFlowRunWork.lean#L249)
builds the initial flow, runs the augmentations and extracts the outgoing
arcs of the reference separator's exact cut. It needs a supplied unsigned
capacity row for every ordered vertex pair and the original arc labels.
The bound uses the numeric supply and controls how wide the flow magnitudes
can grow. Graph and capacity preparation and the full replay are separate.

For any nonnegative capacity table, [clipping at the augmentation supply](OnlineReachabilityPreservers/SteinerClippedFlowCut.lean#L13)
keeps the exact optional separator result. A cut returned below the supply
has no crossing capacity affected by clipping, so its source side also
matches the original residual cut. The [binary clipped power](OnlineReachabilityPreservers/SteinerBinaryClippedPowerWork.lean#L89)
computes the lesser of \(2^\ell\) and the supplied ceiling. It scans at most
the ceiling's width to build a candidate. Both its output width and the
polynomial list-and-bit tally are bounded by the supplied input widths.

The [binary interval evaluator](OnlineReachabilityPreservers/SteinerBinaryIntervalWork.lean#L138)
uses reverse search on the swapped rows to find vertices reachable from the
source. A reverse search on the original rows finds vertices that can reach
the target. The evaluator retains each original
arc whose endpoints pass both tests. At vertex-count depth it agrees exactly
with ordered filtering by the reference demand interval, including repeated
rows. The charged work covers both searches and the arc scan on the supplied
encoded graph.

The [binary capacity evaluator](OnlineReachabilityPreservers/SteinerBinaryThinCapacityWork.lean#L87)
scans supplied keys, reads the exact indexed load on each active arc,
and uses the clipped power of two for its capacity. Inactive keys get
zero without a load read. The result preserves key order and multiplicity.
The tally includes binary label membership, the indexed lookup and the
clipped arithmetic on the supplied load and ceiling words.

The [prepared binary thin separator](OnlineReachabilityPreservers/SteinerBinaryThinCutWork.lean#L49)
agrees with the reference thin test on whether it finds a cut and on the
outgoing arcs of the returned cut. Intersecting the source side with the
demand interval keeps the same outgoing arcs because every interval arc
has both endpoints inside. The [entry from encoded graph rows](OnlineReachabilityPreservers/SteinerBinaryThinCutWork.lean#L141)
also computes the interval. Both entries take the pair keys, count words,
and current binary load cells as inputs. The tally includes the capacity
construction and the bounded solver.

The [binary thin loop](OnlineReachabilityPreservers/SteinerBinaryThinLoopWork.lean#L148)
builds the demand interval once. Every successful separator call updates
the current loads on exactly the outgoing cut. The final table and update
count agree with the reference fractional loop at the supplied fuel. The
fixed payload must fit the reference load cap, and the supplied original
arc list must be distinct. For one feasible demand, the charge includes
the interval setup, every update and at most one terminal cut test.

The [chronological binary fractional run](OnlineReachabilityPreservers/SteinerBinaryThinCoverWork.lean#L42)
passes the updated table directly to the next feasible demand and uses the
reference fuel for each request. The total load increases by at least the
number of successful updates. Its [entry from zero](OnlineReachabilityPreservers/SteinerBinaryThinCoverWork.lean#L155)
chooses a payload one bit wider than the supplied ceiling word and agrees
with the reference fractional cover. With \(m\) arcs, at most
\(m(1+\lfloor\log_2 m\rfloor)\) successful updates occur across the whole
trace, with zero updates at \(m=0\). The graph and demand encodings, pair
enumeration, and numeric controls are supplied.

The [binary rounded demand step](OnlineReachabilityPreservers/SteinerBinaryThinDemandWork.lean#L77)
runs the fractional loop at the paper's fuel bound and returns its updated
encoded loads and cut count. It then scans the supplied threshold rows once
and tests reachability in the resulting graph. The returned encoded arc list
and miss flag agree with the reference rounded trial. The work bound charges
the interval setup, fractional cuts, final cut probe, threshold scan, and
rounded reachability test.

The [rounded trace](OnlineReachabilityPreservers/SteinerBinaryThinRoundRunWork.lean#L47)
passes the same updated table across arrivals and carries the latest rounded
list. Its cumulative miss flag is [equivalent to a failed prefix](OnlineReachabilityPreservers/SteinerBinaryThinRoundRunWork.lean#L160).
When the supplied threshold rows represent a fixed thin sample, the
[binary entry from zero](OnlineReachabilityPreservers/SteinerBinaryThinRoundRunWork.lean#L198)
returns the original graph if any prefix misses, the last rounded graph
if all prefixes succeed, and the empty graph for an empty request list.
It allocates its own table, and its work bound substitutes the global load
budget for the total number of successful cuts. The sample rows and other
binary inputs are supplied.

The [binary threshold cache](OnlineReachabilityPreservers/SteinerBinaryThinSampleWork.lean#L110)
reads one stored threshold per arc in the supplied shared index order. It
represents each value at the specified width and gives each arc its encoded
labels. The [entry using the indexed sample](OnlineReachabilityPreservers/SteinerBinaryThinSampleWork.lean#L197)
runs the same binary thin phase with the constructed cache. It uses the arc
count word's width for the thresholds and skips preparation on an empty
request list. On a successful fixed-budget decode, the [sample projection](OnlineReachabilityPreservers/SteinerBinaryThinSampleWork.lean#L247)
identifies the indexed thresholds with the thin sample of that same packet.
The accounting includes the scan of the arc count word, charges parity and
halving at the reserved operand width, and uses the supplied endpoint
label-read allowance and indexed read model.

The [finite-input entry](OnlineReachabilityPreservers/SteinerBinaryFinInputWork.lean#L174)
reads the label width from the word for the vertex count and encodes the
typed graph and demand lists in their given order. The [pair builder](OnlineReachabilityPreservers/SteinerBinaryFinInputWork.lean#L130)
encodes each entry of the supplied vertex list and pairs the resulting
words, including self-pairs and any repeated vertices. When the vertex
list is complete, every ordered pair has a key. The refinement retains
the same thin graph and charges the encodings and generated pair rows.

The [typed thin graph](OnlineReachabilityPreservers/SteinerBinaryFinOutputWork.lean#L155)
decodes both labels of each selected row and assembles the finite arc set.
The [structural length bound](OnlineReachabilityPreservers/SteinerBinaryFinOutputWork.lean#L127)
counts the input arc list and the threshold cache. There is one threshold
per original arc, so the decoding and insertion costs are bounded using
the input arc list length. The result is the exact reference thin graph
on the same feasible trace and fixed sample, including the empty and
full-graph fallback cases.

The [late evaluator using binary thin rounds](OnlineReachabilityPreservers/SteinerBinaryLateWork.lean#L27)
uses the same chronological classification and hub routes as the earlier
list evaluator. An unhit thick request still selects the original graph.
Otherwise it unions the hub arcs and the typed binary graph for the selected
thin trace. The result agrees with the assembled algorithm at early cutoff
zero for the supplied hubs, seed index and feasible suffix. The bound adds
the existing hub word work to the thin work at the supplied widths and
counts. The [prepared-control entry](OnlineReachabilityPreservers/SteinerBinaryLateControlsWork.lean#L88)
computes those sizes and the rounding factor from the graph counts and
late threshold. Its [control calculation](OnlineReachabilityPreservers/SteinerBinaryLateControlsWork.lean#L35)
proves the exact binary widths and fuel and adds the setup charge to the
same mixed work model. The [full seeded replay with binary late rounds](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2687)
passes the shared decoded arc index and thin sample directly to this
evaluator at each evaluated prefix. It keeps the measured early phase and
returns the [exact fixed-budget prefix graphs](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2796)
on feasible traces with the reference evaluation count. Decoder exhaustion
uses the same fallback as the reference. The [work comparison](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2702)
bounds the added binary late charge at each feasible evaluation. The
[full tally](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2808)
includes the earlier measured work, all retained setup counters, and
the binary late allowance within this mixed model.

The [binary weighted charge update](OnlineReachabilityPreservers/SteinerBinaryWeightedLoadWork.lean#L44)
stores the current remainder, doubling factor, and weighted numerator for
one positive-cost edge. It adds the factor to the numerator and resets the
remainder and doubles the factor at the cost boundary. The two additions
and comparison have a bound in their input word widths. The [capped weighted capacity](OnlineReachabilityPreservers/SteinerBinaryWeightedCapacityWork.lean#L129)
reuses the numerator, increments a binary candidate and its stored cost
multiple, and stops when the multiple reaches the numerator or the flow
supply is reached. It returns the exact clipped rounded capacity. The
bound is polynomial in the numeric supply and the input word widths. The
[weighted cut](OnlineReachabilityPreservers/SteinerBinaryWeightedCutWork.lean#L155)
checks each supplied pair against the free arcs for the request. Free arcs
have full supply, paid arcs use their clipped capacity, and absent pairs
have zero capacity. On the complete represented pair table, the binary
separator returns the exact optional reference paid cut. The bound charges
table preparation and the bounded flow computation. Pair states and free
rows are supplied. The [paid table advance](OnlineReachabilityPreservers/SteinerBinaryWeightedUpdateWork.lean#L138)
adds one reference charge to each selected paid state. Membership makes
repeated cut entries count once. The update keeps the ordered labels and
proves the new word widths and a work bound for this one cut. The [weighted loop](OnlineReachabilityPreservers/SteinerBinaryWeightedLoopWork.lean#L62)
uses each updated table for the next separator call. With the supplied
fuel for a single demand, the final charges and chronological paid cuts
agree with the reference. Its bound includes each cut and update and the
final probe when reached. The [weighted trace](OnlineReachabilityPreservers/SteinerBinaryWeightedTraceWork.lean#L78)
extends the comparison to the entire chronological weighted network run.
Each request uses its own supplied free arcs, and the next request starts
from the preceding updated paid table. The theorem verifies the full cut
history, final paid charges, and work including the append operations.
The [binary initializer](OnlineReachabilityPreservers/SteinerBinaryWeightedInitWork.lean#L44)
uses metered cost and label readers on distinct supplied pair keys. It
builds the zero-charge table with the same order and accumulates the
paid cost. When the keys are complete, the [exact total](OnlineReachabilityPreservers/SteinerBinaryWeightedInitWork.lean#L134)
gives the [reference scale, its binary word, and the fuel](OnlineReachabilityPreservers/SteinerBinaryWeightedInitWork.lean#L170).
The work includes paid cost encodings, word additions, and the supplied
reader fees. The [weighted run from zero](OnlineReachabilityPreservers/SteinerBinaryWeightedRunWork.lean#L97)
already combines the initial table, computed controls, and chronological
trace with the [metered encoding of typed requests](OnlineReachabilityPreservers/SteinerBinaryWeightedRunWork.lean#L52).
It returns the reference cut history and paid charges on complete
distinct keys with the supplied positive-cost and injective label readers.
The [finite metric forest label reader](OnlineReachabilityPreservers/SteinerBinaryForestLabelsWork.lean#L64)
computes its shared history block and binary width once. Each label uses
the network tag, original root, side, and history rank. The proof gives
injectivity, the exact vertex count, and the recorded ranking and encoding
work.
The [binary fractional forest run](OnlineReachabilityPreservers/SteinerBinaryForestFractionalWork.lean#L154)
combines these labels with complete typed pair keys. It reads each paid
cost from the metered hop reader and builds each request's source and sink
leaf attachments. Given the exact prepared paid and free classes, the
result agrees with the reference fractional forest run. Its work bound
includes the measured requests, keys, labels, and weighted trace. The
[binary capacity reader](OnlineReachabilityPreservers/SteinerBinaryWeightedUnitsWork.lean#L87)
charges its encoded key scan, clipped capacity calculation, and numeric
decode. The [clipping lemma for ancestor cutoffs](OnlineReachabilityPreservers/SteinerBinaryWeightedUnitsWork.lean#L130)
shows that clipping the units at a limit of at least the tier power
leaves the dyadic tier, ancestor minima, and cutoff unchanged.
The [stored-row rounding evaluator](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L1871)
can use any metered capacity reader that preserves these cutoffs.
The [binary forest rounding theorem](OnlineReachabilityPreservers/SteinerBinaryForestRoundingWork.lean#L101)
instantiates this with the supplied binary paid states and the forest's
permanent zero-cost arcs. For fixed trial samples it returns the exact
reference rounded forest with separate word and seed-access tallies.
The [composed binary forest run](OnlineReachabilityPreservers/SteinerBinaryForestRunWork.lean#L46)
applies this evaluator to the final paid states of the binary fractional
trace. It encodes the supplied permanent free rows once for rounding.
With exact typed classes, complete forest links, and the metered hop and
seed readers, the result equals the reference rounded forest for the
supplied trials. The bound includes the fractional run, the setup and
rounding fees, and a separate seed-access tally.
The [weighted plan pass](OnlineReachabilityPreservers/SteinerWeightedPlanWork.lean#L116)
also returns the distinct raw zero-cost rows of the existing classification.
The [early prefix evaluator](OnlineReachabilityPreservers/SteinerBinaryEarlyWork.lean#L46)
uses the combined binary forest call on each reached prefix and reuses the
original validation, expansion, and fallback. Its bound counts the early
metric work separately and includes the fractional work, rounding and
seed reads. The [finite preparation](OnlineReachabilityPreservers/SteinerFinWeightedReplayWork.lean#L1179)
computes the exact metered hop table, paid and free classes, and trial
count. With the supplied metered samples it returns the reference early
graph and bounds the plan and trial-count preparation charge.
The [seeded replay with both binary solvers](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2887)
passes one decoded seed to the early weighted forest and late thin solver.
The [prefix theorem](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2935)
proves the exact reference graph at every feasible prefix and the same
number of evaluations as the earlier metered replay. On seed exhaustion,
the shared fallback supplies all prefix graphs.
The [uniform early allowance](OnlineReachabilityPreservers/SteinerBinaryEarlyBoundWork.lean#L133)
uses the typed forest dimensions, supplied reader bounds, and demand
count. It bounds the charged early metric work without evaluating the
fractional solver. The [full replay tally](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L3087)
includes the legacy validation and expansion counts, metered setup,
seed decoding and indexing, and both phases on every reached prefix.
The bound covers all recorded fields in the mixed model. A native
execution bound on original unary inputs is available from the [native prefix run](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixMachine.lean#L270) and its [total native transition bound](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixInputSize.lean#L66).
The [early size allowance](OnlineReachabilityPreservers/SteinerBinaryEarlyPolynomialWork.lean#L87)
bounds the label and row counts, scale, fuel, and trial count using the
original vertex count and forest height. With this allowance, the
[input-size replay theorem](OnlineReachabilityPreservers/SteinerBinaryReplaySizeWork.lean#L26)
gives the exact feasible prefix graphs and evaluation count together
with a common bound on all eight work fields. The bound uses only the
vertex and arc counts, raw arc list length, height, and number of requests.
The [fixed-height growth theorem](OnlineReachabilityPreservers/SteinerBinaryReplayAsymptotics.lean#L159)
bounds this size allowance by a constant times a fixed power of the sum
of the input sizes plus one. The [combined theorem](OnlineReachabilityPreservers/SteinerBinaryReplayAsymptotics.lean#L171)
bounds the recorded work and the fixed supply of fair bits by one such
polynomial. Its degree and leading bound depend only on the forest height.
On every feasible trace, the [last executable graph](OnlineReachabilityPreservers/SteinerBinaryReplayCompetitive.lean#L22)
equals the fixed-budget reference for every supplied bit word, including
on exhaustion.
It [serves all feasible requests](OnlineReachabilityPreservers/SteinerBinaryReplayCompetitive.lean#L36)
and [keeps every edge bought on an earlier prefix](OnlineReachabilityPreservers/SteinerBinaryReplayCompetitive.lean#L46).
The [finite-seed expected bound](OnlineReachabilityPreservers/SteinerBinaryReplayCompetitive.lean#L56)
applies directly to this executable graph. It uses one fixed feasible trace
and any serving offline subgraph.
The [metered final-result entry](OnlineReachabilityPreservers/SteinerBinaryReplayResultWork.lean#L50)
counts the input arcs once and folds over the replay records to find the
last graph and sum the recorded search fields. Its
[graph and tally theorem](OnlineReachabilityPreservers/SteinerBinaryReplayResultWork.lean#L68)
includes both passes. The [expected bound](OnlineReachabilityPreservers/SteinerBinaryReplayResultWork.lean#L111)
and the [fixed-height work and bit bound](OnlineReachabilityPreservers/SteinerBinaryReplayAsymptotics.lean#L194)
apply to this entry point.

The [arrival operation](OnlineReachabilityPreservers/SteinerBinaryArrivals.lean#L39)
receives the next request and stores the history in reverse order. It
reconstructs only the seen prefix and reuses the original graph and the
same sampled bit word. Its [exact total](OnlineReachabilityPreservers/SteinerBinaryArrivals.lean#L92)
includes empty initialization, every prefix replay, and the history scan.
The [combined Theorem 21 statement](OnlineReachabilityPreservers/SteinerBinaryArrivals.lean#L188)
uses one fixed height for each positive \(\varepsilon\). For every feasible
trace and supplied word, the graph serves the trace, extends all prior
outputs for that word, and the total recorded work plus the prescribed
bit count is polynomial. On every fixed feasible trace the final graph
has the same expected competitive bound under the uniform finite bit law.
The [exact budget computation](OnlineReachabilityPreservers/SteinerBinaryReplayResultWork.lean#L128)
uses the metered hop table, forest, weighted scale and decoder sizes before
any bits or demands are needed. The
[array sampler](OnlineReachabilityPreservers/SteinerBinaryReplayResultWork.lean#L218)
consumes exactly the required number of bits from any starting stream
position. The
[arrival refinement](OnlineReachabilityPreservers/SteinerBinaryArrivals.lean#L265)
keeps the original graph and history and charges the initialization once.
The [sampled arrival theorem](OnlineReachabilityPreservers/SteinerBinaryArrivals.lean#L329)
uses the fair-stream law to recover the same competitive expectation. Its
fixed-height polynomial includes seed length computation, draws, array
construction and the earlier mixed word and binary-list tally. The
[raw arc-list theorem](OnlineReachabilityPreservers/SteinerRawArcRows.lean)
also constructs the graph from possibly repeated arc rows. It keeps the
same bit count, prefix inclusion, and competitive expectation, with the
graph construction included in the polynomial tally. Equality of finite
vertex labels is a primitive in that tally. The [unary native prefix program](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixMachine.lean#L270)
accepts a possibly repeated original arc list in the unary encoding and a supplied finite tape.

The binary arc preparation encodes both endpoints of each raw row
once at the bit length of the vertex count. The deduplication pass
compares stored bit lists and returns the raw list's finite edge set,
including for empty lists and repeated arcs. The tally counts width
computation, encoding, bit comparisons, and extraction of retained
rows. Its cubic bound uses the vertex and raw-row counts.
[Exact graph preparation](OnlineReachabilityPreservers/SteinerRawArcRows.lean#L354) · [Cubic bound](OnlineReachabilityPreservers/SteinerRawArcRows.lean#L397).

The sampled binary-arc entry uses this preparation before drawing its
single word. For each supplied stream and trace it returns the exact
same graph, history, and stream position as the certified raw-arc
solver. Its recorded work exchanges the preparation charges. On every
fixed feasible trace, each supplied stream yields preserved reachability
and an increasing sequence of edge sets as requests arrive. The solver
reads exactly the prescribed number of stream bits. The same expected
competitive bound holds under the fair-stream measure. The fixed-height
recorded polynomial includes the bit comparisons at intake.
[Exact replay](OnlineReachabilityPreservers/SteinerBinaryRawOnline.lean#L39) · [Theorem 21 with binary arc preparation](OnlineReachabilityPreservers/SteinerBinaryRawOnline.lean#L89).

For a list of pairs of binary endpoint words, decoding succeeds exactly
when every word denotes a finite vertex label. The returned endpoint
values agree in order and multiplicity, including empty lists and
repeated pairs. If each word fits the declared width, the decoding tally is at
most the existing per-row bound at that width, including rejected input.
[Exact endpoint values](OnlineReachabilityPreservers/SteinerBinaryInputDecoding.lean#L9)
· [Acceptance condition](OnlineReachabilityPreservers/SteinerBinaryInputDecoding.lean#L60)
· [Work bound at the supplied width](OnlineReachabilityPreservers/SteinerBinaryInputDecoding.lean#L90).

The guarded decoder scans both word lengths per row and stops at the first
over-width row, before numerical decoding. It accepts the lists whose words fit the width
and whose endpoint values are below the finite vertex count. It preserves
the input endpoint values, row order and multiplicity. Its recorded-work bound adds
the scan at the actual raw bit count and the maximum decoding charge at
the supplied width, including for malformed input.
[Width check](OnlineReachabilityPreservers/SteinerBinaryInputGuard.lean#L29)
· [Exact decoded rows](OnlineReachabilityPreservers/SteinerBinaryInputGuard.lean#L63)
· [Acceptance condition](OnlineReachabilityPreservers/SteinerBinaryInputGuard.lean#L84)
· [Combined work bound](OnlineReachabilityPreservers/SteinerBinaryInputGuard.lean#L104).

The binary demand wrapper checks only the current pair of endpoint words.
A valid pair produces exactly the existing typed solver step for the decoded
demand, the saved history and the sampled seed. A malformed pair is rejected.
The input charge is bounded separately by the one-row width and decoding
budgets, including the actual supplied bit count on rejection.
[Exact step](OnlineReachabilityPreservers/SteinerBinaryArrivalWordInput.lean#L22)
· [Acceptance condition](OnlineReachabilityPreservers/SteinerBinaryArrivalWordInput.lean#L63)
· [Agreement on encoded demands](OnlineReachabilityPreservers/SteinerBinaryArrivalWordInput.lean#L83)
· [Recorded input charge](OnlineReachabilityPreservers/SteinerBinaryArrivalWordInput.lean#L96).

The binary session initializer validates the fixed graph's arc words before
sampling. A rejected graph preserves the initial stream position. On a
successful decode, the initializer prepares exactly the decoded graph,
reads its prescribed seed length and stores the existing empty-prefix
state. Each subsequent binary arrival reuses that graph and seed. A
separate tally accounts for decoding and graph preparation at setup and
for one decoded demand per arrival.
[Binary initialization](OnlineReachabilityPreservers/SteinerBinaryWordSession.lean#L20)
· [Rejection and stream position](OnlineReachabilityPreservers/SteinerBinaryWordSession.lean#L33)
· [Exact accepted initialization](OnlineReachabilityPreservers/SteinerBinaryWordSession.lean#L45)
· [Exact seed length](OnlineReachabilityPreservers/SteinerBinaryWordSession.lean#L60)
· [Stored-session step](OnlineReachabilityPreservers/SteinerBinaryWordSession.lean#L85)
· [Per-arrival input charge](OnlineReachabilityPreservers/SteinerBinaryWordSession.lean#L99).

A binary session reads one demand row at a time and stops at the first
rejection. At a width that can encode every vertex label, the final
session on a canonically encoded trace agrees exactly with the typed
arrival fold and stores the same fixed graph and seed. The guarded graph decoder preserves order and multiplicity on
canonical input. The extra trace input tally is bounded by the total count
of supplied bits and a per-row allowance at the advertised width, including
when replay stops early.
[Trace replay](OnlineReachabilityPreservers/SteinerBinaryWordTrace.lean#L9)
· [Exact typed fold](OnlineReachabilityPreservers/SteinerBinaryWordTrace.lean#L23)
· [Canonical graph decoding](OnlineReachabilityPreservers/SteinerBinaryWordTrace.lean#L42)
· [Input work for arbitrary traces](OnlineReachabilityPreservers/SteinerBinaryWordTrace.lean#L69).

The guarded word entry validates the fixed graph before drawing a seed,
then decodes each demand only when that row is served. For all arc and
demand encodings that pass the width and range checks, the final state
has exactly the graph and history of the typed solver on the decoded
inputs, with the same seed-stream position. The result keeps the graph
preparation charge outside the solver state as part of the input tally.
[Decoded trace agreement](OnlineReachabilityPreservers/SteinerBinaryWordOnline.lean#L9)
· [Guarded word entry](OnlineReachabilityPreservers/SteinerBinaryWordOnline.lean#L52)
· [Graph rejection](OnlineReachabilityPreservers/SteinerBinaryWordOnline.lean#L63)
· [Accepted result refinement](OnlineReachabilityPreservers/SteinerBinaryWordOnline.lean#L74).

For accepted binary graph rows and every fixed feasible binary demand
trace, the sampled word solver reads the prescribed seed, records every
request in order, preserves reachability and keeps the outputs increasing
across accepted prefixes. Against every serving offline subgraph it has
the same expected \(O(n^{3/5+\varepsilon})\) competitive bound. The sum of
recorded input and solver work is polynomial in the vertex count, row
counts, declared width and total supplied bit count. The input bound is
cubic in those dimensions and also covers rejection. A native execution
bound remains open.
[Input work bound](OnlineReachabilityPreservers/SteinerBinaryWordGuarantee.lean#L18)
· [Cubic input allowance](OnlineReachabilityPreservers/SteinerBinaryWordGuarantee.lean#L52)
· [Guarded binary Theorem 21](OnlineReachabilityPreservers/SteinerBinaryWordGuarantee.lean#L126).

The variable-length entry derives its allowances from the fixed graph
and one demand pair at a time. It accepts every encoding whose endpoint
values belong to the fixed vertex type. An invalid graph keeps the
initial seed-stream position, and a demand trace stops at its first
out-of-range value. Accepted traces refine the typed graph, history,
solver tally and stream position exactly. Polynomial total recorded work
now depends on vertex and row counts and the actual supplied endpoint
bits. The separate cubic input bound also applies to rejection. For fixed
\(\varepsilon\) and feasible decoded traces, accepted-prefix inclusion holds
for each shared stream. The competitive bound is an expectation under
the fair bit-stream measure.
Native execution of this variable-length binary entry and its rejection behavior remains open.
[Single demand semantics](OnlineReachabilityPreservers/SteinerBinaryVariableWordInput.lean#L58)
· [Variable-length entry](OnlineReachabilityPreservers/SteinerBinaryVariableWordInput.lean#L175)
· [Graph rejection](OnlineReachabilityPreservers/SteinerBinaryVariableWordInput.lean#L186)
· [Refinement](OnlineReachabilityPreservers/SteinerBinaryVariableWordInput.lean#L207)
· [Cubic input work](OnlineReachabilityPreservers/SteinerBinaryVariableWordInput.lean#L270)
· [Variable-length Theorem 21](OnlineReachabilityPreservers/SteinerBinaryVariableWordInput.lean#L355).

For typed requests, the final graph depends on the fixed graph and seed
and the first non-self occurrences in arrival order. The compact session
implements that rule online and agrees with the full-history replay
on any fixed feasible trace under the same seed. It retains at most one
entry per possible pair and bypasses replay on self or repeated requests.
After a feasible prefix with a duplicate-free arc list, recorded work per
feasible arrival is polynomial in the vertex count at fixed height.
Theorem 21 keeps exact prefix inclusion and the uniform finite seed
expectation. A native realization of this compact session remains open.
The [native original-prefix program](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixMachine.lean#L270)
replays a supplied revealed prefix.
[Dependence on first occurrences](OnlineReachabilityPreservers/SteinerBinaryCompactArrivals.lean#L53)
· [Per-prefix refinement](OnlineReachabilityPreservers/SteinerBinaryCompactArrivals.lean#L126)
· [Bounded history](OnlineReachabilityPreservers/SteinerBinaryCompactArrivals.lean#L147)
· [Per-arrival recorded work](OnlineReachabilityPreservers/SteinerBinaryCompactArrivals.lean#L160)
· [Compact-arrival Theorem 21](OnlineReachabilityPreservers/SteinerBinaryCompactArrivals.lean#L245).

The compact variable-length session deduplicates the decoded graph's
arc list at startup. Graph rejection consumes no bits. Acceptance
retains the exact graph, seed slice, and stream position of the earlier
entry. The empty-history graph agrees with compact initialization for
the new arc list. Each accepted request uses the compact step at its
decoded endpoint values, including padded representations of a pair
already seen. With a duplicate-free feasible stored history, at fixed
height the recorded cost of a reachable decoded pair depends
polynomially on the vertex count and the lengths of that pair's supplied
words. The request bound also covers out-of-range words. At fixed height,
a separate polynomial in the vertex count, supplied arc-row count and
actual endpoint bit count covers startup, including rejection. Native
execution time remains open.
[Startup with the original seed](OnlineReachabilityPreservers/SteinerBinaryCompactWordSession.lean#L103)
· [Exact variable-length request semantics](OnlineReachabilityPreservers/SteinerBinaryCompactWordSession.lean#L67)
· [Recorded startup bound](OnlineReachabilityPreservers/SteinerBinaryCompactWordSession.lean#L210)
· [Recorded request bound](OnlineReachabilityPreservers/SteinerBinaryCompactWordSession.lean#L169).

On accepted feasible words, the complete compact trace agrees pointwise
with the previous word solver's graph. The stream stops at the same
seed offset. The stored distinct non-self history is in reverse arrival
order and has length at most \(n^2\). One polynomial bounds recorded
startup and request work in the vertex count, both row counts and the actual bit
count at fixed height. Theorem 21 keeps accepted-prefix inclusion for
each fixed stream and the expected rate against any serving offline
subgraph under the fair bit stream.
[Whole-trace decoding](OnlineReachabilityPreservers/SteinerBinaryCompactWordOnline.lean#L29)
· [Seedwise graph refinement](OnlineReachabilityPreservers/SteinerBinaryCompactWordOnline.lean#L78)
· [Recorded total bound](OnlineReachabilityPreservers/SteinerBinaryCompactWordOnline.lean#L239)
· [Compact encoded Theorem 21](OnlineReachabilityPreservers/SteinerBinaryCompactWordOnline.lean#L295).

Instantiate the same compact solver with a finite sequential bit tape.
Each draw reads one list cell. The sampler keeps the exact seed tally
and reports exhaustion for a tape shorter than the seed budget.
Invalid graph words give the ordinary graph rejection and leave the tape
intact. With valid graph words and sufficient bits, the finite run agrees
with the stream run whose prefix is on the tape, including entry and
service tallies. The unused bits remain available. This holds for any
demand words. For accepted feasible traces the compact history and
polynomial recorded work bounds transfer, independent of the suffix.
[Tape source](OnlineReachabilityPreservers/SteinerBinarySeedTape.lean#L9)
· [Sampler](OnlineReachabilityPreservers/SteinerBinarySeedTape.lean#L46)
· [Tape exhaustion](OnlineReachabilityPreservers/SteinerBinarySeedTape.lean#L135)
· [Exact run](OnlineReachabilityPreservers/SteinerBinarySeedTape.lean#L153)
· [Polynomial recorded work](OnlineReachabilityPreservers/SteinerBinarySeedTape.lean#L187).

The accepted seed split also has a finite stack machine in Mathlib's
`FinTM2` model. Encode the requested count by unary markers followed by
the input bits. The machine loads the markers, transfers the requested
bits to a work stack, and restores them above a separator on the
input-output stack. The suffix stays in place. With enough bits, at
most \(3B+3\) transitions produce the same seed and suffix as the
sequential sampler for a budget of \(B\) bits. Mathlib verifies polynomial
time in the supplied encoding and a transition bound at the algorithm's
chosen budget at fixed height.
[Machine](OnlineReachabilityPreservers/SteinerSeedTapeMachine.lean#L47)
· [Transition certificate](OnlineReachabilityPreservers/SteinerSeedTapeMachine.lean#L206)
· [Stack-machine polynomial time](OnlineReachabilityPreservers/SteinerSeedTapeMachine.lean#L259)
· [Sampler agreement](OnlineReachabilityPreservers/SteinerSeedTapeMachine.lean#L283)
· [Chosen seed budget](OnlineReachabilityPreservers/SteinerSeedTapeMachine.lean#L295).

If the tape ends before the requested count, the machine clears the
two auxiliary stacks and emits the empty list. Every accepted result
contains the separator, even if the seed or suffix is empty. The same
\(3B+3\)-transition bound holds on every finite bit tape in the supplied
encoding. Lean checks both outcomes against the sequential sampler,
and the chosen seed-budget bound holds at fixed height in both cases.
The later [native prefix run](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixMachine.lean#L270) mounts the native sampler and both phases. It gives the [exact output graph](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixOutput.lean#L268) for every finite tape on feasible revealed prefixes and a [total native transition bound](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixInputSize.lean#L66) over the revealed prefixes.
[Short-tape transitions](OnlineReachabilityPreservers/SteinerSeedTapeMachine.lean#L350)
· [Total stack-machine polynomial time](OnlineReachabilityPreservers/SteinerSeedTapeMachine.lean#L412)
· [All-tape sampler agreement](OnlineReachabilityPreservers/SteinerSeedTapeMachine.lean#L431)
· [All-tape bound at the chosen budget](OnlineReachabilityPreservers/SteinerSeedTapeMachine.lean#L457).

A second finite stack machine compares two binary words separated on
the input stack. It transfers the first word through two stacks to
restore its low-bit-first order. It then scans both words and records
the subtraction borrow and exact bit-list equality. The numeric flag
allows unequal lengths and high zero bits. The equality flag compares
the original lists. The two flags agree with the outputs of the metered
comparison functions. The machine uses at most \(3L+R+3\) transitions
for word lengths \(L,R\).
A corollary checks an endpoint against a supplied binary word for the
vertex budget.
[Machine](OnlineReachabilityPreservers/SteinerBinaryComparisonMachine.lean#L54)
· [Comparison transitions](OnlineReachabilityPreservers/SteinerBinaryComparisonMachine.lean#L217)
· [Exact flags](OnlineReachabilityPreservers/SteinerBinaryComparisonMachine.lean#L238)
· [Stack-machine linear time](OnlineReachabilityPreservers/SteinerBinaryComparisonMachine.lean#L245)
· [Endpoint range check](OnlineReachabilityPreservers/SteinerBinaryComparisonMachine.lean#L265).

For a batch of endpoint checks, the input already pairs the low bits of
each endpoint word and the supplied bound word, padding the shorter
side with false and ending each pair with a separator. A single-stack
machine updates a borrow on each bit pair and combines the comparison
with the acceptance flag on each separator. It returns the correct
Boolean flag in at most one transition per supplied symbol plus one.
For graph rows, Lean bounds the encoding length by the total endpoint
bits plus twice the row count times one more than the bound-word
length. When the supplied bound word has value \(n\), the flag agrees
with the variable-word graph decoder at its actual input width.
[Batch range machine](OnlineReachabilityPreservers/SteinerBinaryRangeMachine.lean#L80)
· [Transition certificate](OnlineReachabilityPreservers/SteinerBinaryRangeMachine.lean#L177)
· [Linear batch polynomial](OnlineReachabilityPreservers/SteinerBinaryRangeMachine.lean#L234)
· [Exact variable-word graph flag](OnlineReachabilityPreservers/SteinerBinaryRangeMachine.lean#L263).

The binary addition machine reads a carry-in header and two
low-bit-first words supplied as padded bit pairs. It returns the bits
of `addBinaryWordsWithWork` in the same low-bit-first order. The
decoded output is the sum of both input values and the carry-in. The
machine takes at most twice the supplied encoding length plus two
transitions, which is at most twice the sum of the two word lengths
plus four.
[Addition machine](OnlineReachabilityPreservers/SteinerBinaryAdditionMachine.lean#L68)
· [Exact output and transition certificate](OnlineReachabilityPreservers/SteinerBinaryAdditionMachine.lean#L198)
· [Decoded sum](OnlineReachabilityPreservers/SteinerBinaryAdditionMachine.lean#L228)
· [Bound in the two word lengths](OnlineReachabilityPreservers/SteinerBinaryAdditionMachine.lean#L234)
· [Linear input polynomial](OnlineReachabilityPreservers/SteinerBinaryAdditionMachine.lean#L247).

A composed machine reads the supplied padded endpoint checks followed
by the supplied unary seed count and bit tape. Separate symbol tags mark
the boundary between these frames. If the graph check rejects, the
machine returns a rejection marker followed by the untouched seed
request in at most one transition per range symbol plus one. Otherwise
it runs the seed splitter and returns the tagged seed and suffix, or the
empty output on exhaustion. On graph rows, the machine agrees with the
guarded decoder and finite sampler at the actual variable-word entry
width. The full transition bound is the number of range symbols plus
three times the supplied count plus four.
[Composed machine](OnlineReachabilityPreservers/SteinerRangeSeedMachine.lean#L70)
· [Embedded subroutine evaluation](OnlineReachabilityPreservers/SteinerStackTagging.lean#L103)
· [Exact run](OnlineReachabilityPreservers/SteinerRangeSeedMachine.lean#L237)
· [Linear input polynomial](OnlineReachabilityPreservers/SteinerRangeSeedMachine.lean#L250)
· [Guarded graph and sampler agreement](OnlineReachabilityPreservers/SteinerRangeSeedMachine.lean#L275)
· [Rejection preserves the seed frame](OnlineReachabilityPreservers/SteinerRangeSeedMachine.lean#L303).

The alignment machine produces the padded pairs from two separately
framed low-bit-first words. The input uses one divider. The machine
moves the left word to a work stack, reads the two words in order,
and supplies false bits after either word ends. It returns exactly
`alignBinaryDigits`, whose width is the longer word's length. With
left width \(L\) and output width \(D\), the machine takes at most
\(2L+2D+4\) transitions. Its polynomial bound is four times the
framed input length.
[Alignment machine](OnlineReachabilityPreservers/SteinerBinaryAlignmentMachine.lean#L50)
· [Exact output width](OnlineReachabilityPreservers/SteinerBinaryAlignmentMachine.lean#L77)
· [Exact output and transition bound](OnlineReachabilityPreservers/SteinerBinaryAlignmentMachine.lean#L261)
· [Linear input polynomial](OnlineReachabilityPreservers/SteinerBinaryAlignmentMachine.lean#L293).

The machine composition proofs also cover subroutines that hand control
back to a caller and computations that use only some of the caller's
tape stacks. Redirecting a subroutine halt takes the caller to the
chosen live label in the same number of transitions. Embedding the
tape indices preserves those transitions and the contents of every
passive stack.
[Subroutine return](OnlineReachabilityPreservers/SteinerStackReturn.lean#L102)
· [Timed tape embedding](OnlineReachabilityPreservers/SteinerStackFrame.lean#L102)
· [Passive tape contents](OnlineReachabilityPreservers/SteinerStackFrame.lean#L39).

The raw-word adder reads one carry bit followed by two divider-framed
low-bit-first words. The alignment subroutine returns control with the
padded pairs. The caller restores the saved carry as the paired adder’s
header and invokes that adder on two of its three stacks. The output is the exact sum
word, including the carry-in. With left length \(L\) and larger length
\(D\), the machine takes at most \(2L+4D+10\) transitions, within six
times the total framed input length.
[Raw-word addition machine](OnlineReachabilityPreservers/SteinerRawBinaryAdditionMachine.lean#L79)
· [Exact output and transition bound](OnlineReachabilityPreservers/SteinerRawBinaryAdditionMachine.lean#L248)
· [Linear polynomial](OnlineReachabilityPreservers/SteinerRawBinaryAdditionMachine.lean#L276)
· [Decoded sum](OnlineReachabilityPreservers/SteinerBinaryAdditionMachine.lean#L228).

The raw range batch machine reads comparison requests with an inner
divider between each pair of words and an outer divider after each
request. It keeps later requests on a passive tape while the verified
raw-word comparator handles the current request. The machine reports
the conjunction of numeric checks in at most five transitions per
framed input symbol plus one. For graph rows it uses the supplied
bound word of value \(n\) in both endpoint requests. Its output agrees
with the guarded decoder at allowance \(n+E\), where \(E\) is the
total number of endpoint bits.
[Raw range batch machine](OnlineReachabilityPreservers/SteinerRawRangeBatchMachine.lean#L75)
· [Exact conjunction and transition bound](OnlineReachabilityPreservers/SteinerRawRangeBatchMachine.lean#L323)
· [Linear input polynomial](OnlineReachabilityPreservers/SteinerRawRangeBatchMachine.lean#L334)
· [Graph frame length](OnlineReachabilityPreservers/SteinerRawRangeBatchMachine.lean#L348)
· [Guarded decoder flag](OnlineReachabilityPreservers/SteinerRawRangeBatchMachine.lean#L362).

The raw startup machine combines the framed comparisons with the seed
splitter. The tag on each symbol identifies the range frame or the
seed frame. The range check leaves the full seed frame on a passive
tape. Graph rejection returns that frame behind a marker. Acceptance
runs the finite sampler and returns the tagged seed and suffix, or
the empty output on exhaustion. For \(N\) range symbols and a
supplied seed count \(B\), the bound is \(7N+3B+7\) transitions.
Graph rejection takes at most \(7N+4\) transitions.
[Raw startup machine](OnlineReachabilityPreservers/SteinerRawRangeSeedMachine.lean#L108)
· [Exact run](OnlineReachabilityPreservers/SteinerRawRangeSeedMachine.lean#L464)
· [Linear input polynomial](OnlineReachabilityPreservers/SteinerRawRangeSeedMachine.lean#L473)
· [Guarded decoder and finite sampler](OnlineReachabilityPreservers/SteinerRawRangeSeedMachine.lean#L497)
· [Rejection preserves the seed frame](OnlineReachabilityPreservers/SteinerRawRangeSeedMachine.lean#L514).

The range-frame encoder takes one binary bound followed by the
endpoint words. It retains the bound on a work stack, copies it
into each endpoint's comparison frame, and restores it for the next
endpoint. The output has one bound copy and two dividers per
endpoint. The machine returns exactly the frames consumed by the
raw range batch checker. For output length \(Y\) and bound length
\(B\), it uses at most \(3Y+3B+5\) transitions. In the original
framed input length \(X\), the polynomial bound is \(3X^2+6X+5\).
[Single-bound encoder](OnlineReachabilityPreservers/SteinerOneBoundRangeMachine.lean#L63)
· [Exact frame encoding and transitions](OnlineReachabilityPreservers/SteinerOneBoundRangeMachine.lean#L342)
· [Output length](OnlineReachabilityPreservers/SteinerOneBoundRangeMachine.lean#L384)
· [Input polynomial](OnlineReachabilityPreservers/SteinerOneBoundRangeMachine.lean#L431)
· [Graph request correspondence](OnlineReachabilityPreservers/SteinerOneBoundRangeMachine.lean#L456).

The single-bound startup machine reads one bound, all framed endpoint
words, and a seed frame with a supplied unary count. It restores the
graph prefix on the encoder's stack. The encoder returns its output
directly on the range checker's stack, with the seed frame still on the
input stack. If \(G\) is the graph prefix length, \(Y\) the expanded
range length, \(B\) the bound word length, and \(C\) the seed count,
the transition bound is \(2G+8Y+3B+3C+12\). The polynomial in the
complete original input length \(X\) is \(8X^2+13X+12\).
An out-of-range endpoint returns the full seed frame behind the marker
within \(2G+8Y+3B+9\) transitions. With bound value \(n\), the result
agrees with the guarded decoder's flag at \(n\) plus the endpoint bit
count, followed by the finite sampler on acceptance. Exhaustion
returns the empty output.
[Single-bound startup machine](OnlineReachabilityPreservers/SteinerSingleBoundStartupMachine.lean#L92)
· [Actual framed input](OnlineReachabilityPreservers/SteinerSingleBoundStartupMachine.lean#L326)
· [Exact run](OnlineReachabilityPreservers/SteinerSingleBoundStartupMachine.lean#L334)
· [Quadratic input polynomial](OnlineReachabilityPreservers/SteinerSingleBoundStartupMachine.lean#L348)
· [Guarded decoder and finite sampler](OnlineReachabilityPreservers/SteinerSingleBoundStartupMachine.lean#L379)
· [Rejection with its seed frame](OnlineReachabilityPreservers/SteinerSingleBoundStartupMachine.lean#L406).

The unary arithmetic machine reads framed operand pairs and returns
one tally per unit of their sum of products. For each tally of the left
operand, it copies the right operand to the answer and restores the
right stack. Each pair \((a,b)\) takes exactly \(2ab+4a+2b+4\) transitions.
One more transition halts with the other stacks empty. The entire
machine runs within \(X^2+4X+1\) transitions for \(X\) framed input
symbols. True marks each tally, and one false terminates each operand,
including zero.
[Unary sum of products machine](OnlineReachabilityPreservers/SteinerUnaryProductMachine.lean#L67)
· [Framed operand pairs](OnlineReachabilityPreservers/SteinerUnaryProductMachine.lean#L327)
· [Transitions per pair](OnlineReachabilityPreservers/SteinerUnaryProductMachine.lean#L309)
· [Exact unary output](OnlineReachabilityPreservers/SteinerUnaryProductMachine.lean#L371)
· [Exact total transitions](OnlineReachabilityPreservers/SteinerUnaryProductMachine.lean#L382)
· [Quadratic input polynomial](OnlineReachabilityPreservers/SteinerUnaryProductMachine.lean#L424).

The scaled arithmetic machine keeps the leading unary factor on a
passive stack while the first subroutine sums the operand products.
It frames the factor and the subtotal and runs the verified product
routine a second time. For the factor \(F\), subtotal \(S\), and first
run length \(T\), the transition count is exactly
\(T+2FS+6F+3S+9\). For \(X\) framed unary input symbols, the bound
is \(X^3+7X^2+19X+12\). Framing the prepared decoder dimensions as these
operands and supplying the correct forest width gives exactly the
graph's fixed bit budget as unary tallies. The dimensions, including
the forest width, are inputs to this certificate.
[Scaled product machine](OnlineReachabilityPreservers/SteinerScaledProductMachine.lean#L76)
· [Framed factor and pairs](OnlineReachabilityPreservers/SteinerScaledProductMachine.lean#L397)
· [Exact output](OnlineReachabilityPreservers/SteinerScaledProductMachine.lean#L412)
· [Exact transition count](OnlineReachabilityPreservers/SteinerScaledProductMachine.lean#L436)
· [Cubic input polynomial](OnlineReachabilityPreservers/SteinerScaledProductMachine.lean#L467)
· [Decoder dimensions and arithmetic](OnlineReachabilityPreservers/SteinerScaledProductMachine.lean#L494)
· [Exact graph-dependent count](OnlineReachabilityPreservers/SteinerScaledProductMachine.lean#L502).

The binary-to-unary endpoint machine reverses the low-bit-first word
and uses each digit to double its current unary value and add the new
bit. If the word has length \(W\), value \(V\), and \(J\) true bits, it
returns \(V\) tallies in exactly \(4W+3V+2-2J\) transitions. The result
includes empty and zero-padded words. If the range check accepts with
a supplied bound of value \(n\), the conversion returns exactly the
numeric endpoint index and uses at most \(4W+3n+2\) transitions.
[Binary to unary machine](OnlineReachabilityPreservers/SteinerBinaryToUnaryMachine.lean#L57)
· [Exact tally output](OnlineReachabilityPreservers/SteinerBinaryToUnaryMachine.lean#L293)
· [Exact transition identity](OnlineReachabilityPreservers/SteinerBinaryToUnaryMachine.lean#L285)
· [Bound in word length and value](OnlineReachabilityPreservers/SteinerBinaryToUnaryMachine.lean#L311)
· [Finite endpoint index](OnlineReachabilityPreservers/SteinerBinaryToUnaryMachine.lean#L319)
· [Accepted range flag](OnlineReachabilityPreservers/SteinerBinaryToUnaryMachine.lean#L328).

The computed-count sampler keeps the bit tape on a passive stack
while the arithmetic on prepared dimensions produces the count. It
places the resulting unary markers before the bits and then runs
the seed splitter. On success it returns the requested prefix and
the remaining tape. The output is empty exactly when the computed
count exceeds the number of supplied bits. With arithmetic frame
length \(Y\), arithmetic transitions \(T\), and count \(C\), the whole run
uses at most \(2Y+T+4C+6\) transitions. For the full framed input
length \(X\), the bound is \(3X^3+21X^2+59X+42\). With the prepared
dimensions and correct forest width, the result is the graph's
verified finite sampler at the exact graph bit budget.
[Computed-count seed machine](OnlineReachabilityPreservers/SteinerComputedSeedMachine.lean#L113)
· [Prepared dimensions and raw tape](OnlineReachabilityPreservers/SteinerComputedSeedMachine.lean#L392)
· [Exact output and transition bound](OnlineReachabilityPreservers/SteinerComputedSeedMachine.lean#L428)
· [Exact exhaustion condition](OnlineReachabilityPreservers/SteinerComputedSeedMachine.lean#L439)
· [Cubic input polynomial](OnlineReachabilityPreservers/SteinerComputedSeedMachine.lean#L445)
· [Verified graph finite sampler](OnlineReachabilityPreservers/SteinerComputedSeedMachine.lean#L481).

A batch of binary endpoints uses one delimiter per word. The machine
reverses each word onto the digit stack and starts the prepared unary
converter there. Both the later endpoints and the completed unary
frames stay on passive stacks during conversion. It returns one unary
frame per input word, with a delimiter for each zero value. Empty and
padded words are valid. With \(X\) framed input symbols and total
endpoint value \(S\), the transition bound is \(4X+5S+2\).
For graph rows already accepted by the guarded decoder, the output
encodes the exact pairs of finite endpoint indices in row order. With
\(r\) rows on \(n\) vertices and \(E\) endpoint bits, the conversion uses
at most \(4E+8r+10rn+2\) transitions.
[Framed endpoint conversion machine](OnlineReachabilityPreservers/SteinerEndpointUnaryBatchMachine.lean#L78)
· [Prepared digit loop](OnlineReachabilityPreservers/SteinerBinaryToUnaryMachine.lean#L347)
· [Raw endpoint frames](OnlineReachabilityPreservers/SteinerEndpointUnaryBatchMachine.lean#L290)
· [Output unary frames](OnlineReachabilityPreservers/SteinerEndpointUnaryBatchMachine.lean#L294)
· [Exact output and transition bound](OnlineReachabilityPreservers/SteinerEndpointUnaryBatchMachine.lean#L370)
· [Bound for valid indices](OnlineReachabilityPreservers/SteinerEndpointUnaryBatchMachine.lean#L400)
· [Agreement with the guarded graph decoder](OnlineReachabilityPreservers/SteinerEndpointUnaryBatchMachine.lean#L441).

The guarded graph machine keeps a copy of its single-bound input
while running the range checker with an internal empty seed request.
On acceptance it converts the original endpoint frames to right-tagged
unary values in row order. The rejection branch clears the saved frame
and returns a single left-tagged marker.
The output agrees with the guarded decoder at allowance \(n+E\),
where \(n\) is the numeric bound and \(E\) counts endpoint bits.
For \(X\) original framed symbols, the bound for both outcomes is
\(8X^2+21X+10Xn+19\). A rejected frame takes at most
\(8X^2+16X+13\) transitions, using only its original frame length.
[Guarded graph index machine](OnlineReachabilityPreservers/SteinerGuardedUnaryGraphMachine.lean#L131)
· [One-bound graph encoding](OnlineReachabilityPreservers/SteinerGuardedUnaryGraphMachine.lean#L543)
· [Exact original frame length](OnlineReachabilityPreservers/SteinerGuardedUnaryGraphMachine.lean#L638)
· [Exact guarded output](OnlineReachabilityPreservers/SteinerGuardedUnaryGraphMachine.lean#L618)
· [Accepted finite indices](OnlineReachabilityPreservers/SteinerGuardedUnaryGraphMachine.lean#L554)
· [Bound using the vertex count](OnlineReachabilityPreservers/SteinerGuardedUnaryGraphMachine.lean#L645)
· [Quadratic rejection](OnlineReachabilityPreservers/SteinerGuardedUnaryGraphMachine.lean#L668).

The unary arc membership machine compares a query with each ordered
graph row. It restores both query fields between comparisons and
returns one Boolean. Duplicate rows and loops are allowed.
The graph frames match the decoder's accepted payload after removing
the right tags. On finite endpoints the output is exactly membership
in the set of decoded arcs. For \(X\) framed symbols including the
query and all graph rows, the machine takes at most \(3X+1\) transitions.
[Unary arc membership machine](OnlineReachabilityPreservers/SteinerUnaryArcQueryMachine.lean#L95)
· [Query encoding](OnlineReachabilityPreservers/SteinerUnaryArcQueryMachine.lean#L403)
· [Accepted graph payload](OnlineReachabilityPreservers/SteinerUnaryArcQueryMachine.lean#L468)
· [Finite membership](OnlineReachabilityPreservers/SteinerUnaryArcQueryMachine.lean#L483)
· [Transition bound](OnlineReachabilityPreservers/SteinerUnaryArcQueryMachine.lean#L429)
· [Polynomial-time machine](OnlineReachabilityPreservers/SteinerUnaryArcQueryMachine.lean#L453).

The unary arc table stores the graph in reverse order and restores
that archive before each membership run. The run leaves the archive,
unread queries, and previous answers in place. The output has one
Boolean per query in the same order, including repeated queries.
For graph frame length \(G\), query frame length \(Q\), and \(q\)
queries, the machine takes at most \(2G+5Q+(5G+7)q+4\) transitions.
The bound in the whole framed input length \(X\) is \(5X^2+14X+4\).
[Unary arc table machine](OnlineReachabilityPreservers/SteinerUnaryArcTableMachine.lean#L98)
· [Graph and query encoding](OnlineReachabilityPreservers/SteinerUnaryArcTableMachine.lean#L523)
· [Ordered answer and transition bound](OnlineReachabilityPreservers/SteinerUnaryArcTableMachine.lean#L573)
· [Quadratic bound](OnlineReachabilityPreservers/SteinerUnaryArcTableMachine.lean#L614)
· [Polynomial-time machine](OnlineReachabilityPreservers/SteinerUnaryArcTableMachine.lean#L635)
· [Finite graph membership table](OnlineReachabilityPreservers/SteinerUnaryArcTableMachine.lean#L647).

The unary arc count machine runs the table and emits one true
tally for each true result. With \(q\) queries and \(C\) matching
query occurrences, the tally adds at most \(q+C+2\) transitions.
The bound is \(5X^2+16X+6\) in the supplied unary graph-and-query
frame of length \(X\). With a
duplicate-free candidate list covering the graph, the output length
is the number of distinct arcs in the decoded rows. The supplied
all-pairs candidate list enumerates source and target indices in order.
[Arc count machine](OnlineReachabilityPreservers/SteinerUnaryArcCountMachine.lean#L55)
· [Tally and transition bound](OnlineReachabilityPreservers/SteinerUnaryArcCountMachine.lean#L219)
· [Quadratic machine](OnlineReachabilityPreservers/SteinerUnaryArcCountMachine.lean#L254)
· [Exact finite cardinality](OnlineReachabilityPreservers/SteinerUnaryArcCountMachine.lean#L279)
· [All candidate arcs](OnlineReachabilityPreservers/SteinerUnaryArcCountMachine.lean#L299)
· [All-pairs cardinality run](OnlineReachabilityPreservers/SteinerUnaryArcCountMachine.lean#L315).

The unary arc enumerator takes the vertex count \(n\) as \(n\)
true tallies. It generates one candidate for each ordered source
and target pair, in increasing source and then target order. Its output
matches the framed all-pairs list used by the arc count. The frame has
\(n^3+n^2\) symbols. The machine takes at most
\(2n^3+5n^2+6n+3\) transitions, including the case \(n=0\).
[All-pairs enumerator](OnlineReachabilityPreservers/SteinerUnaryArcEnumerationMachine.lean#L81)
· [Unary vertex count](OnlineReachabilityPreservers/SteinerUnaryArcEnumerationMachine.lean#L416)
· [Exact all-pairs frame](OnlineReachabilityPreservers/SteinerUnaryArcEnumerationMachine.lean#L420)
· [Transition bound](OnlineReachabilityPreservers/SteinerUnaryArcEnumerationMachine.lean#L437)
· [Cubic time polynomial](OnlineReachabilityPreservers/SteinerUnaryArcEnumerationMachine.lean#L452)
· [Frame length](OnlineReachabilityPreservers/SteinerUnaryArcEnumerationMachine.lean#L493).

The query-frame machine reads one delimited unary vertex count
and the unary graph rows. It archives the graph during enumeration,
then restores those rows in order before a separator and the
generated all-pairs frame. For encoded graph length \(G\) in symbols
and vertex count \(n\), the transition bound is \(2n^3+5n^2+7n+2G+7\).
The result has \(G+1+n^3+n^2\) symbols and is the exact input of the
ordered arc table.
[Graph query-frame machine](OnlineReachabilityPreservers/SteinerUnaryGraphQueryFrameMachine.lean#L73)
· [Input encoding](OnlineReachabilityPreservers/SteinerUnaryGraphQueryFrameMachine.lean#L276)
· [Exact query-frame output](OnlineReachabilityPreservers/SteinerUnaryGraphQueryFrameMachine.lean#L280)
· [Transition bound](OnlineReachabilityPreservers/SteinerUnaryGraphQueryFrameMachine.lean#L298)
· [Exact result length](OnlineReachabilityPreservers/SteinerUnaryGraphQueryFrameMachine.lean#L333)
· [Cubic time polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphQueryFrameMachine.lean#L359).

The unary graph count machine composes query-frame generation and arc
counting. The prepared frame is already on the counter's input stack
when it starts. For ordered rows whose endpoints lie below the unary
vertex count, the output has one tally per distinct arc, including loops
and regardless of repeated rows. With unary input length \(X\) and
\(C=X^3+X^2+X\), the transition bound is
\(5C^2+16C+2X^3+5X^2+9X+13\).
[Unary graph count machine](OnlineReachabilityPreservers/SteinerUnaryGraphArcCountMachine.lean#L67)
· [Tally definition](OnlineReachabilityPreservers/SteinerUnaryGraphArcCountMachine.lean#L219)
· [Composed transition bound](OnlineReachabilityPreservers/SteinerUnaryGraphArcCountMachine.lean#L223)
· [Exact finite arc cardinality](OnlineReachabilityPreservers/SteinerUnaryGraphArcCountMachine.lean#L234)
· [Polynomial-time machine](OnlineReachabilityPreservers/SteinerUnaryGraphArcCountMachine.lean#L245).

The guarded count-frame adapter saves a copy of the binary vertex
count while the guarded decoder checks the original graph. On acceptance
it converts this saved word to a unary count, adds a delimiter and
preserves the exact decoded row order. The result is the unary graph
count input with each symbol right-tagged. On rejection it clears
the saved word and returns one left-tagged marker. For original framed
length \(X\) and vertex count \(n\), the transition bound is
\(8X^2+28X+10Xn+6n+31\). The rejection bound \(8X^2+19X+17\)
depends only on the original length.
[Guarded count-frame adapter](OnlineReachabilityPreservers/SteinerGuardedUnaryGraphCountFrameMachine.lean#L134)
· [Exact accepted frame](OnlineReachabilityPreservers/SteinerGuardedUnaryGraphCountFrameMachine.lean#L585)
· [Quadratic rejection](OnlineReachabilityPreservers/SteinerGuardedUnaryGraphCountFrameMachine.lean#L619)
· [Both output cases](OnlineReachabilityPreservers/SteinerGuardedUnaryGraphCountFrameMachine.lean#L645)
· [General transition bound](OnlineReachabilityPreservers/SteinerGuardedUnaryGraphCountFrameMachine.lean#L654).

The guarded dimension machine runs on the original single-bound binary
graph. It keeps a copy of the unary vertex count while counting the
distinct in-range arcs. On acceptance it returns the exact vertex count
and the cardinality of the decoded finite arc set, in two right-tagged
unary fields with one delimiter. A rejected graph returns the left-tagged
marker in at most \(8X^2+19X+18\) transitions for original frame length
\(X\). For vertex count \(n\), the accepted calculation fits an
intermediate frame of length at most \(T=X(n+1)\). With
\(C=T^3+T^2+T\), the full bound is
\(8X^2+28X+10Xn+9n+5C^2+16C+2T^3+5T^2+9T+48\).
[Guarded graph dimensions machine](OnlineReachabilityPreservers/SteinerGuardedGraphDimensionsMachine.lean#L118)
· [Output encoding](OnlineReachabilityPreservers/SteinerGuardedGraphDimensionsMachine.lean#L424)
· [Intermediate length bound](OnlineReachabilityPreservers/SteinerGuardedGraphDimensionsMachine.lean#L488)
· [Transition polynomial in two parameters](OnlineReachabilityPreservers/SteinerGuardedGraphDimensionsMachine.lean#L502)
· [Exact accepted dimensions](OnlineReachabilityPreservers/SteinerGuardedGraphDimensionsMachine.lean#L526)
· [Quadratic rejection](OnlineReachabilityPreservers/SteinerGuardedGraphDimensionsMachine.lean#L539)
· [Both output cases](OnlineReachabilityPreservers/SteinerGuardedGraphDimensionsMachine.lean#L555)
· [Full machine run](OnlineReachabilityPreservers/SteinerGuardedGraphDimensionsMachine.lean#L563).

The unary bit-width machine scans alternating stacks. Each nonempty
pass writes one output tally and keeps every second input tally for
the next pass. For a unary value \(n\), the result is \(\mathrm{Nat.size}(n)\)
in at most \(3n+1\) transitions. The index-width entry skips the first
input tally and returns \(\mathrm{Nat.size}(n-1)\) in at most \(3n+2\)
transitions. Natural subtraction at zero gives width zero for both an
empty label set and a one-label set in the index-width entry. Its
output width agrees with the [proposal width](OnlineReachabilityPreservers/SteinerSamplingWork.lean#L31)
used in seed decoding. The ordinary output also agrees with the
[bit-length calculation](OnlineReachabilityPreservers/SteinerSeedDecoderWork.lean#L16).
[Bit-width machine](OnlineReachabilityPreservers/SteinerUnaryBitWidthMachine.lean#L53)
· [Index-width machine](OnlineReachabilityPreservers/SteinerUnaryBitWidthMachine.lean#L57)
· [Exact width](OnlineReachabilityPreservers/SteinerUnaryBitWidthMachine.lean#L194)
· [Exact index width](OnlineReachabilityPreservers/SteinerUnaryBitWidthMachine.lean#L219)
· [Linear width bound](OnlineReachabilityPreservers/SteinerUnaryBitWidthMachine.lean#L231)
· [Linear index-width bound](OnlineReachabilityPreservers/SteinerUnaryBitWidthMachine.lean#L242).

The forest scale can be computed using one recurrence for each
orientation. Start with zero at every root. For the next height, sum
over vertices that reach the root, including the root itself. Add each
transfer weight and the previous total rooted at that vertex. The recurrence gives the exact
weight of the corresponding inward template. For the reversed graph,
use the original distance in the direction of the outward transfer.
Summing both rooted totals and taking the maximum with one gives the
exact priced forest scale.
[Rooted weight recurrence](OnlineReachabilityPreservers/SteinerForestScaleRecurrence.lean#L13)
· [Exact inward template weight](OnlineReachabilityPreservers/SteinerForestScaleRecurrence.lean#L110)
· [Scale in both orientations](OnlineReachabilityPreservers/SteinerForestScaleRecurrence.lean#L165)
· [Agreement with the priced forest](OnlineReachabilityPreservers/SteinerForestScaleRecurrence.lean#L172).

The distance-table evaluator keeps one vector of rooted weights at
each depth. For an \(n\)-vertex graph, every depth uses \(n\) potential
transfers per root and reads the preceding vector. An entry greater
than \(n\) is treated as unreachable. With the graph's exact hop
table, both orientations give the exact priced forest scale. The
scale is bounded by \(1+2n(n+1)^{h+1}\) at height \(h\), even for
arbitrary supplied distance entries. For the exact hop table, the
width machine reads the supplied unary scale tally and returns the
forest's bit width for seed decoding.
[Rooted weight vectors](OnlineReachabilityPreservers/SteinerForestScaleDistanceRounds.lean#L14)
· [Exact entry at each depth](OnlineReachabilityPreservers/SteinerForestScaleDistanceRounds.lean#L22)
· [Exact graph scale](OnlineReachabilityPreservers/SteinerForestScaleDistanceRounds.lean#L46)
· [Magnitude bound](OnlineReachabilityPreservers/SteinerForestScaleDistanceRounds.lean#L102)
· [Width from the supplied unary scale](OnlineReachabilityPreservers/SteinerForestScaleDistanceRounds.lean#L120).

The row-sum machine reads a field delimiter after each unary operand
and a separate marker after each row. It drops the field delimiters, retains one marker
per row and returns the total of each row in order. The transition
bound is \(2X+2\) for an input of \(X\) symbols. For a forest weight
round, supply a row per root with two operands per eligible transfer,
the distance and the previous rooted weight. The machine returns the
entire next vector in unary row order. At vertex count \(n\) and prior
depth \(h\), the prepared frame has at most
\(n\bigl(n(n+B+2)+1\bigr)\) symbols, where \(B\) is the verified
rooted-weight bound at depth \(h\).
[Unary row-sum machine](OnlineReachabilityPreservers/SteinerUnaryRowSumsMachine.lean#L48)
· [Framed operands and rows](OnlineReachabilityPreservers/SteinerUnaryRowSumsMachine.lean#L179)
· [Exact row totals and transition bound](OnlineReachabilityPreservers/SteinerUnaryRowSumsMachine.lean#L213)
· [Correspondence to the cached round](OnlineReachabilityPreservers/SteinerUnaryRowSumsMachine.lean#L253)
· [Prepared frame size](OnlineReachabilityPreservers/SteinerUnaryRowSumsMachine.lean#L299)
· [Machine round on supplied operands](OnlineReachabilityPreservers/SteinerUnaryRowSumsMachine.lean#L312).

The capped transfer machine receives the unary cap \(n\), distance
\(d\) and earlier rooted weight \(s\). It compares two all-one words
of lengths \(d\) and \(n+1\) using the verified binary comparator.
The first flag accepts exactly when \(d\le n\). The machine then
emits \(d+s\) tallies, or zero tallies for a distance above the cap.
The transition bound is \(5X+1\) in the unary frame length \(X\).
For a supplied entry of the exact hop table and its previous rooted
weight, the frame length is at most \(2n+B+3\), where \(B\) bounds
the preceding vector entries.
[Capped transfer machine](OnlineReachabilityPreservers/SteinerUnaryCappedSumMachine.lean#L89)
· [Three unary operands](OnlineReachabilityPreservers/SteinerUnaryCappedSumMachine.lean#L384)
· [Exact accepted contribution](OnlineReachabilityPreservers/SteinerUnaryCappedSumMachine.lean#L405)
· [Exact zero contribution](OnlineReachabilityPreservers/SteinerUnaryCappedSumMachine.lean#L424)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryCappedSumMachine.lean#L474)
· [Exact supplied table entry](OnlineReachabilityPreservers/SteinerUnaryCappedSumMachine.lean#L492)
· [Prepared frame bound](OnlineReachabilityPreservers/SteinerUnaryCappedSumMachine.lean#L516).

The capped row machine reads a complete frame of unary cell operands,
with distinct cell and row delimiters. It runs the capped transfer
machine on each cell and holds the unread cells and accumulated sums
on passive stacks. It returns one unary sum and row marker per row,
including empty rows. For \(X\) input symbols it takes at most
\(9X+2\) transitions. For a full supplied forest round in one orientation, the
output is the exact next weight vector, including zero contributions from
unreachable transfers. On an exact hop table the input has at most
\(n\bigl(n(2n+B+4)+1\bigr)\) symbols, where \(B\) bounds the previous
vector at depth \(h\).
[Capped row machine](OnlineReachabilityPreservers/SteinerUnaryCappedRowsMachine.lean#L93)
· [Ordered cell input](OnlineReachabilityPreservers/SteinerUnaryCappedRowsMachine.lean#L340)
· [Exact row sums and linear bound](OnlineReachabilityPreservers/SteinerUnaryCappedRowsMachine.lean#L498)
· [Full round operand list](OnlineReachabilityPreservers/SteinerUnaryCappedRowsMachine.lean#L534)
· [Exact-hop frame bound](OnlineReachabilityPreservers/SteinerUnaryCappedRowsMachine.lean#L559)
· [Machine round on supplied cells](OnlineReachabilityPreservers/SteinerUnaryCappedRowsMachine.lean#L579).

The shared-cap machine reads one unary cap followed by rows of
distance and prior-weight pairs. It copies the cap into each cell,
clears the saved copy and starts the capped row machine on the
expanded frame. Empty rows and the original row order are preserved.
For cap \(n\) and input length \(X\), the expanded frame has at most
\((n+2)X\) symbols, and the whole run takes at most
\(12X^2+26X+6\) transitions. The forest-round instance gives the
exact next vector from the supplied pairs in one orientation.
[Shared-cap row machine](OnlineReachabilityPreservers/SteinerUnarySharedCapRowsMachine.lean#L97)
· [Single-cap input frame](OnlineReachabilityPreservers/SteinerUnarySharedCapRowsMachine.lean#L337)
· [Expanded size bound](OnlineReachabilityPreservers/SteinerUnarySharedCapRowsMachine.lean#L507)
· [Composed transition bound](OnlineReachabilityPreservers/SteinerUnarySharedCapRowsMachine.lean#L571)
· [Quadratic transition polynomial](OnlineReachabilityPreservers/SteinerUnarySharedCapRowsMachine.lean#L600)
· [Exact supplied-pair forest round](OnlineReachabilityPreservers/SteinerUnarySharedCapRowsMachine.lean#L624).

The distance-round adapter takes the cap, the previous rooted-weight
vector and the rectangular matrix of distance rows. It matches each
distance to the prior weight in the same column and restores the
stored vector after every row. The result is the exact frame expected
by the shared-cap evaluator, including empty rows and zero fields.
From an input of \(X\) symbols it prepares at most \(X^2+X\) symbols
in at most \(4X^2+7X+5\) transitions. The forest instance supplies
the matrix in root order and uses the cached vector for one orientation.
[Distance-round adapter](OnlineReachabilityPreservers/SteinerUnaryDistanceRoundFrameMachine.lean#L83)
· [Rectangular request](OnlineReachabilityPreservers/SteinerUnaryDistanceRoundFrameMachine.lean#L477)
· [Compact input encoding](OnlineReachabilityPreservers/SteinerUnaryDistanceRoundFrameMachine.lean#L494)
· [Paired frame size](OnlineReachabilityPreservers/SteinerUnaryDistanceRoundFrameMachine.lean#L598)
· [Exact frame and transition bound](OnlineReachabilityPreservers/SteinerUnaryDistanceRoundFrameMachine.lean#L627)
· [Exact frame for one forest orientation](OnlineReachabilityPreservers/SteinerUnaryDistanceRoundFrameMachine.lean#L680).

The composed distance-round machine accepts one cap, one previous
weight vector and the distance matrix. The frame adapter returns
directly to the shared-cap evaluator with the prepared input already
on its input stack. It computes the exact next vector for one forest
orientation. For compact input length \(X\) and \(C=X^2+X\), the
transition bound is \(12C^2+26C+4X^2+7X+11\).
[Composed distance round](OnlineReachabilityPreservers/SteinerUnaryDistanceRoundMachine.lean#L72)
· [Exact answer encoding](OnlineReachabilityPreservers/SteinerUnaryDistanceRoundMachine.lean#L171)
· [Composed transition bound](OnlineReachabilityPreservers/SteinerUnaryDistanceRoundMachine.lean#L176)
· [Actual transition polynomial](OnlineReachabilityPreservers/SteinerUnaryDistanceRoundMachine.lean#L212)
· [Exact next forest vector](OnlineReachabilityPreservers/SteinerUnaryDistanceRoundMachine.lean#L227).

The round output can be archived as the next previous-weight vector.
A finite-stack machine preserves each unary total, changes its row
marker to a field delimiter, and reverses the resulting symbol stream
in one transition per input symbol plus the halt. The exact compact
request separates into one cap, the previous vector, and the ordered
distance rows. An entry bound of \(B\) gives at most \(n(B+1)\) symbols
for the previous vector of length \(n\).
[Prior archive machine](OnlineReachabilityPreservers/SteinerUnaryRoundPriorArchiveMachine.lean#L25)
· [Vector length bound](OnlineReachabilityPreservers/SteinerUnaryRoundPriorArchiveMachine.lean#L120)
· [Exact archive transition bound](OnlineReachabilityPreservers/SteinerUnaryRoundPriorArchiveMachine.lean#L169)
· [Exact compact request components](OnlineReachabilityPreservers/SteinerUnaryRoundPriorArchiveMachine.lean#L197).

The repeated-round machine reads a unary height, one cap, and one
distance matrix for the chosen orientation. It starts with the zero
vector, restores the cap and matrix after loading each round, and
archives the exact resulting vector for the next depth. It returns
the final vector in row order and clears the working stacks, including
at height zero. The actual transition bound is a polynomial in the
encoded input length for each fixed height. Each intermediate prior
vector uses at most \(X(X^{h+1}+1)\) symbols at input length \(X\) and height \(h\).
[Repeated distance rounds](OnlineReachabilityPreservers/SteinerUnaryDistanceHeightMachine.lean#L137)
· [Height and distance input](OnlineReachabilityPreservers/SteinerUnaryDistanceHeightMachine.lean#L676)
· [Transition bound](OnlineReachabilityPreservers/SteinerUnaryDistanceHeightMachine.lean#L806)
· [Exact final vector](OnlineReachabilityPreservers/SteinerUnaryDistanceHeightMachine.lean#L811)
· [Fixed-height transition polynomial](OnlineReachabilityPreservers/SteinerUnaryDistanceHeightMachine.lean#L834).

The total machine reads an ordered vector of unary row totals and
accumulates every tally on a live stack. The final call can add one
tally when the combined count is zero. Each call uses one transition
per input symbol plus the final transition. Summing the vectors for
the two distance orders and taking the maximum with one gives the
distance-table scale. On exact hop counts it gives the priced forest scale.
[Unary total accumulator](OnlineReachabilityPreservers/SteinerUnaryRoundTotalMachine.lean#L37)
· [Exact run with a previous total](OnlineReachabilityPreservers/SteinerUnaryRoundTotalMachine.lean#L118)
· [Scale from both vector sums](OnlineReachabilityPreservers/SteinerUnaryRoundTotalMachine.lean#L136).

The composed scale machine receives a distance table encoded in both
transfer orders. It reuses the round tapes and preserves the pending
second request and the running total between stages. The two runs
accumulate exactly the rooted weights in the two orientations, and
the last total takes the maximum with one. For exact graph hop data
the result is the priced forest scale. The transition bound is a
polynomial in the supplied frame length for each fixed height.
[Two-orientation scale machine](OnlineReachabilityPreservers/SteinerUnaryForestScaleMachine.lean#L107)
· [Input in both transfer orders](OnlineReachabilityPreservers/SteinerUnaryForestScaleMachine.lean#L421)
· [Exact native scale](OnlineReachabilityPreservers/SteinerUnaryForestScaleMachine.lean#L483)
· [Fixed-height transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestScaleMachine.lean#L541)
· [Exact scale from graph hops](OnlineReachabilityPreservers/SteinerUnaryForestScaleMachine.lean#L553).

For the forest proposal width, the scale machine returns directly
to unary halving with the scale tally on the halving input stack.
The result is the exact bit width of the positive scale. The native
transition polynomial adds \(6X^{h+2}+4\) to the scale bound, at
encoded frame length \(X\) and fixed height \(h\). With exact graph
hop data, the result is \(\log_2 S+1\), with integer logarithm, for
the forest scale \(S\) used in seed decoding.
[Composed proposal-width machine](OnlineReachabilityPreservers/SteinerUnaryForestProposalWidthMachine.lean#L70)
· [Exact width run](OnlineReachabilityPreservers/SteinerUnaryForestProposalWidthMachine.lean#L196)
· [Fixed-height transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestProposalWidthMachine.lean#L230)
· [Exact graph proposal width](OnlineReachabilityPreservers/SteinerUnaryForestProposalWidthMachine.lean#L242).

The graph-to-distance recurrence starts at zero on the diagonal and
at the sentinel \(n+1\) elsewhere. A simultaneous round takes the
minimum of each old value and the unit-cost relaxations along its
outgoing arcs, using the preceding table for every entry. An entry
at depth \(r\) is at most \(q\le n\) exactly when reverse search
finds its source by depth \(\min(r,q)\). After \(n\) rounds all
entries equal the exact hop counts, including unreachable pairs.
[One entry update](OnlineReachabilityPreservers/SteinerDistanceHopRounds.lean#L22)
· [Simultaneous recurrence](OnlineReachabilityPreservers/SteinerDistanceHopRounds.lean#L27)
· [Exact threshold characterization](OnlineReachabilityPreservers/SteinerDistanceHopRounds.lean#L71)
· [Exact hop counts after one pass per vertex](OnlineReachabilityPreservers/SteinerDistanceHopRounds.lean#L150).

The native minimum machine matches the unary tallies of each
candidate against the current minimum. It moves the matched tallies
to the other buffer and discards the unmatched part of the old
minimum. The output is the minimum of the initial value and every
supplied candidate, in at most \(2X+1\) transitions for frame length
\(X\). A supplied relaxation cell has \(n+1\) fields and at most
\((n+1)(n+3)\) symbols. The machine evaluates that cell to the exact
next hop entry.
[Unary minimum machine](OnlineReachabilityPreservers/SteinerUnaryMinimumMachine.lean#L59)
· [Exact minimum and time bound](OnlineReachabilityPreservers/SteinerUnaryMinimumMachine.lean#L322)
· [Prepared hop cell length](OnlineReachabilityPreservers/SteinerUnaryMinimumMachine.lean#L361)
· [Exact next hop entry](OnlineReachabilityPreservers/SteinerUnaryMinimumMachine.lean#L391).

Given the unary vertex count and the original arc rows, the native
graph table machine generates all ordered-pair queries and returns
one membership bit for each pair in source and target order. The
query generator returns directly to the table evaluator. The
\(n^2\) flags agree with the finite graph even for duplicate input
rows and diagonal arcs. The transition bound is polynomial in the
length of the supplied unary graph frame.
[Graph adjacency machine](OnlineReachabilityPreservers/SteinerUnaryGraphArcFlagsMachine.lean#L67)
· [Actual graph-to-flag run](OnlineReachabilityPreservers/SteinerUnaryGraphArcFlagsMachine.lean#L223)
· [Exact finite graph membership](OnlineReachabilityPreservers/SteinerUnaryGraphArcFlagsMachine.lean#L234)
· [Native transition polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphArcFlagsMachine.lean#L246)
· [Exact flag count](OnlineReachabilityPreservers/SteinerUnaryGraphArcFlagsMachine.lean#L260).

For a fixed target, the hop recurrence updates one distance column
using rectangular rows of transfer codes. The diagonal code keeps
the old value. Off the diagonal, an arc adds one and an absent arc
gives the sentinel \(n+1\). Taking each row's minimum gives exactly the
next distance column. The existing native adapter pairs the matrix
codes with one stored earlier column in source and successor order.
The supplied compact frame has at most \(4n^2+4n+3\) symbols.
[Diagonal, arc and missing codes](OnlineReachabilityPreservers/SteinerDistanceHopTransferRows.lean#L12)
· [Exact next hop column](OnlineReachabilityPreservers/SteinerDistanceHopTransferRows.lean#L71)
· [Exact cell pairing](OnlineReachabilityPreservers/SteinerDistanceHopTransferRows.lean#L113)
· [Compact frame length](OnlineReachabilityPreservers/SteinerDistanceHopTransferRows.lean#L132)
· [Native frame preparation on a supplied table](OnlineReachabilityPreservers/SteinerDistanceHopTransferRows.lean#L167).

The native transfer machine reads the cap, the code and the previous
value as three unary fields. Code zero keeps the value, code one adds
a tally, and a larger code emits the stored cap. The machine takes at
most \(2X\) transitions for encoded length \(X\). A supplied graph cell
gives the exact candidate of the rectangular hop recurrence.
[Unary transfer machine](OnlineReachabilityPreservers/SteinerUnaryHopTransferCandidateMachine.lean#L82)
· [Exact field length](OnlineReachabilityPreservers/SteinerUnaryHopTransferCandidateMachine.lean#L268)
· [Exact candidate and transition bound](OnlineReachabilityPreservers/SteinerUnaryHopTransferCandidateMachine.lean#L290)
· [Exact supplied graph transfer](OnlineReachabilityPreservers/SteinerUnaryHopTransferCandidateMachine.lean#L332).

For an expanded source row, the adapter reads the initial cap and
runs the transfer machine on each fully supplied cell. It keeps the
unread cells while archiving each result as a minimum operand, and
restores the operands in their original order. The native result is
the exact input of the minimum machine. It has at most \(X\) symbols
and takes at most \(6X+2\) transitions to prepare, where \(X\) is the
supplied expanded row length. An empty row supplies the cap alone.
[Source-row frame adapter](OnlineReachabilityPreservers/SteinerUnaryHopMinimumRowFrameMachine.lean#L98)
· [Expanded input](OnlineReachabilityPreservers/SteinerUnaryHopMinimumRowFrameMachine.lean#L411)
· [Prepared length bound](OnlineReachabilityPreservers/SteinerUnaryHopMinimumRowFrameMachine.lean#L429)
· [Exact prepared frame and time](OnlineReachabilityPreservers/SteinerUnaryHopMinimumRowFrameMachine.lean#L454)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryHopMinimumRowFrameMachine.lean#L500).

The completed source-row run passes the prepared operand stream
directly to the minimum machine on the same input stack. It returns
the exact next hop entry for a supplied expanded graph row, with at
most \(8X+3\) transitions on an input frame of length \(X\).
[Composed hop-row machine](OnlineReachabilityPreservers/SteinerUnaryHopMinimumRowMachine.lean#L65)
· [Exact row computation](OnlineReachabilityPreservers/SteinerUnaryHopMinimumRowMachine.lean#L154)
· [Linear native transition polynomial](OnlineReachabilityPreservers/SteinerUnaryHopMinimumRowMachine.lean#L178)
· [Exact next hop from a supplied source row](OnlineReachabilityPreservers/SteinerUnaryHopMinimumRowMachine.lean#L195).

The shared-cap adapter reads the compact stream of code and prior
pairs. It copies the cap into each row header and cell frame and keeps
one marker after every row, including an empty row. For compact input
length \(X\) and cap \(c\), the expanded output has length at most
\((c+3)X\) and the machine uses at most \(3X^2+9X+4\) transitions.
[Shared-cap row-frame machine](OnlineReachabilityPreservers/SteinerUnaryHopSharedCapRowFramesMachine.lean#L61)
· [Expanded row stream](OnlineReachabilityPreservers/SteinerUnaryHopSharedCapRowFramesMachine.lean#L488)
· [Output length](OnlineReachabilityPreservers/SteinerUnaryHopSharedCapRowFramesMachine.lean#L533)
· [Exact run and bound](OnlineReachabilityPreservers/SteinerUnaryHopSharedCapRowFramesMachine.lean#L560)
· [Quadratic native transition polynomial](OnlineReachabilityPreservers/SteinerUnaryHopSharedCapRowFramesMachine.lean#L597).

The row loop consumes the expanded stream, runs the exact minimum
machine once per marked row and emits the unary minima in row order.
It retains a marker for each result, including zero, and clears all
other stacks. The output fits in the expanded input length \(Y\),
and the loop takes at most \(12Y+2\) transitions.
[Native minimum loop](OnlineReachabilityPreservers/SteinerUnaryHopMinimumRowsMachine.lean#L65)
· [Ordered answer frame](OnlineReachabilityPreservers/SteinerUnaryHopMinimumRowsMachine.lean#L321)
· [Answer length bound](OnlineReachabilityPreservers/SteinerUnaryHopMinimumRowsMachine.lean#L375)
· [Exact run and time](OnlineReachabilityPreservers/SteinerUnaryHopMinimumRowsMachine.lean#L401)
· [Linear native transition polynomial](OnlineReachabilityPreservers/SteinerUnaryHopMinimumRowsMachine.lean#L420).

The native column machine composes the prior pairing, shared-cap
expansion, and row minima with both handoffs on the same live stack.
For a supplied transfer-code matrix and the previous hop column at a
fixed target, it emits the exact next column. If \(X\) is the compact
input length and \(C=X^2+X\), the transition bound is
\(15C^2+45C+4X^2+7X+11\).
[Native hop round](OnlineReachabilityPreservers/SteinerUnaryHopRoundMachine.lean#L87)
· [Exact composed run](OnlineReachabilityPreservers/SteinerUnaryHopRoundMachine.lean#L221)
· [Transition polynomial](OnlineReachabilityPreservers/SteinerUnaryHopRoundMachine.lean#L271)
· [Exact next-column answer](OnlineReachabilityPreservers/SteinerUnaryHopRoundMachine.lean#L285)
· [Exact next-column run](OnlineReachabilityPreservers/SteinerUnaryHopRoundMachine.lean#L297).

The repeated hop machine keeps a single copy of the transfer-code
matrix, archives the next prior after each round, and returns an exact
column from the supplied initialized column after one pass per vertex.
The layout has room for every intermediate prior in the original input
length \(X\), so every reconstructed request has length at most \(2X\).
The transition polynomial is uniform in the unary round count.
[Repeated native hop machine](OnlineReachabilityPreservers/SteinerUnaryHopRoundLoopMachine.lean#L138)
· [Compact input with starting column](OnlineReachabilityPreservers/SteinerUnaryHopRoundLoopMachine.lean#L714)
· [Uniform transition bound](OnlineReachabilityPreservers/SteinerUnaryHopRoundLoopMachine.lean#L851)
· [Exact iteration](OnlineReachabilityPreservers/SteinerUnaryHopRoundLoopMachine.lean#L856)
· [Exact target column](OnlineReachabilityPreservers/SteinerUnaryHopRoundLoopMachine.lean#L879)
· [Native transition polynomial](OnlineReachabilityPreservers/SteinerUnaryHopRoundLoopMachine.lean#L890).

Given the vertex count and the source-ordered adjacency bits, the
code-matrix adapter marks the diagonal and emits exact transfer codes
with field and row delimiters. The diagonal has code zero even when
the input contains a loop. The native run takes at most \(7X\)
transitions and emits at most \(3X\) symbols on input length \(X\).
[Native code-matrix adapter](OnlineReachabilityPreservers/SteinerUnaryHopCodeMatrixMachine.lean#L59)
· [Adjacency input encoding](OnlineReachabilityPreservers/SteinerUnaryHopCodeMatrixMachine.lean#L377)
· [Framed code matrix](OnlineReachabilityPreservers/SteinerUnaryHopCodeMatrixMachine.lean#L381)
· [Output length](OnlineReachabilityPreservers/SteinerUnaryHopCodeMatrixMachine.lean#L481)
· [Exact adapter run](OnlineReachabilityPreservers/SteinerUnaryHopCodeMatrixMachine.lean#L507)
· [Linear native transition polynomial](OnlineReachabilityPreservers/SteinerUnaryHopCodeMatrixMachine.lean#L550)
· [Graph transfer-code correspondence](OnlineReachabilityPreservers/SteinerUnaryHopCodeMatrixMachine.lean#L564).

The raw unary graph transducer reads framed rows whose endpoints
are below the supplied vertex count. It saves the count, computes
the adjacency bits in source-then-target order, and decodes the exact
transfer matrix on the live flag stack. The output retains the vertex
count, includes isolated vertices, and interprets repeated input arcs
as one arc. If \(X\) is the input length and \(C=X^3+X^2+X\), the
transition bound is \(5C^2+14C+2X^3+12X^2+19X+22\).
[Native graph-to-code computation](OnlineReachabilityPreservers/SteinerUnaryGraphHopCodesMachine.lean#L89)
· [Unary graph input](OnlineReachabilityPreservers/SteinerUnaryGraphHopCodesMachine.lean#L331)
· [Exact transfer frame](OnlineReachabilityPreservers/SteinerUnaryGraphHopCodesMachine.lean#L335)
· [Exact composite run](OnlineReachabilityPreservers/SteinerUnaryGraphHopCodesMachine.lean#L362)
· [Native transition polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphHopCodesMachine.lean#L424).

The target initializer reads the target index and the vertex count.
It prepends the round count, the common sentinel \(n+1\), and a prior
column with zero at the target and the sentinel elsewhere. It leaves
the supplied matrix suffix on the input stack. Its exact output feeds
the repeated hop machine on that same live stack. The composed run
returns every source’s exact distance to the supplied target in native
polynomial time from the transfer-code matrix.
[Native target initializer](OnlineReachabilityPreservers/SteinerUnaryHopTargetFrameMachine.lean#L70)
· [Exact initialized frame](OnlineReachabilityPreservers/SteinerUnaryHopTargetFrameMachine.lean#L428)
· [Output size](OnlineReachabilityPreservers/SteinerUnaryHopTargetFrameMachine.lean#L500)
· [Exact initial column](OnlineReachabilityPreservers/SteinerUnaryHopTargetFrameMachine.lean#L528)
· [Exact repeated-round input](OnlineReachabilityPreservers/SteinerUnaryHopTargetFrameMachine.lean#L554)
· [Native fixed-target machine](OnlineReachabilityPreservers/SteinerUnaryHopTargetMachine.lean#L65)
· [Compact target request](OnlineReachabilityPreservers/SteinerUnaryHopTargetMachine.lean#L151)
· [Uniform transition bound](OnlineReachabilityPreservers/SteinerUnaryHopTargetMachine.lean#L162)
· [Exact fixed-target run](OnlineReachabilityPreservers/SteinerUnaryHopTargetMachine.lean#L167)
· [Native transition polynomial](OnlineReachabilityPreservers/SteinerUnaryHopTargetMachine.lean#L206).

The full-table machine keeps one framed transfer-code matrix and
runs the initialized solver for each target in ascending order. It
emits the vertex count and one row per target with source-ordered
fields, including the sentinel for unreachable sources. Zero vertices
produce the count prefix and no rows. The output fits a cubic bound
in the supplied code-frame length, and the actual run has a uniform
transition polynomial.
[Native all-target machine](OnlineReachabilityPreservers/SteinerUnaryHopTableMachine.lean#L99)
· [Supplied matrix input](OnlineReachabilityPreservers/SteinerUnaryHopTableMachine.lean#L408)
· [Exact table layout](OnlineReachabilityPreservers/SteinerUnaryHopTableMachine.lean#L418)
· [Output size bound](OnlineReachabilityPreservers/SteinerUnaryHopTableMachine.lean#L657)
· [Exact native table](OnlineReachabilityPreservers/SteinerUnaryHopTableMachine.lean#L684)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryHopTableMachine.lean#L713).

The complete graph-to-table machine passes the transfer-code frame
directly to the all-target computation on the same stack. It computes
all exact hop distances from the original framed unary arc list, with
endpoints below the supplied vertex count. The table keeps the count,
lists targets in ascending
order, and lists sources in ascending order within each row. The
composition is polynomial in the supplied unary graph length.
[Native graph-to-table machine](OnlineReachabilityPreservers/SteinerUnaryGraphHopTableMachine.lean#L66)
· [Intermediate code-frame size](OnlineReachabilityPreservers/SteinerUnaryGraphHopTableMachine.lean#L156)
· [Uniform transition bound](OnlineReachabilityPreservers/SteinerUnaryGraphHopTableMachine.lean#L173)
· [Exact graph-to-table run](OnlineReachabilityPreservers/SteinerUnaryGraphHopTableMachine.lean#L179)
· [Native transition polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphHopTableMachine.lean#L211).

The reversal machine swaps the two unary endpoint fields in each row.
It retains the vertex count, row order and multiplicity, takes at most
\(3X+2\) native transitions and preserves encoded length \(X\). The
reversed list describes the reverse arc set. Its hop table transposes
the original table, including entries at the unreachable sentinel.
[Native rowwise reversal](OnlineReachabilityPreservers/SteinerUnaryReverseGraphMachine.lean#L51)
· [Length preservation](OnlineReachabilityPreservers/SteinerUnaryReverseGraphMachine.lean#L280)
· [Exact reversal run](OnlineReachabilityPreservers/SteinerUnaryReverseGraphMachine.lean#L300)
· [Native transition polynomial](OnlineReachabilityPreservers/SteinerUnaryReverseGraphMachine.lean#L327)
· [Reversed input for the graph machine](OnlineReachabilityPreservers/SteinerUnaryReverseGraphMachine.lean#L339)
· [Exact reverse arc set](OnlineReachabilityPreservers/SteinerUnaryReverseGraphMachine.lean#L346)
· [Hop convention on unreachable pairs](OnlineReachabilityPreservers/SteinerHeightForest.lean#L294)
· [Exact hop reversal](OnlineReachabilityPreservers/SteinerHeightForest.lean#L309).

From one framed unary graph with endpoints below the supplied count,
the forest adapter computes the hop tables of the graph and its
reverse. At fixed height it builds both exact distance orders and
passes the paired distance frame to the proposal-width machine on the
same stack. The complete native run returns the exact proposal width used
by the forest seed decoder and has a polynomial transition bound.
[Two-orientation graph adapter](OnlineReachabilityPreservers/SteinerUnaryGraphForestFramesMachine.lean#L106)
· [Exact forest input](OnlineReachabilityPreservers/SteinerUnaryGraphForestFramesMachine.lean#L467)
· [Forest frame size](OnlineReachabilityPreservers/SteinerUnaryGraphForestFramesMachine.lean#L494)
· [Exact two-orientation run](OnlineReachabilityPreservers/SteinerUnaryGraphForestFramesMachine.lean#L525)
· [Framing transition polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphForestFramesMachine.lean#L593)
· [Composed native width machine](OnlineReachabilityPreservers/SteinerUnaryGraphForestProposalWidthMachine.lean#L69)
· [Exact forest proposal width from graph rows](OnlineReachabilityPreservers/SteinerUnaryGraphForestProposalWidthMachine.lean#L160)
· [Composed transition polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphForestProposalWidthMachine.lean#L197).

The native unary quotient machine computes the natural floor quotient,
with zero output when the divisor is zero. For a framed input of
length \(X\), it takes at most \(6X+8\) transitions and clears its work
stacks. This supplies division for the hub-draw count in the seed
budget. [Native quotient machine](OnlineReachabilityPreservers/SteinerUnaryQuotientMachine.lean#L62)
· [Unary divisor and numerator encoding](OnlineReachabilityPreservers/SteinerUnaryQuotientMachine.lean#L319)
· [Exact quotient run](OnlineReachabilityPreservers/SteinerUnaryQuotientMachine.lean#L341)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryQuotientMachine.lean#L385).

The native unary power machine copies the archived base into the
product machine once per exponent tally. It returns exactly \(n^e\)
for unary input \((e,n)\), including one tally at exponent zero. For
every fixed exponent, Lean certifies a polynomial in the framed input
length. Cubing the vertex count and comparing candidate fifth powers
are ingredients in the thin-route threshold. [Native power machine](OnlineReachabilityPreservers/SteinerUnaryPowerMachine.lean#L80)
· [Unary exponent and base encoding](OnlineReachabilityPreservers/SteinerUnaryPowerMachine.lean#L454)
· [Exact power run](OnlineReachabilityPreservers/SteinerUnaryPowerMachine.lean#L527)
· [Fixed-exponent transition polynomial](OnlineReachabilityPreservers/SteinerUnaryPowerMachine.lean#L543)
· [Evaluation at a length cap](OnlineReachabilityPreservers/SteinerUnaryPowerMachine.lean#L557)
· [Monotonicity in the input length](OnlineReachabilityPreservers/SteinerUnaryPowerMachine.lean#L563).

The native bounded fifth-root machine tests candidates in descending
order using exact fifth powers. It restores the unary limit after a
failed test and returns the greatest candidate at or below the supplied
cap whose fifth power is within that limit. The run clears its work
stacks, with a uniform polynomial in the framed input length.
[Bounded root machine](OnlineReachabilityPreservers/SteinerUnaryFifthRootMachine.lean#L73)
· [Unary limit and cap encoding](OnlineReachabilityPreservers/SteinerUnaryFifthRootMachine.lean#L552)
· [Exact bounded fifth-root run](OnlineReachabilityPreservers/SteinerUnaryFifthRootMachine.lean#L577)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryFifthRootMachine.lean#L602)
· [Transition polynomial evaluation](OnlineReachabilityPreservers/SteinerUnaryFifthRootMachine.lean#L617).

The thin-threshold machine archives the unary vertex count, computes
its cube, and supplies the cube and original count directly to the
bounded fifth-root machine. It returns exactly the threshold in the
source algorithm, with at most \(n\) output tallies and a native
transition polynomial in the vertex count.
[Native thin-threshold machine](OnlineReachabilityPreservers/SteinerUnaryThinThresholdMachine.lean#L86)
· [Exact thin-threshold run](OnlineReachabilityPreservers/SteinerUnaryThinThresholdMachine.lean#L405)
· [Transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinThresholdMachine.lean#L427)
· [Output tally bound](OnlineReachabilityPreservers/SteinerUnaryThinThresholdMachine.lean#L442)
· [Transition evaluation](OnlineReachabilityPreservers/SteinerUnaryThinThresholdMachine.lean#L449).

The same archived-base loop counts histories at fixed height. It starts
with the empty history and adds one tally after each multiplication by
the vertex count, giving exactly \(1+n+\cdots+n^h\). The output has at
most \((n+1)^h\) tallies. Lean checks the exact native run and the
transition polynomial with height held fixed.
[Native history-count machine](OnlineReachabilityPreservers/SteinerUnaryPowerMachine.lean#L83)
· [Exact history count](OnlineReachabilityPreservers/SteinerUnaryPowerMachine.lean#L535)
· [Fixed-height transition polynomial](OnlineReachabilityPreservers/SteinerUnaryPowerMachine.lean#L569)
· [Output tally bound](OnlineReachabilityPreservers/SteinerUnaryPowerMachine.lean#L583)
· [Transition evaluation](OnlineReachabilityPreservers/SteinerUnaryPowerMachine.lean#L588).

With the vertex count \(n\), logarithm bound \(l\), and thin threshold
\(r\) supplied in unary, the hub-count machine forms \(4ln\), divides
by \(r+1\), and adds one draw. The empty vertex set has zero draws.
For \(l=\log_2(n)+1\), the result equals the formalization's integer
hub-draw count. The transition certificate is quadratic in the
prepared framed length.
[Native hub arithmetic](OnlineReachabilityPreservers/SteinerUnaryHubCountMachine.lean#L98)
· [Operand framing](OnlineReachabilityPreservers/SteinerUnaryHubCountMachine.lean#L507)
· [Source hub formula](OnlineReachabilityPreservers/SteinerUnaryHubCountMachine.lean#L520)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryHubCountMachine.lean#L544)
· [Quadratic transition polynomial](OnlineReachabilityPreservers/SteinerUnaryHubCountMachine.lean#L605)
· [Transition evaluation](OnlineReachabilityPreservers/SteinerUnaryHubCountMachine.lean#L620).

The vertex-count machine archives the one unary count while the
threshold and bit-width machines run. It then assembles their outputs
with the original count for the hub arithmetic. The result is exactly
\(\texttt{steinerHubDraws}\;n\;(\texttt{steinerThinThreshold}\;n)\),
including zero draws when the count is zero. The complete run has a
native transition polynomial in \(n\).
[Vertex-count hub machine](OnlineReachabilityPreservers/SteinerUnaryVertexHubCountMachine.lean#L111)
· [Exact integer output](OnlineReachabilityPreservers/SteinerUnaryVertexHubCountMachine.lean#L509)
· [Exact composed native run](OnlineReachabilityPreservers/SteinerUnaryVertexHubCountMachine.lean#L531)
· [Transition polynomial](OnlineReachabilityPreservers/SteinerUnaryVertexHubCountMachine.lean#L577)
· [Transition evaluation](OnlineReachabilityPreservers/SteinerUnaryVertexHubCountMachine.lean#L592).

The unary factor machine starts with one and multiplies by each
supplied factor. It has a native transition polynomial for every
fixed number of factors. Five prepared operands give the exact early
seed coordinate count for the supplied width, including zero coordinates
at zero vertices.
[Native factor product](OnlineReachabilityPreservers/SteinerUnaryFactorProductMachine.lean#L65)
· [Exact native fold](OnlineReachabilityPreservers/SteinerUnaryFactorProductMachine.lean#L397)
· [Fixed-arity polynomial](OnlineReachabilityPreservers/SteinerUnaryFactorProductMachine.lean#L420)
· [Five prepared operands](OnlineReachabilityPreservers/SteinerUnaryFactorProductMachine.lean#L442)
· [Early coordinate formula](OnlineReachabilityPreservers/SteinerUnaryFactorProductMachine.lean#L446)
· [Exact native early coordinate count](OnlineReachabilityPreservers/SteinerUnaryFactorProductMachine.lean#L460).

The early-coordinate machine takes the unary vertex count and a supplied
proposal width. It computes the bit length and bounded history count,
then assembles both with the original dimensions and fixed-height trial
factor for the native product. It returns the exact early seed coordinate
count at that width. The output tally and transition count both have
polynomial bounds for every fixed height.
[Native early-coordinate machine](OnlineReachabilityPreservers/SteinerUnaryEarlyCoordinateMachine.lean#L124)
· [Source-level count](OnlineReachabilityPreservers/SteinerUnaryEarlyCoordinateMachine.lean#L628)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryEarlyCoordinateMachine.lean#L656)
· [Fixed-height transition polynomial](OnlineReachabilityPreservers/SteinerUnaryEarlyCoordinateMachine.lean#L722)
· [Output tally bound](OnlineReachabilityPreservers/SteinerUnaryEarlyCoordinateMachine.lean#L738)
· [Transition evaluation](OnlineReachabilityPreservers/SteinerUnaryEarlyCoordinateMachine.lean#L756).

The prepared-budget machine accepts six supplied decoder dimensions.
It duplicates the arc count and doubles both index widths to form the
scaled product request. That frame has at most twice the input length.
The native run returns the exact fair-bit budget when the dimensions
are those of the source decoder at the graph's correct proposal width.
[Prepared-budget machine](OnlineReachabilityPreservers/SteinerUnaryPreparedSeedBudgetMachine.lean#L94)
· [Six-field encoding](OnlineReachabilityPreservers/SteinerUnaryPreparedSeedBudgetMachine.lean#L131)
· [Scaled frame size](OnlineReachabilityPreservers/SteinerUnaryPreparedSeedBudgetMachine.lean#L318)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryPreparedSeedBudgetMachine.lean#L438)
· [Transition polynomial](OnlineReachabilityPreservers/SteinerUnaryPreparedSeedBudgetMachine.lean#L459)
· [Exact decoder budget](OnlineReachabilityPreservers/SteinerUnaryPreparedSeedBudgetMachine.lean#L473)
· [Transition evaluation](OnlineReachabilityPreservers/SteinerUnaryPreparedSeedBudgetMachine.lean#L488).

The count-based budget machine accepts the vertex and arc counts, the
supplied proposal width, and the prepared early coordinate and hub-draw
counts. It keeps those three fields intact while it computes both index
widths. The assembled input then runs on the prepared-budget machine,
yielding the exact source budget under the decoder's width and count
identities.
[Count-based budget machine](OnlineReachabilityPreservers/SteinerUnaryCountSeedBudgetMachine.lean#L116)
· [Five-field encoding](OnlineReachabilityPreservers/SteinerUnaryCountSeedBudgetMachine.lean#L152)
· [Prepared frame size](OnlineReachabilityPreservers/SteinerUnaryCountSeedBudgetMachine.lean#L535)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryCountSeedBudgetMachine.lean#L561)
· [Transition polynomial](OnlineReachabilityPreservers/SteinerUnaryCountSeedBudgetMachine.lean#L623)
· [Exact decoder budget](OnlineReachabilityPreservers/SteinerUnaryCountSeedBudgetMachine.lean#L653)
· [Transition evaluation](OnlineReachabilityPreservers/SteinerUnaryCountSeedBudgetMachine.lean#L670).

The dimension-based budget machine takes only the unary vertex count,
arc count and supplied proposal width. It computes both the early
coordinate count and the hub-draw count natively, derives the index
widths, and evaluates the budget. For the actual graph counts and
proposal width, the result is exactly its fair-bit budget. Lean proves
a polynomial transition bound for each fixed height.
[Dimension-based budget machine](OnlineReachabilityPreservers/SteinerUnaryDimensionSeedBudgetMachine.lean#L126)
· [Three-field encoding](OnlineReachabilityPreservers/SteinerUnaryDimensionSeedBudgetMachine.lean#L161)
· [Prepared frame bound](OnlineReachabilityPreservers/SteinerUnaryDimensionSeedBudgetMachine.lean#L685)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryDimensionSeedBudgetMachine.lean#L731)
· [Fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryDimensionSeedBudgetMachine.lean#L818)
· [Exact graph budget](OnlineReachabilityPreservers/SteinerUnaryDimensionSeedBudgetMachine.lean#L852)
· [Transition evaluation](OnlineReachabilityPreservers/SteinerUnaryDimensionSeedBudgetMachine.lean#L861).

The graph-to-budget machine accepts the original framed unary graph
rows with in-range vertex labels. It keeps the vertex count and runs
the exact forest proposal-width and
arc-count machines on separate copies of the rows. The latter counts
the distinct arc set, including loops. It assembles the three dimensions
on the live tape and returns exactly the fair-bit budget for that arc
set. Lean bounds both transitions and budget magnitude polynomially
in the original framed length at each fixed height.
[Native graph-to-budget machine](OnlineReachabilityPreservers/SteinerUnaryGraphSeedBudgetMachine.lean#L127)
· [Exact budget tally](OnlineReachabilityPreservers/SteinerUnaryGraphSeedBudgetMachine.lean#L161)
· [Three-field length bound](OnlineReachabilityPreservers/SteinerUnaryGraphSeedBudgetMachine.lean#L656)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryGraphSeedBudgetMachine.lean#L678)
· [Fixed-height transition polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphSeedBudgetMachine.lean#L720)
· [Bit-budget magnitude](OnlineReachabilityPreservers/SteinerUnaryGraphSeedBudgetMachine.lean#L762)
· [Value polynomial evaluation](OnlineReachabilityPreservers/SteinerUnaryGraphSeedBudgetMachine.lean#L786).

The graph-to-tape machine accepts the original framed unary graph
with in-range vertex labels and a finite bit tape. It computes the
exact graph-dependent budget, then uses it to split the supplied bits.
On success it returns the seed prefix followed by a separator and the
untouched suffix in order. On exhaustion it returns the empty word.
The fixed-height transition polynomial uses the combined input
length, including the entire supplied tape.
[Native graph-to-tape machine](OnlineReachabilityPreservers/SteinerUnaryGraphSeedTapeMachine.lean#L101)
· [Graph-and-tape encoding](OnlineReachabilityPreservers/SteinerUnaryGraphSeedTapeMachine.lean#L113)
· [Exact source sampler output](OnlineReachabilityPreservers/SteinerUnaryGraphSeedTapeMachine.lean#L117)
· [Prefix and trailing bits](OnlineReachabilityPreservers/SteinerUnaryGraphSeedTapeMachine.lean#L123)
· [Exhaustion](OnlineReachabilityPreservers/SteinerUnaryGraphSeedTapeMachine.lean#L132)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryGraphSeedTapeMachine.lean#L455)
· [Fixed-height transition polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphSeedTapeMachine.lean#L507)
· [Polynomial evaluation](OnlineReachabilityPreservers/SteinerUnaryGraphSeedTapeMachine.lean#L539).

The fixed-width seed-word machine takes a prepared word count and
proposal width with the finite tape. It reads the decoder's big-endian
words in order and preserves each word's exact width, including leading
zeros. It returns the delimited rows and the unread suffix, or clears
the tapes on exhaustion. A width of zero yields the requested number
of empty word rows. The native polynomial is in the complete framed
length.
[Fixed-width word reader](OnlineReachabilityPreservers/SteinerFixedSeedWordsMachine.lean#L11)
· [Native seed-word machine](OnlineReachabilityPreservers/SteinerFixedSeedWordsMachine.lean#L76)
· [Count and width frame](OnlineReachabilityPreservers/SteinerFixedSeedWordsMachine.lean#L88)
· [Exact numeric words](OnlineReachabilityPreservers/SteinerFixedSeedWordsMachine.lean#L404)
· [Exact exhaustion condition](OnlineReachabilityPreservers/SteinerFixedSeedWordsMachine.lean#L414)
· [Native run](OnlineReachabilityPreservers/SteinerFixedSeedWordsMachine.lean#L483)
· [Transition polynomial](OnlineReachabilityPreservers/SteinerFixedSeedWordsMachine.lean#L502).

The rejection sampler reads one hub or arc index from the finite
tape. A positive range of size `N` is supplied by the fixed-width
big-endian upper limit `N - 1` of width `(N - 1).size`. It compares successive complete
proposals against that limit, accepting equality. Its output is the
first accepted word, the exact number of rejected proposals, and the
unread bits. A singleton accepts its empty word without consuming bits.
An empty range or exhausted tape yields the empty output. The native
bound is seven transitions per framed input symbol.
[Native rejection sampler](OnlineReachabilityPreservers/SteinerSeedRejectionMachine.lean#L126)
· [Prepared range and bit tape](OnlineReachabilityPreservers/SteinerSeedRejectionMachine.lean#L139)
· [Exact source decoder output](OnlineReachabilityPreservers/SteinerSeedRejectionMachine.lean#L153)
· [Native run](OnlineReachabilityPreservers/SteinerSeedRejectionMachine.lean#L623)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerSeedRejectionMachine.lean#L650).

The unary-range sampler computes the upper-limit word directly from
the unary population. For a positive population it removes one tally,
repeatedly halves the rest, and prepends each parity bit to obtain the
exact big-endian limit of width `(N - 1).size`. It passes that frame
and the untouched tape to the rejection sampler. The native run
refines the same source index reader in at most eleven transitions
per original framed symbol.
[Canonical binary word](OnlineReachabilityPreservers/SteinerUnarySeedRejectionMachine.lean#L42)
· [Native sampler from unary population](OnlineReachabilityPreservers/SteinerUnarySeedRejectionMachine.lean#L129)
· [Unary population and tape](OnlineReachabilityPreservers/SteinerUnarySeedRejectionMachine.lean#L141)
· [Exact prepared range frame](OnlineReachabilityPreservers/SteinerUnarySeedRejectionMachine.lean#L279)
· [Native run](OnlineReachabilityPreservers/SteinerUnarySeedRejectionMachine.lean#L373)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnarySeedRejectionMachine.lean#L391).

The index-batch machine reads a supplied number of hub or arc
indices from a common unary population. It preserves that population
across the native draws and returns the rows in order, including each
accepted word and its rejection count. A successful run leaves the
untouched tape behind the batch delimiter. Exhaustion at any draw
clears the batch, including previously completed rows. The quadratic
transition polynomial is in the complete framed size.
[Repeated source index reads](OnlineReachabilityPreservers/SteinerSeedIndexBatchMachine.lean#L11)
· [Native index batch](OnlineReachabilityPreservers/SteinerSeedIndexBatchMachine.lean#L93)
· [Population and draw-count frame](OnlineReachabilityPreservers/SteinerSeedIndexBatchMachine.lean#L105)
· [Index and rejection row](OnlineReachabilityPreservers/SteinerSeedIndexBatchMachine.lean#L116)
· [Exact batch size and suffix bound](OnlineReachabilityPreservers/SteinerSeedIndexBatchMachine.lean#L508)
· [Native batch run](OnlineReachabilityPreservers/SteinerSeedIndexBatchMachine.lean#L595)
· [Quadratic transition polynomial](OnlineReachabilityPreservers/SteinerSeedIndexBatchMachine.lean#L622).

Composing the source functions for the word, hub and arc readers gives
the same three ordered fields as the source seed decoder. The correspondence
preserves each rejection count and the unread suffix on success, and
it represents exhaustion by the same empty option. The proof works
for every coordinate, vertex and arc indexing equivalence and also
covers the metered cursor implementation.
[Ordered source fields](OnlineReachabilityPreservers/SteinerBitSeed.lean#L1211)
· [Original decoder correspondence](OnlineReachabilityPreservers/SteinerBitSeed.lean#L1234)
· [Cursor decoder correspondence](OnlineReachabilityPreservers/SteinerBitSeed.lean#L1262)
· [Metered decoder correspondence](OnlineReachabilityPreservers/SteinerBitSeed.lean#L1281)
· [Three machine readers](OnlineReachabilityPreservers/SteinerSeedFieldBridge.lean#L26).

One native decoder now runs the early, hub and arc readers on the
same finite tape. It takes the prepared counts and width, archives the
two later input frames and passes the unread bits from one reader to
the next. On success it returns all three ordered fields, including
the exact rejection counts and unread suffix. Exhaustion at any stage
clears the work tapes. The combined transition polynomial is in the
prepared frame length, and the output agrees with the source decoder
at the graph's actual dimensions.
[Prepared decoder dimensions](OnlineReachabilityPreservers/SteinerPreparedSeedDecoderMachine.lean#L11)
· [Prepared native decoder](OnlineReachabilityPreservers/SteinerPreparedSeedDecoderMachine.lean#L133)
· [Three-stage input frame](OnlineReachabilityPreservers/SteinerPreparedSeedDecoderMachine.lean#L152)
· [Ordered output fields](OnlineReachabilityPreservers/SteinerPreparedSeedDecoderMachine.lean#L165)
· [Combined native run](OnlineReachabilityPreservers/SteinerPreparedSeedDecoderMachine.lean#L772)
· [Quadratic transition polynomial](OnlineReachabilityPreservers/SteinerPreparedSeedDecoderMachine.lean#L930)
· [Exact source decoder output](OnlineReachabilityPreservers/SteinerPreparedSeedDecoderMachine.lean#L942).

The graph preparation can also return its three exact dimensions.
From the original framed unary rows it derives the vertex count,
the distinct arc count, and the proposal width from the two
orientation tables. It uses the verified graph-to-budget preparation
and halts when its three-field input is ready. The output size and
the native transition count are polynomial in the complete framed
graph length at fixed height.
[Native graph-to-dimensions machine](OnlineReachabilityPreservers/SteinerUnaryGraphSeedBudgetMachine.lean#L805)
· [Exact three-field frame](OnlineReachabilityPreservers/SteinerUnaryGraphSeedBudgetMachine.lean#L817)
· [Framed output length](OnlineReachabilityPreservers/SteinerUnaryGraphSeedBudgetMachine.lean#L994)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryGraphSeedBudgetMachine.lean#L1002)
· [Fixed-height transition polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphSeedBudgetMachine.lean#L1026)
· [Polynomial evaluation](OnlineReachabilityPreservers/SteinerUnaryGraphSeedBudgetMachine.lean#L1043).

The dimension preparation can also return the five decoder fields.
From the supplied vertex count, arc count and proposal width it
computes the exact early-coordinate count and hub-draw count,
retains the three input dimensions, and halts at the existing
count-based budget frame. Lean bounds the native execution and
the frame length polynomially in the complete input length at each
fixed height.
[Native decoder-count machine](OnlineReachabilityPreservers/SteinerUnaryDimensionSeedBudgetMachine.lean#L881)
· [Exact five-field frame](OnlineReachabilityPreservers/SteinerUnaryDimensionSeedBudgetMachine.lean#L893)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryDimensionSeedBudgetMachine.lean#L1101)
· [Polynomial frame size](OnlineReachabilityPreservers/SteinerUnaryDimensionSeedBudgetMachine.lean#L1126)
· [Fixed-height transition polynomial](OnlineReachabilityPreservers/SteinerUnaryDimensionSeedBudgetMachine.lean#L1145)
· [Polynomial evaluation](OnlineReachabilityPreservers/SteinerUnaryDimensionSeedBudgetMachine.lean#L1163).

The framing machine reads the five-field count output before the
tape. It retains two copies of the arc count for the arc stage and
writes the exact hub, arc and early headers in decoder order. The
original tape remains in order behind those headers. The conversion
takes at most three transitions per framed input symbol, and the
result has at most twice as many symbols.
[Native decoder framing](OnlineReachabilityPreservers/SteinerSeedDecoderFrameMachine.lean#L67)
· [Five fields and a finite tape](OnlineReachabilityPreservers/SteinerSeedDecoderFrameMachine.lean#L79)
· [Exact count-frame handoff](OnlineReachabilityPreservers/SteinerSeedDecoderFrameMachine.lean#L374)
· [Output length bound](OnlineReachabilityPreservers/SteinerSeedDecoderFrameMachine.lean#L389)
· [Native run](OnlineReachabilityPreservers/SteinerSeedDecoderFrameMachine.lean#L412)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerSeedDecoderFrameMachine.lean#L454).

The count-frame converter returns directly to the three-stage
decoder on the same live stack. The combined machine takes the five
unary counts and the finite tape and returns the exact ordered
fields or the exhaustion word. For the actual counts and proposal
width of a graph on `Fin n`, this encodes its source seed decoder. The native
transition polynomial is in the original count-and-tape length.
[Native decoder from the five counts](OnlineReachabilityPreservers/SteinerSeedCountsDecoderMachine.lean#L64)
· [Exact decoded fields](OnlineReachabilityPreservers/SteinerSeedCountsDecoderMachine.lean#L76)
· [Full native run](OnlineReachabilityPreservers/SteinerSeedCountsDecoderMachine.lean#L208)
· [Quadratic transition polynomial](OnlineReachabilityPreservers/SteinerSeedCountsDecoderMachine.lean#L228)
· [Exact graph decoder correspondence](OnlineReachabilityPreservers/SteinerSeedCountsDecoderMachine.lean#L242)
· [Polynomial evaluation](OnlineReachabilityPreservers/SteinerSeedCountsDecoderMachine.lean#L253).

The graph decoder derives all five fields directly from the original
framed unary graph rows with in-range vertex labels. It keeps the
finite tape intact while computing the exact proposal width and counts,
then decodes that tape into the early words, hub choices and arc choices.
The source equality covers every indexing order, the exact rejection
counts, the unread suffix on success, and exhaustion. The combined
input length gives a native transition polynomial at fixed height.
[Native graph and tape decoder](OnlineReachabilityPreservers/SteinerUnaryGraphSeedDecoderMachine.lean#L127)
· [Original graph and tape frame](OnlineReachabilityPreservers/SteinerUnaryGraphSeedDecoderMachine.lean#L139)
· [Exact graph dimensions](OnlineReachabilityPreservers/SteinerUnaryGraphSeedDecoderMachine.lean#L143)
· [Five-count frame bound](OnlineReachabilityPreservers/SteinerUnaryGraphSeedDecoderMachine.lean#L513)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryGraphSeedDecoderMachine.lean#L524)
· [Fixed-height transition polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphSeedDecoderMachine.lean#L635)
· [Original source decoder equality](OnlineReachabilityPreservers/SteinerUnaryGraphSeedDecoderMachine.lean#L656)
· [Transition bound evaluation](OnlineReachabilityPreservers/SteinerUnaryGraphSeedDecoderMachine.lean#L665).

On a supplied tape of exactly the graph's fair-bit budget, success
and exhaustion both take a fixed-height transition polynomial in the
original graph frame alone. The exact metered result at cursor zero
preserves the ordered choices, rejection counts, and unread saved
bits on success, and returns the empty word on exhaustion. The combined graph and supplied tape also bound the
length of the native output.
[Prepared decoder output length](OnlineReachabilityPreservers/SteinerPreparedSeedDecoderMachine.lean#L961)
· [Graph decoder output length](OnlineReachabilityPreservers/SteinerUnaryGraphSeedDecoderMachine.lean#L682)
· [Exact-budget native run](OnlineReachabilityPreservers/SteinerUnaryGraphSeedDecoderMachine.lean#L716)
· [Graph-length transition polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphSeedDecoderMachine.lean#L734)
· [Polynomial evaluation](OnlineReachabilityPreservers/SteinerUnaryGraphSeedDecoderMachine.lean#L739)
· [Metered decoder at cursor zero](OnlineReachabilityPreservers/SteinerUnaryGraphSeedDecoderMachine.lean#L747).

The native sampler and decoder now run in one machine on the original
framed graph and finite tape. It decodes only the exact graph-budget
prefix and retains the separate external suffix. Sampling exhaustion
returns the empty word. If decoding exhausts a fully sampled prefix,
the output still carries the external suffix after its own boundary.
Successful decoding also preserves any unread bits within the saved
word. Lean proves the source equality at cursor zero and a native
transition polynomial in the full graph and tape length at fixed height.
[Native sampler and decoder](OnlineReachabilityPreservers/SteinerUnaryGraphSeedStartMachine.lean#L123)
· [Original input frame](OnlineReachabilityPreservers/SteinerUnaryGraphSeedStartMachine.lean#L135)
· [Complete-prefix result](OnlineReachabilityPreservers/SteinerUnaryGraphSeedStartMachine.lean#L146)
· [Sampling exhaustion](OnlineReachabilityPreservers/SteinerUnaryGraphSeedStartMachine.lean#L154)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryGraphSeedStartMachine.lean#L833)
· [Bound evaluation](OnlineReachabilityPreservers/SteinerUnaryGraphSeedStartMachine.lean#L859)
· [Fixed-height native polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphSeedStartMachine.lean#L867)
· [Metered source and both suffixes](OnlineReachabilityPreservers/SteinerUnaryGraphSeedStartMachine.lean#L883).

The early fair words have the same exact numerical values when read
in low-bit-first order by the existing native unary converter. This
includes zero-width words and leading zeros. The converter on a
supplied low-first frame returns the ordered unary values. For the
graph's early weights, their magnitudes are bounded by twice the
forest scale bound, polynomial at fixed height. A successful decoder
packet starts with the corresponding high-first rows and delimiter.
[Bit order and values](OnlineReachabilityPreservers/SteinerSeedWordValues.lean#L25)
· [Native conversion in order](OnlineReachabilityPreservers/SteinerSeedWordValues.lean#L65)
· [Conversion with a common cap](OnlineReachabilityPreservers/SteinerSeedWordValues.lean#L77)
· [Graph-dependent magnitude](OnlineReachabilityPreservers/SteinerSeedWordValues.lean#L97)
· [Native early-weight bound](OnlineReachabilityPreservers/SteinerSeedWordValues.lean#L110)
· [Exact high-first packet prefix](OnlineReachabilityPreservers/SteinerSeedWordValues.lean#L144).

The native converter can now read the decoder's high-first early
field directly. It reverses each word on a work stack, runs the
existing low-first converter, and replaces the early field with its
exact unary values. Later fields and both suffixes stay in order on
the live stack. The machine preserves the two distinct exhaustion
outputs. Its transition bound depends on the early frame and its
numerical values. The original graph bounds each value at fixed height.
[Native early-field replacement](OnlineReachabilityPreservers/SteinerSeedEarlyValuesMachine.lean#L88)
· [Exact unary frame](OnlineReachabilityPreservers/SteinerSeedEarlyValuesMachine.lean#L355)
· [Exact run with untouched later fields](OnlineReachabilityPreservers/SteinerSeedEarlyValuesMachine.lean#L378)
· [Sampler exhaustion](OnlineReachabilityPreservers/SteinerSeedEarlyValuesMachine.lean#L407)
· [Decoder exhaustion](OnlineReachabilityPreservers/SteinerSeedEarlyValuesMachine.lean#L418)
· [Graph-dependent transition bound](OnlineReachabilityPreservers/SteinerSeedEarlyValuesMachine.lean#L440)
· [Exact run on the decoder packet](OnlineReachabilityPreservers/SteinerSeedEarlyValuesMachine.lean#L463).

The original graph and tape now drive both startup and unary
early-field conversion on the same native stack machine. On success
the fields agree with the original decoder on the saved budget prefix
for any indexing orders, with the early values in unary and the
rest of the packet unchanged. Sampling exhaustion and decoder exhaustion retain their
separate outputs. The fixed-height transition polynomial is in the
original framed graph and tape length.
[Native graph startup with unary early choices](OnlineReachabilityPreservers/SteinerUnaryGraphSeedEarlyMachine.lean#L67)
· [Original source fields](OnlineReachabilityPreservers/SteinerUnaryGraphSeedEarlyMachine.lean#L99)
· [On a complete sample](OnlineReachabilityPreservers/SteinerUnaryGraphSeedEarlyMachine.lean#L118)
· [Sampling exhaustion](OnlineReachabilityPreservers/SteinerUnaryGraphSeedEarlyMachine.lean#L127)
· [Exact combined run](OnlineReachabilityPreservers/SteinerUnaryGraphSeedEarlyMachine.lean#L370)
· [Transition polynomial evaluation](OnlineReachabilityPreservers/SteinerUnaryGraphSeedEarlyMachine.lean#L405)
· [Fixed-height native polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphSeedEarlyMachine.lean#L413).

A native index-field converter accepts either the hub field or the arc
field. Each selected word becomes its exact unary value. The rejection
count, row order, field boundary, and every following symbol remain
intact. Lean bounds the transitions and converted field length in the
original field length and its population. The two input fields are
identified within the exact native packet after early conversion.
[Native index-field converter](OnlineReachabilityPreservers/SteinerSeedIndexValuesMachine.lean#L86)
· [Source high-first field](OnlineReachabilityPreservers/SteinerSeedIndexValuesMachine.lean#L106)
· [Exact unary field](OnlineReachabilityPreservers/SteinerSeedIndexValuesMachine.lean#L110)
· [Exact native run](OnlineReachabilityPreservers/SteinerSeedIndexValuesMachine.lean#L436)
· [Converted field length](OnlineReachabilityPreservers/SteinerSeedIndexValuesMachine.lean#L475)
· [Population and frame bound](OnlineReachabilityPreservers/SteinerSeedIndexValuesMachine.lean#L485)
· [Index fields after early conversion](OnlineReachabilityPreservers/SteinerSeedIndexValuesMachine.lean#L501).

The native packet converter now processes both index fields in order.
It keeps the already-unary early choices while the hub and arc
converters run on the same stack. All three fields end up in unary,
with the exact rejection counts, delimiters, and both suffixes. The
two exhaustion packets still pass through unchanged.
[Native full-packet converter](OnlineReachabilityPreservers/SteinerSeedAllValuesMachine.lean#L70)
· [Exact all-unary packet](OnlineReachabilityPreservers/SteinerSeedAllValuesMachine.lean#L82)
· [Transition bound by field](OnlineReachabilityPreservers/SteinerSeedAllValuesMachine.lean#L324)
· [Exact native run](OnlineReachabilityPreservers/SteinerSeedAllValuesMachine.lean#L331)
· [Sampler exhaustion](OnlineReachabilityPreservers/SteinerSeedAllValuesMachine.lean#L380)
· [Decoder exhaustion](OnlineReachabilityPreservers/SteinerSeedAllValuesMachine.lean#L390)
· [Index fields fit in the original binary decoder packet](OnlineReachabilityPreservers/SteinerSeedAllValuesMachine.lean#L401).

The original graph and supplied tape now drive all three native value
conversions in one run. At fixed height, the transition polynomial
covers the exact graph-budget sample, decoding, and writing all three
unary fields. On a complete sample the ordered numerical fields agree
with the source decoder's projections on the saved prefix for every
indexing order. Successful decoding preserves the rejection counts and
unread saved bits in order. The external tape keeps its own boundary
even when decoding exhausts the saved word.
[Native graph-to-choices machine](OnlineReachabilityPreservers/SteinerUnaryGraphSeedChoicesMachine.lean#L68)
· [Exact source answer](OnlineReachabilityPreservers/SteinerUnaryGraphSeedChoicesMachine.lean#L213)
· [Sampler exhaustion](OnlineReachabilityPreservers/SteinerUnaryGraphSeedChoicesMachine.lean#L232)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryGraphSeedChoicesMachine.lean#L375)
· [Transition bound evaluation](OnlineReachabilityPreservers/SteinerUnaryGraphSeedChoicesMachine.lean#L411)
· [Fixed-height native polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphSeedChoicesMachine.lean#L418)
· [Original decoder and separate suffix](OnlineReachabilityPreservers/SteinerUnaryGraphSeedChoicesMachine.lean#L432).

Numerical vertex and arc indices match the source's canonical lookup order.
A vertex uses its original finite label in either direction. Filtering
the native all-pairs scan by the graph's membership flags gives the
distinct arcs in lexicographic order. A position in that list is exactly
the pair given by the inverse canonical arc index, including loops.
[Canonical vertex label](OnlineReachabilityPreservers/SteinerNativeSeedIndexOrders.lean#L9)
· [Membership and order of present arcs](OnlineReachabilityPreservers/SteinerNativeSeedIndexOrders.lean#L31)
· [Exact distinct length](OnlineReachabilityPreservers/SteinerNativeSeedIndexOrders.lean#L42)
· [Canonical inverse arc index](OnlineReachabilityPreservers/SteinerNativeSeedIndexOrders.lean#L67)
· [Canonical inverse vertex label](OnlineReachabilityPreservers/SteinerNativeSeedIndexOrders.lean#L88)
· [All-pairs membership flags](OnlineReachabilityPreservers/SteinerNativeSeedIndexOrders.lean#L94).

Given the membership flags and unary candidate rows in order, the
native filter returns the indicated rows in the same order. It
reads two endpoint fields per row and preserves zero-valued
endpoints. With the actual graph's flags and all-pairs enumeration,
the result is its canonical arc list, ready for rank lookup. Lean
bounds the transitions linearly in the complete prepared frame.
[Native arc filter](OnlineReachabilityPreservers/SteinerUnaryArcMaskMachine.lean#L60)
· [Prepared flag and candidate frame](OnlineReachabilityPreservers/SteinerUnaryArcMaskMachine.lean#L74)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryArcMaskMachine.lean#L325)
· [Canonical graph output](OnlineReachabilityPreservers/SteinerUnaryArcMaskMachine.lean#L362)
· [Prepared graph-frame equality](OnlineReachabilityPreservers/SteinerUnaryArcMaskMachine.lean#L389)
· [Exact all-pairs frame length](OnlineReachabilityPreservers/SteinerUnaryArcMaskMachine.lean#L396)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryArcMaskMachine.lean#L404).

The original unary graph frame now drives membership, ordered pair
enumeration, and filtering in one native run. The output contains
one unary row per distinct arc in the source decoder's canonical
order, including loops. The transition polynomial is in the complete
original frame. The output length is at most \(2n^3\) for \(n\) vertex labels.
[Native graph-to-arc table](OnlineReachabilityPreservers/SteinerUnaryCanonicalArcMachine.lean#L122)
· [Canonical output encoding](OnlineReachabilityPreservers/SteinerUnaryCanonicalArcMachine.lean#L134)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryCanonicalArcMachine.lean#L516)
· [Uniform polynomial evaluation](OnlineReachabilityPreservers/SteinerUnaryCanonicalArcMachine.lean#L607)
· [Polynomial time from original rows](OnlineReachabilityPreservers/SteinerUnaryCanonicalArcMachine.lean#L613)
· [Inverse source rank order](OnlineReachabilityPreservers/SteinerUnaryCanonicalArcMachine.lean#L626)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryCanonicalArcMachine.lean#L644).

For any verified finite-stack run, the output length is bounded by the
input length plus the transition budget times a machine constant.
One constant bounds the number of pushes in every branch of every
program label. This lets native graph and seed stages charge the
copies of their actual output frames.
[Push bound over the finite program](OnlineReachabilityPreservers/SteinerStackOutputSize.lean#L59)
· [Output-size theorem for a verified run](OnlineReachabilityPreservers/SteinerStackOutputSize.lean#L113).

The joint native initializer retains the complete original graph frame,
including its vertex count and repeated input rows. It also returns
the canonical distinct arc table and the exact unary seed result in
their own fields. Both graph fields stay available when the supplied
tape is too short or the decoder exhausts the saved prefix. At fixed height, one transition polynomial
in the original graph and tape length includes both computations and
all copies of their actual outputs.
[Native joint initializer](OnlineReachabilityPreservers/SteinerUnaryGraphSeedInitializationMachine.lean#L104)
· [Exact output fields](OnlineReachabilityPreservers/SteinerUnaryGraphSeedInitializationMachine.lean#L119)
· [Combined transition budget](OnlineReachabilityPreservers/SteinerUnaryGraphSeedInitializationMachine.lean#L509)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryGraphSeedInitializationMachine.lean#L515)
· [Bound evaluation](OnlineReachabilityPreservers/SteinerUnaryGraphSeedInitializationMachine.lean#L597)
· [Fixed-height native polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphSeedInitializationMachine.lean#L605).

Pairing canonical arc rows with a complete set of seed records decoded in
the same arc order gives the exact threshold and rejection count for each
directed pair. The threshold projection has the same order as the
source solver's indexed cache and gives the same threshold set for
thin-demand rounding.
[Arc and seed pairing](OnlineReachabilityPreservers/SteinerCanonicalArcSeedRows.lean#L11)
· [Exact positions](OnlineReachabilityPreservers/SteinerCanonicalArcSeedRows.lean#L16)
· [One row per arc](OnlineReachabilityPreservers/SteinerCanonicalArcSeedRows.lean#L29)
· [Decoded source values and counts](OnlineReachabilityPreservers/SteinerCanonicalArcSeedRows.lean#L36)
· [Exact ordered threshold cache](OnlineReachabilityPreservers/SteinerCanonicalArcSeedRows.lean#L52)
· [Exact threshold set](OnlineReachabilityPreservers/SteinerCanonicalArcSeedRows.lean#L67).

The native pairing machine consumes a canonical arc table and the
corresponding complete unary seed field. It emits one row per directed
pair containing the two endpoints, its threshold, and its rejection
count, leaving the arc-field boundary and trailer intact. The equality
of input encodings identifies the actual graph table and seed field, and
the machine uses at most five transitions per symbol of the prepared frame.
[Native pairing machine](OnlineReachabilityPreservers/SteinerUnaryArcSeedPairMachine.lean#L57)
· [Prepared input format](OnlineReachabilityPreservers/SteinerUnaryArcSeedPairMachine.lean#L74)
· [Four output fields per arc](OnlineReachabilityPreservers/SteinerUnaryArcSeedPairMachine.lean#L81)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryArcSeedPairMachine.lean#L382)
· [Linear native polynomial](OnlineReachabilityPreservers/SteinerUnaryArcSeedPairMachine.lean#L415)
· [Canonical alignment in the native frame](OnlineReachabilityPreservers/SteinerUnaryArcSeedPairMachine.lean#L436).

The native postprocessor accepts the initializer's exact output format.
On successful decoding, it places the keyed thin seed rows after the
original graph and the early and hub fields. Both unread tape suffixes
keep their order and their own boundary. Either failure returns the
entire initializer output as supplied. The transition bound is seven
times the length of that output.
[Native postprocessor](OnlineReachabilityPreservers/SteinerUnarySeedCacheFrameMachine.lean#L114)
· [Initializer frame](OnlineReachabilityPreservers/SteinerUnarySeedCacheFrameMachine.lean#L358)
· [Exact successful output](OnlineReachabilityPreservers/SteinerUnarySeedCacheFrameMachine.lean#L364)
· [Frame equals the previous stage's output](OnlineReachabilityPreservers/SteinerUnarySeedCacheFrameMachine.lean#L374)
· [Native success run](OnlineReachabilityPreservers/SteinerUnarySeedCacheFrameMachine.lean#L422)
· [Native run on either shortage](OnlineReachabilityPreservers/SteinerUnarySeedCacheFrameMachine.lean#L489).

One native machine now starts the exact keyed cache from the original
unary graph frame and supplied finite tape. It computes the source fair-bit
budget, decodes the saved word in the canonical rank orders and assembles
its arc records on the same stack. The output also includes the original
graph and preserves the separate tape suffixes and the two shortage
formats. At fixed height the transition polynomial covers both stages
and their actual intermediate output length.
[Combined native machine](OnlineReachabilityPreservers/SteinerUnaryGraphSeedCacheMachine.lean#L67)
· [Successful source encoding](OnlineReachabilityPreservers/SteinerUnaryGraphSeedCacheMachine.lean#L97)
· [Source decoder on the saved prefix](OnlineReachabilityPreservers/SteinerUnaryGraphSeedCacheMachine.lean#L118)
· [Short supplied tape](OnlineReachabilityPreservers/SteinerUnaryGraphSeedCacheMachine.lean#L131)
· [Exact postprocessor input from the initializer](OnlineReachabilityPreservers/SteinerUnaryGraphSeedCacheMachine.lean#L166)
· [Native run from graph and tape](OnlineReachabilityPreservers/SteinerUnaryGraphSeedCacheMachine.lean#L302)
· [Fixed-height native polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphSeedCacheMachine.lean#L335).

A single exact hop column suffices to reconstruct a shortest path.
At each step, the first outgoing arc whose destination decreases the
remaining distance by one is the first accepted arc in the corresponding
reverse-search layer. This holds in every supplied arc order. The
reconstruction returns a simple shortest path on reachable pairs, the
empty path on the diagonal, and failure at the unreachable sentinel.
The column obtained after \(n\) synchronous relaxation rounds on \(n\)
vertices is exact for this reconstruction.
[First decreasing arc](OnlineReachabilityPreservers/SteinerHopColumnPaths.lean#L11)
· [Same first arc as the reverse-search layer](OnlineReachabilityPreservers/SteinerHopColumnPaths.lean#L18)
· [Ordered reconstruction](OnlineReachabilityPreservers/SteinerHopColumnPaths.lean#L43)
· [Shortest simple path and unreachable cases](OnlineReachabilityPreservers/SteinerHopColumnPaths.lean#L115)
· [Relaxation-column correspondence](OnlineReachabilityPreservers/SteinerHopColumnPaths.lean#L139).

The native table lookup counts target rows and source fields on the
original unary hop table format. It returns the exact unary entry,
including zero and the unreachable sentinel. An absent row or field
returns the empty word. All work tapes clear, and the native transition
bound for a frame of length \(X\) is \(2X+4\).
[Native table lookup](OnlineReachabilityPreservers/SteinerUnaryHopLookupMachine.lean#L83)
· [Result encoding](OnlineReachabilityPreservers/SteinerUnaryHopLookupMachine.lean#L448)
· [Prepared table and query frame](OnlineReachabilityPreservers/SteinerUnaryHopLookupMachine.lean#L542)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryHopLookupMachine.lean#L565)
· [Lookup on the exact graph table](OnlineReachabilityPreservers/SteinerUnaryHopLookupMachine.lean#L595)
· [Transition polynomial](OnlineReachabilityPreservers/SteinerUnaryHopLookupMachine.lean#L618).

The graph-and-query machine starts from the original graph frame and a
typed source and target. It saves the unary query while computing the
full exact hop table. The query is prepended to the table on its output
stack, where the native lookup reads the requested field. The graph
frame, the query, the table computation, and the actual intermediate
lengths all enter the transition bound. The output agrees with the
source hop function on every directed pair, including its unreachable
value.
[Combined graph-and-query machine](OnlineReachabilityPreservers/SteinerUnaryGraphHopLookupMachine.lean#L91)
· [Original graph and query encoding](OnlineReachabilityPreservers/SteinerUnaryGraphHopLookupMachine.lean#L346)
· [Uniform native run](OnlineReachabilityPreservers/SteinerUnaryGraphHopLookupMachine.lean#L376)
· [Transition polynomial from the original frame](OnlineReachabilityPreservers/SteinerUnaryGraphHopLookupMachine.lean#L440).

The native next-step search takes arc rows carrying their destination
hop values. It scans the supplied order until the source and remaining
distance agree, returns the matching destination in unary, and clears
the work tapes. No matching row returns an empty word. The exact graph
certificate uses the same ordered choice as the source path recursion.
The native transition bound is four times the supplied frame length.
[Native next-step search](OnlineReachabilityPreservers/SteinerUnaryDecreasingArcMachine.lean#L95)
· [Prepared query and row format](OnlineReachabilityPreservers/SteinerUnaryDecreasingArcMachine.lean#L161)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryDecreasingArcMachine.lean#L626)
· [Exact source choice](OnlineReachabilityPreservers/SteinerUnaryDecreasingArcMachine.lean#L655)
· [Native run with graph distances](OnlineReachabilityPreservers/SteinerUnaryDecreasingArcMachine.lean#L675)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryDecreasingArcMachine.lean#L685).

One native scoring run takes the original graph, a typed target, and
one typed pair of arc endpoints. It copies the destination into the
exact native graph query and archives both endpoints. It returns those
endpoints with the exact destination-to-target hop value, including the
unreachable value, and zero in the final row field. This gives the same
scored record format as the next-step search. Its transition bound adds
at most \(3X+5\) archive steps to the graph lookup budget at input length
\(X\).
[Native scoring machine](OnlineReachabilityPreservers/SteinerUnaryGraphArcScoreMachine.lean#L122)
· [Original graph and three fields](OnlineReachabilityPreservers/SteinerUnaryGraphArcScoreMachine.lean#L153)
· [Exact output fields](OnlineReachabilityPreservers/SteinerUnaryGraphArcScoreMachine.lean#L482)
· [Bound on the combined run](OnlineReachabilityPreservers/SteinerUnaryGraphArcScoreMachine.lean#L501)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryGraphArcScoreMachine.lean#L505)
· [Original-frame transition polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphArcScoreMachine.lean#L586).

The native table builder runs the scored-row computation on each raw
arc in turn. A cursor walks the supplied order, and the graph and target
archives supply each exact query. The output preserves repeated rows
and contains one exact destination hop count per occurrence. A graph
with no arcs returns the empty table. The transition polynomial covers
all queries and record copies using only the original graph and unary
target frame length.
[Native scored table builder](OnlineReachabilityPreservers/SteinerUnaryGraphArcScoresMachine.lean#L159)
· [Original graph and target frame](OnlineReachabilityPreservers/SteinerUnaryGraphArcScoresMachine.lean#L224)
· [Exact ordered output](OnlineReachabilityPreservers/SteinerUnaryGraphArcScoresMachine.lean#L229)
· [Bound on the full run](OnlineReachabilityPreservers/SteinerUnaryGraphArcScoresMachine.lean#L781)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryGraphArcScoresMachine.lean#L784)
· [Whole-table transition polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphArcScoresMachine.lean#L824).

The native path loop accepts the original-order scored arc table, the
source, and the exact source-to-target hop count. Each iteration
decrements the count, restores the same table, and takes the first row
with the current source and the new count. The route agrees with the
shortest-path reconstruction from the exact target column. A success
marker distinguishes the empty diagonal path from the unreachable
answer. The quadratic transition bound covers the table copies,
selections, and output writes in the prepared input length.
[First matching destination](OnlineReachabilityPreservers/SteinerUnaryScoredPathMachine.lean#L27)
· [Exact step correspondence](OnlineReachabilityPreservers/SteinerUnaryScoredPathMachine.lean#L37)
· [Path source function](OnlineReachabilityPreservers/SteinerUnaryScoredPathMachine.lean#L47)
· [Exact graph path correspondence](OnlineReachabilityPreservers/SteinerUnaryScoredPathMachine.lean#L105)
· [Success and failure words](OnlineReachabilityPreservers/SteinerUnaryScoredPathMachine.lean#L120)
· [Native route loop](OnlineReachabilityPreservers/SteinerUnaryScoredPathMachine.lean#L251)
· [Input field order](OnlineReachabilityPreservers/SteinerUnaryScoredPathMachine.lean#L271)
· [Transition bound](OnlineReachabilityPreservers/SteinerUnaryScoredPathMachine.lean#L849)
· [Prepared-frame run](OnlineReachabilityPreservers/SteinerUnaryScoredPathMachine.lean#L857)
· [Run with exact graph scores](OnlineReachabilityPreservers/SteinerUnaryScoredPathMachine.lean#L882)
· [Quadratic transition polynomial](OnlineReachabilityPreservers/SteinerUnaryScoredPathMachine.lean#L894).

The raw graph and a typed demand now drive the complete native
shortest-path routine. It archives the original source and the graph
with its target. The exact distance lookup and the arc scorer then act
on frames from the same original list, and their outputs feed the path
loop in its original order. The empty output certifies
unreachability. A successful output encodes a simple shortest path,
including a marker-only path for diagonal demands. A uniform
polynomial in the original unary frame length counts the three
native stages and every intermediate copy.
[Native graph-to-route machine](OnlineReachabilityPreservers/SteinerUnaryGraphShortestPathMachine.lean#L198)
· [Raw demand and graph encoding](OnlineReachabilityPreservers/SteinerUnaryGraphShortestPathMachine.lean#L210)
· [Exact encoded answer](OnlineReachabilityPreservers/SteinerUnaryGraphShortestPathMachine.lean#L215)
· [Simple shortest-path specification](OnlineReachabilityPreservers/SteinerUnaryGraphShortestPathMachine.lean#L223)
· [Intermediate frame bound](OnlineReachabilityPreservers/SteinerUnaryGraphShortestPathMachine.lean#L744)
· [Full transition bound](OnlineReachabilityPreservers/SteinerUnaryGraphShortestPathMachine.lean#L749)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryGraphShortestPathMachine.lean#L756)
· [Original-frame transition polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphShortestPathMachine.lean#L840).

The bit-metered search and the hop-column search choose the same
ordered route, even when several arcs can continue a shortest path.
The equality covers every supplied search cutoff. At the full cutoff,
decoding the metered route’s labels gives exactly the native output
with the same original-frame transition bound.
[Equality at every search cutoff](OnlineReachabilityPreservers/SteinerBinaryPathWork.lean#L407)
· [Equality at full search depth](OnlineReachabilityPreservers/SteinerBinaryPathWork.lean#L460)
· [Exact decoded metered route](OnlineReachabilityPreservers/SteinerUnaryGraphShortestPathMachine.lean#L860)
· [Native run stated with the metered output](OnlineReachabilityPreservers/SteinerUnaryGraphShortestPathMachine.lean#L886).

A native residual comparison takes the flow sign, its binary
magnitude, and the unsigned capacity. With a nonnegative sign, it
compares the two numeric words. For a negative sign it checks whether
either word contains a one. This also handles the negative encoding
of zero exactly. The result agrees with the bit-metered solver’s
strict residual predicate, with a transition bound of three times
the input length.
[Signed residual comparison machine](OnlineReachabilityPreservers/SteinerBinaryResidualTestMachine.lean#L55)
· [Sign and two word fields](OnlineReachabilityPreservers/SteinerBinaryResidualTestMachine.lean#L67)
· [Exact residual capacity predicate](OnlineReachabilityPreservers/SteinerBinaryResidualTestMachine.lean#L75)
· [Exact native run](OnlineReachabilityPreservers/SteinerBinaryResidualTestMachine.lean#L232)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerBinaryResidualTestMachine.lean#L262).

The native residual scan reads a signed flow table using unary endpoint
labels and binary capacity and flow words. It tests each cell and
preserves every retained arc occurrence in the original order.
The result is a raw directed graph with the original vertex count.
For a complete table with the stated decoded values, its arcs are
exactly the residual arc set. The output fits within the input
length and becomes a native route request with the two demand keys
prepended. The transition bound is six times the input length plus two.
[Ordered residual arc list](OnlineReachabilityPreservers/SteinerUnaryResidualGraphMachine.lean#L16)
· [Exact bit-metered scan correspondence](OnlineReachabilityPreservers/SteinerUnaryResidualGraphMachine.lean#L30)
· [Residual set of a complete decoded table](OnlineReachabilityPreservers/SteinerUnaryResidualGraphMachine.lean#L66)
· [Signed flow table encoding](OnlineReachabilityPreservers/SteinerUnaryResidualGraphMachine.lean#L99)
· [Raw graph matches the native route frame](OnlineReachabilityPreservers/SteinerUnaryResidualGraphMachine.lean#L110)
· [Native residual table scan](OnlineReachabilityPreservers/SteinerUnaryResidualGraphMachine.lean#L188)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryResidualGraphMachine.lean#L552)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryResidualGraphMachine.lean#L587)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryResidualGraphMachine.lean#L609).

The signed flow table and the demand now give one native residual
shortest-path run. The graph scan leaves the raw residual graph in
place. Restoring the original query keys starts the route machine
on that stack. With a complete decoded flow table, a successful
answer is a simple shortest path in the reference residual graph.
The route agrees with the bit-metered residual scan and search
after decoding the endpoint labels. A uniform polynomial charges
all transitions in the original flow-and-query length.
[Native residual route machine](OnlineReachabilityPreservers/SteinerUnaryResidualRouteMachine.lean#L140)
· [Signed flow and query input](OnlineReachabilityPreservers/SteinerUnaryResidualRouteMachine.lean#L23)
· [Shortest route in the exact residual set](OnlineReachabilityPreservers/SteinerUnaryResidualRouteMachine.lean#L34)
· [Exact bit-metered path comparison](OnlineReachabilityPreservers/SteinerUnaryResidualRouteMachine.lean#L48)
· [Transition bound](OnlineReachabilityPreservers/SteinerUnaryResidualRouteMachine.lean#L476)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryResidualRouteMachine.lean#L480)
· [Original-frame transition polynomial](OnlineReachabilityPreservers/SteinerUnaryResidualRouteMachine.lean#L524).

The native signed unit shift adds or subtracts one from one binary
flow word. The machine scans the magnitude from its low bits
with a carry or borrow. When the borrow remains after the last
digit, it flips the sign and writes the single-bit magnitude one.
The result agrees with the metered update bit for bit, including
the treatment of high zero digits and either sign of zero. The
transition bound is twice the framed input length plus one.
[Direction and signed word](OnlineReachabilityPreservers/SteinerBinarySignedShiftMachine.lean#L90)
· [Exact metered signed word](OnlineReachabilityPreservers/SteinerBinarySignedShiftMachine.lean#L93)
· [Native unit shift](OnlineReachabilityPreservers/SteinerBinarySignedShiftMachine.lean#L139)
· [Output length bound](OnlineReachabilityPreservers/SteinerBinarySignedShiftMachine.lean#L327)
· [Exact native run](OnlineReachabilityPreservers/SteinerBinarySignedShiftMachine.lean#L336)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerBinarySignedShiftMachine.lean#L362).

The native flow-cell updater reads a single arc, the supplied unary
path, and the original signed word. It tests the directed arc and
its reverse against the path. Equal membership flags preserve the
signed word, including loop keys and pairs occurring in both
directions. If exactly one direction is present, the corresponding
signed unit shift applies. The output agrees with the metered augmentation at
that cell, with a linear transition bound that includes both path
copies and the signed update.
[Two-direction signed update](OnlineReachabilityPreservers/SteinerUnaryRouteFlowCellMachine.lean#L13)
· [Exact metered row correspondence](OnlineReachabilityPreservers/SteinerUnaryRouteFlowCellMachine.lean#L20)
· [Arc, path, and signed flow frame](OnlineReachabilityPreservers/SteinerUnaryRouteFlowCellMachine.lean#L57)
· [Flow word length bound](OnlineReachabilityPreservers/SteinerUnaryRouteFlowCellMachine.lean#L65)
· [Native flow cell machine](OnlineReachabilityPreservers/SteinerUnaryRouteFlowCellMachine.lean#L236)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryRouteFlowCellMachine.lean#L736)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryRouteFlowCellMachine.lean#L781).

With a supplied path and the original raw flow table, one native scan
updates every signed word in order. It keeps a copy of the path for
the per-cell calls, and it preserves both endpoints, the original
capacity bits, and the vertex count. The output has the same raw
table format. It agrees with the complete metered table update.
Its length grows by at most one symbol per cell, and the transition
bound is quadratic in the original path-and-table length.
[Exact keys and capacity words](OnlineReachabilityPreservers/SteinerUnaryRouteFlowTableMachine.lean#L20)
· [Exact bit-metered table update](OnlineReachabilityPreservers/SteinerUnaryRouteFlowTableMachine.lean#L36)
· [Path and original flow frame](OnlineReachabilityPreservers/SteinerUnaryRouteFlowTableMachine.lean#L86)
· [Native full table update](OnlineReachabilityPreservers/SteinerUnaryRouteFlowTableMachine.lean#L252)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryRouteFlowTableMachine.lean#L867)
· [Original-frame transition bound](OnlineReachabilityPreservers/SteinerUnaryRouteFlowTableMachine.lean#L888)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryRouteFlowTableMachine.lean#L891)
· [Whole-table transition polynomial](OnlineReachabilityPreservers/SteinerUnaryRouteFlowTableMachine.lean#L933).





The [integer magnitude bounds](OnlineReachabilityPreservers/SteinerIntegerBounds.lean)
control the signed flow entries by the augmentation supply, the thin
capacities by twice the number of arcs, and the weighted capacities by
four times the forest scale plus one. The [weighted numerator bound](OnlineReachabilityPreservers/SteinerRoundedCapacities.lean)
is \((4S+1)c\) with positive scale \(S\), cost \(c\), and the checked load cap.
The forest threshold operands are
polynomial in the scale. The thin rounding comparison on each feasible
prefix has an operand bound of \((5n+4)\cdot 2|E|\).

## Appendix dependencies

At half cutoff four, [the replacement cleaning proof](OnlineReachabilityPreservers/FrozenHalfFourCleaning.lean)
works for arbitrary indexed simple paths with positive budgets and mass
\(M\) at least both budgets. It retains at least \(M/5000\) of that mass
within both budgets and all four original-average caps. This applies to
the unrestricted indexed maximum. Length clipping handles small total
excess. Pruning handles large mass on overlong paths when the excess is
large. Otherwise each conflict
between width pieces requires two incidences at its late central corner.
The [conflict accounting](OnlineReachabilityPreservers/FrozenHalfFourConflicts.lean)
uses one outgoing target per source and two deletion colors. It keeps
either enough mass on the overlong pieces alone or at least \(337M/650\)
within the whole path budget. The exact vertex width controls the last
trim. A low-mass construction covers \(M\le8\max(n,p)\).

The [literal simple-path set version](OnlineReachabilityPreservers/FrozenDistinctCleaning.lean)
uses a separate maximum over distinct nonempty rows whenever those positive exact
input counts are feasible. Each bridge corner occurs on two distinct
rows, so an unused vertex could be added to one row without creating a
bridge. A maximizing set therefore reaches both original budgets.
At input mean length above four, the lower length cap and half-two
exclusion force a distinct nonempty output. At smaller means, the
disjoint-path, singleton, and bipartite constructions give the literal
witness directly. The half-four and full-six results retain \(M/5000\).
The full result at cutoffs three to five retains \(M/119\), and the all-size
full family theorem retains \(M/40\). Each guarantee uses both original
budgets and all four original-average caps.

At full cutoff six, [the unrestricted indexed cleaning result](OnlineReachabilityPreservers/FrozenFullSixCleaning.lean)
retains at least \(M/5000\) of the maximizing mass with both budgets and
all four original caps. At the moderate overlong mass, a conflict joins
a later central piece incidence to an opposite-step incidence. Full-three
exclusion gives both directed degree bounds. Choosing an independent set
covers the conflicts by its complement, so the retained family satisfies
the contiguous full-six lift. The path-budget proof retains either
\(3M/10\) on the heavy pieces alone or \(13M/25\) within the mixed path budget
before the final vertex trim and peel. The other mass branches are shared
with the half-four proof.
[Conflict classification](OnlineReachabilityPreservers/FrozenFullSixConflicts.lean)
· [Path-budget selection](OnlineReachabilityPreservers/FrozenFullSixRepair.lean).

At half cutoff five, [the unique-intersection theorem](OnlineReachabilityPreservers/HalfFiveProjection.lean)
retains at least \(M/16\). When paths can meet more than once,
[bounded length excess](OnlineReachabilityPreservers/HalfFiveCleaning.lean)
retains at least \(M/5000\) if clipping at \(\lfloor4M/p\rfloor\)
removes at most \(7M/50\) incidences. Each theorem assumes simple
half-five-free input with positive budgets and incidence mass \(M\) at
least both budgets. Its witness preserves half-five exclusion, fits both
budgets, and meets all four original-average caps. The bounded-excess proof
uses a two-color deletion on overfull vertices and charges peeling to the
chosen vertex support.

For half-five-free input with the same budget and mass assumptions,
[overlong subfamily pruning](OnlineReachabilityPreservers/FrozenOverlongPaths.lean#L274)
gives \(M/216\) if the paths longer than the original length cap carry at
least \(2M/3\) incidences.
[The excess variant](OnlineReachabilityPreservers/FrozenOverlongPaths.lean#L299)
gives \(M/2000\) when the overlong paths have mass at least \(7M/12\)
and total length excess at least \(7M/15\). If opposite-intersection pruning
keeps at least \(13M/24\), [trimming both supports](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L650)
keeps \(M/288\). The latter threshold follows from at least \(M/12\)
nonempty paths or at most \(11M/24\) opposite links. All these witnesses
preserve half-five exclusion within both budgets and all four frozen caps.

[Path-cut repair](OnlineReachabilityPreservers/HalfFivePathCleaning.lean)
at half cutoff five uses the same input assumptions. Let \(E\) count
distinct participating piece incidences where one comparison crosses a
length-width cut and its reverse stays within a piece of the other parent.
Let \(U\) be the total original degree excess above \(\lfloor4M/n\rfloor\).
The \(M/5000\) guarantee holds if \(20E\le3M\) or
\(100U+50E\le43M\). It preserves half-five exclusion and all four caps
within both original budgets.

[A single deletion for both splits](OnlineReachabilityPreservers/HalfFiveSharedWidthCleaning.lean)
uses the union of the path-cut conflict incidences and the incidences
at vertices above the original degree width. Under the same input
assumptions, a union of size at most \(4M/5\) gives a witness of mass
at least \(M/5000\) with both budgets and all four original-average caps.
[Weighted row selection](OnlineReachabilityPreservers/HalfFiveWeightedWidthCleaning.lean)
extends the same conclusion to \(22M/25\). It selects the row support by
the sum of the mass retained in both deletion colors and splits vertices
after retaining those rows.
[Counting the copies at overfull original vertices](OnlineReachabilityPreservers/HalfFiveHeavyWidthCleaning.lean)
gives the same conclusion if those vertices carry at least 71 percent of
the original mass. This condition uses the original degree width
\(\lfloor4M/n\rfloor\) and places no restriction on the conflict count.
Two small supports can also suffice together. Write \(D=\lfloor4M/n\rfloor\)
and \(L=\lfloor4M/p\rfloor\). A rectangle on vertices \(A\) and rows \(B\)
of mass \(S\) gives a starting-average witness if \(D|A|\le M\),
\(L|B|\le M\), and \(31M+1280(D|A|+L|B|)\le8640S\).
The witness keeps at least \(M/640\) and both original budgets. For the
sets of overdegree vertices and overlength rows it suffices that their
intersection carries at least \(57M/320\).
[Rectangle with actual support charges](OnlineReachabilityPreservers/HalfFiveDenseRectangle.lean#L42)
· [Overfull support intersection](OnlineReachabilityPreservers/HalfFiveDenseRectangle.lean#L213).

For each choice of \(a,b\in[0,1/4]\) with \(a+b\le7/15\), every simple
half-five input with positive budgets and \(M\ge\max(n,p)\) has a witness
within both budgets of mass in \([M/930,M]\). It satisfies the upper caps
\(4M/n\) and \(4M/p\) and the lower caps \(aM/n\) and \(bM/p\).
Equal coefficients \(7/30\) and the
asymmetric pairs \((1/4,13/60)\) and \((13/60,1/4)\) are included. For
literal input the witness is distinct and nonempty. The printed pair of
lower coefficients \((1/4,1/4)\) remains open without further hypotheses.
[Indexed lower-cap tradeoff](OnlineReachabilityPreservers/HalfFiveStartingLowerCaps.lean#L30)
· [Literal lower-cap tradeoff](OnlineReachabilityPreservers/HalfFiveStartingLowerCaps.lean#L49).

Let \(t_q=\lfloor(M-1)/(4q)\rfloor\) for \(q=n,p\). An integer meets the
exact quarter-average lower cap at budget \(q\) precisely when it exceeds
\(t_q\). If \(15(nt_n+pt_p)<7M\), the lower coefficient choice can force
both integer thresholds. Thus, under the same positive-budget and density
assumptions, simple half-five input has a witness of mass in \([M/930,M]\)
with the exact four starting-average caps and both budgets. The literal
version gives distinct nonempty rows.
[Integer removal charge](OnlineReachabilityPreservers/HalfFiveRoundedLowerCaps.lean#L12)
· [Indexed criterion](OnlineReachabilityPreservers/HalfFiveRoundedLowerCaps.lean#L85)
· [Literal criterion](OnlineReachabilityPreservers/HalfFiveRoundedLowerCaps.lean#L104).

For each unordered row pair, count every unordered pair of common
vertices. Let \(E\) be the total and \(M\) the starting mass. Each
shared vertex pair gives four incidences. If two such sets meet,
deleting their common incidence resolves both constraints. For
disjoint sets, delete one incidence per set. A selected deletion set
of size \(S\) satisfies \(7S\le3E+M\), so the remaining rows have
unique intersections and mass \(K\) with \(6M\le7K+3E\). At
half cutoff five, \(72E\le53M\) gives \(K\ge13M/24\).
For a simple half-five input with positive vertex and row budgets and
\(M\) at least both budgets, width splitting and trimming give at least
\(M/288\) within both budgets and all four original-average caps. In
the distinct nonempty convention, nonemptiness ensures the row budget
bound on \(M\).
[Four-incidence deletion bound](OnlineReachabilityPreservers/HalfFiveIncidenceHitting.lean#L14)
· [Unique intersections and retained mass](OnlineReachabilityPreservers/HalfFiveIncidenceHitting.lean#L204)
· [Indexed witness](OnlineReachabilityPreservers/HalfFiveIncidenceHitting.lean#L237)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfFiveIncidenceHitting.lean#L280).

A stronger deletion bound uses a maximum matching of intersecting
four-incidence sets. When a point belongs to at least three sets,
deleting it removes all those constraints. Otherwise a matched pair
meets the unpaired sets in at most four distinct points. Connections
from its two endpoints to distinct unpaired sets would increase the matching.
The same deletion size \(S\) satisfies \(6S\le M+2E\) and
\(15S\le3M+4E\). The second bound gives retained mass \(K\) with
\(12M\le15K+4E\). At half cutoff five, \(32E\le31M\) gives
\(K\ge13M/24\). For simple input with positive budgets and \(M\) at
least both budgets, cleaning keeps at least \(M/288\) with all four
original-average caps. In the distinct nonempty convention,
nonemptiness supplies the row budget bound.
[Four-incidence pairing bound](OnlineReachabilityPreservers/FourPointHittingBound.lean#L416)
· [Unique intersections and retained mass](OnlineReachabilityPreservers/HalfFiveIncidenceHitting.lean#L220)
· [Indexed witness at 31/32](OnlineReachabilityPreservers/HalfFiveIncidenceHitting.lean#L296)
· [Distinct nonempty witness at 31/32](OnlineReachabilityPreservers/HalfFiveIncidenceHitting.lean#L311).

For local split constraints of maximum degree two, order each connected
component along a spanning simple path. Its edges join consecutive path
positions or the two endpoints. Concatenating the component orders and
discarding at most \(2\lfloor\max(0,|V|-1)/w\rfloor\) vertices leaves
every surviving edge within one of the original blocks of width \(w>0\).
[Component path](OnlineReachabilityPreservers/DegreeTwoBlockOrder.lean#L138)
· [Block cuts](OnlineReachabilityPreservers/DegreeTwoBlockOrder.lean#L170).

For a simple indexed row family, stop deleting as soon as each remaining
incidence is in at most two surviving rectangles. Each deletion removes at least three
rectangles. With initial mass \(M\) and common-vertex-pair count \(E\),
the retained mass \(K\) satisfies \(3M\le3K+E\). At each vertex, link
its incident rows that share one more vertex. In each row, link
two vertices when they share a second row. Both local graphs have
maximum degree two. The block-cut lemma applies separately to each
local graph at any positive width.
[Incidence rectangles](OnlineReachabilityPreservers/HalfFiveIncidenceHitting.lean#L100)
· [Local graph on rows](OnlineReachabilityPreservers/HalfFiveSparseOppositeIncidences.lean#L88)
· [Local graph on vertices](OnlineReachabilityPreservers/HalfFiveSparseOppositeIncidences.lean#L98)
· [Retained mass and local degrees](OnlineReachabilityPreservers/HalfFiveSparseOppositeIncidences.lean#L184).

Choose the order of incident rows at each vertex and the packing
order of vertices on each row independently. Use those orders to
assign width blocks, then keep the original comparison order inside
each piece. On simple input, every original incidence has exactly
one piece incidence. With positive widths, both upper caps hold.
The proof uses the full nonfinal blocks on each side and allows
one remainder slot per original label, empty at exact multiples.
[Local packing orders](OnlineReachabilityPreservers/IncidenceWidthOrders.lean#L13)
· [Incidence placement](OnlineReachabilityPreservers/IncidenceWidthOrders.lean#L108)
· [Unique placement](OnlineReachabilityPreservers/IncidenceWidthOrders.lean#L117)
· [Exact mass](OnlineReachabilityPreservers/IncidenceWidthOrders.lean#L207)
· [Width caps](OnlineReachabilityPreservers/IncidenceWidthOrders.lean#L225)
· [Full blocks and remainders](OnlineReachabilityPreservers/IncidenceWidthOrders.lean#L238).

For simple input excluding half bridges through five, the two
local orders can preserve that exclusion through both width splits.
Delete high-multiplicity incidences first. With original mass \(M\)
and common-vertex-pair count \(E\), the intermediate rows have mass
\(K\) with \(3M\le3K+E\). Discard at most
\(2\lfloor K/D\rfloor+2\lfloor K/L\rfloor\) more incidences at positive
widths \(D\) and \(L\). When all four incidences of an opposite pair
survive, the two copies of each endpoint agree and both endpoints lie
in one piece on each participating row. The result consists of sublists
of the pieces packed from the intermediate rows and excludes half bridges through five.
[Preservation through degree copies](OnlineReachabilityPreservers/HalfFiveSparseWidthPacking.lean#L179)
· [Preservation through path pieces](OnlineReachabilityPreservers/HalfFiveSparseWidthPacking.lean#L250)
· [Width packing with local degree two](OnlineReachabilityPreservers/HalfFiveSparseWidthPacking.lean#L299)
· [Width packing after incidence deletion](OnlineReachabilityPreservers/HalfFiveSparseWidthPacking.lean#L317).

At half cutoff five, \(E\le M\) now suffices for all four
original-average caps. For simple indexed input excluding half bridges
through five with both positive budgets at most \(M\), the witness fits
both budgets and retains at
least \(M/40\). In the dense branch the intermediate mass is at least
\(2M/3\). The two width cuts lose at most one eighth of that mass.
Trim the full block profiles before deleting the marked incidences, then
apply the cut deletions in that rectangle. The rectangle keeps at
least \(587M/1116\) before peeling. The literal theorem gives
distinct nonempty rows for distinct nonempty input.
[Rectangle mass bound](OnlineReachabilityPreservers/HalfFiveOverlapCleaning.lean#L98)
· [Indexed witness at \(E\le M\)](OnlineReachabilityPreservers/HalfFiveOverlapCleaning.lean#L268)
· [Distinct nonempty witness at \(E\le M\)](OnlineReachabilityPreservers/HalfFiveOverlapCleaning.lean#L366).

For simple half-five-free input with the same positive budgets
and mass assumptions, the four caps hold at \(10E\le11M\) with
at least \(M/512\) retained. If both original averages are at least
64, at \(3E\le4M\) the cleanup retains at least \(M/128\).
The dense distinct-output theorem takes nonempty simple input rows,
which may include repeated singleton rows.
[Indexed eleven-tenths bound](OnlineReachabilityPreservers/HalfFiveOverlapCleaning.lean#L292)
· [Distinct nonempty eleven-tenths bound](OnlineReachabilityPreservers/HalfFiveOverlapCleaning.lean#L380)
· [Indexed four-thirds bound](OnlineReachabilityPreservers/HalfFiveOverlapCleaning.lean#L315)
· [Distinct nonempty four-thirds bound](OnlineReachabilityPreservers/HalfFiveOverlapCleaning.lean#L396).

With actual opposite-pruned mass \(K\), a sharper test is
\(C+\lfloor(M-1)/r\rfloor<K-4K^2/(31M)\) for \(r\ge8\) and
\(C\) the integer removal charge above. It yields both budgets,
all four exact starting caps, and retention \(M/r\) at half
cutoff five. The same indexed and literal results hold at half
cutoff six with full-three exclusion. For \(r=930\), the coarser
criterion permits equality in \(15C\le7M\) since \(M/930\) strictly
exceeds \(\lfloor(M-1)/930\rfloor\).
[Coarse charge](OnlineReachabilityPreservers/RoundedCropCaps.lean#L18)
· [Indexed half-five](OnlineReachabilityPreservers/RoundedCropCaps.lean#L155)
· [Literal half-five](OnlineReachabilityPreservers/RoundedCropCaps.lean#L171)
· [Indexed half-six](OnlineReachabilityPreservers/RoundedCropCaps.lean#L190)
· [Literal half-six](OnlineReachabilityPreservers/RoundedCropCaps.lean#L207).

[Actual degree-cut cleaning after clipping](OnlineReachabilityPreservers/HalfFiveDegreeCutCleaning.lean)
gives \(M/5000\) and all four original caps within both original
budgets if \(A+2(M-K)\le23M/25\), where \(K\) is the clipped mass and
\(A\) is the number of distinct copied incidences in a reversed comparison
across an actual degree cut of the clipped rows.
[The joint repair in degree-first order](OnlineReachabilityPreservers/HalfFiveDegreeFirstCleaning.lean)
counts distinct affected incidences of both actual cuts. The path
comparisons are formed on the copied vertices. For the same simple
half-five-free input with mass at least both positive budgets, union
size at most \(81M/100\) gives \(M/5000\), both budgets, and all four
original-average caps.
[The cover formulation](OnlineReachabilityPreservers/HalfFiveDegreeFirstCleaning.lean)
gives the same guarantee whenever at most \(37M/100\) raw incidences
cover every actual degree-first conflict edge. An edge increases the
original arrival label, and each source has at most one later target.
[Matching and cover equality](OnlineReachabilityPreservers/CutConflictMatching.lean)
reduces that cover condition to a bound of \(37M/100\) on the size of
each matching of the actual conflicts. The witness has the same mass
guarantee, budgets, and original-average caps.
[A retained rectangle formulation](OnlineReachabilityPreservers/DegreeFirstRectangleCleaning.lean)
uses at most \(n\) degree copies and \(p\) path pieces. If every
matching within its raw incidences fits its incidence count after the
two actual support charges and \(M/5000\) are set aside, it gives the
same half-five conclusion.
[The supported comparison version](OnlineReachabilityPreservers/DegreeFirstSupportedCleaning.lean)
counts only edges with both witness incidences in that rectangle and
uses the same inequality and conclusion.
The deletion can hit either endpoint or either witness incidence of
a supported comparison. The repaired rectangle must have no supported
conflict. One witness deletion meets the budget on a checked rectangle
whose endpoint matching has size two and exceeds that budget.
[Deletion theorem](OnlineReachabilityPreservers/DegreeFirstSupportedCleaning.lean#L171) · [Checked example](OnlineReachabilityPreservers/VertexSplitAudit.lean#L476).
At any half or full cutoff of at least three, the
[small-budget clipping theorem](OnlineReachabilityPreservers/FrozenCappedSubrowMargin.lean#L111) gives the four
original-average caps and \(M/8\) within the original positive budgets
when \(n\le160\) or \(p\le159\). There are corresponding
[indexed](OnlineReachabilityPreservers/FrozenCappedSubrowMargin.lean#L167) and [literal](OnlineReachabilityPreservers/FrozenCappedSubrowMargin.lean#L182) comparisons with
their own exact-count maxima. A separate [budget-only test](OnlineReachabilityPreservers/FrozenClippingMomentCleaning.lean#L133)
gives the same bounds if \(8np(2n+p)\le59(8\max(n,p))^2\), and applies in
either bridge convention. The [two clipping orders](OnlineReachabilityPreservers/FrozenClippingOrderCleaning.lean#L51)
give the same original caps whenever the smaller exact loss is at most
half the mass. These budget and loss conditions restrict the scope of these proofs.

For the path-first order, a supported return witness can be broken by
hitting any of its four occupied cells. If the rectangle fits the two
original budgets, the return count gives explicit bounds on the repair
charge, with peeling charged to the selected supports.
At mass at least \(8\max(n,p)\), fitting both supports retains at least
\(27M/31\) before repair. A fitting set of path pieces retaining
\(29M/31\) and supporting at most \(7M/10\) four-cell constraints
before the vertex crop suffices for original-average retention of
\(M/100\), in both the indexed and literal versions.
[Four-incidence hitting and bounds](OnlineReachabilityPreservers/HalfFiveWidthReturnHitting.lean#L148)
[Exact dense crop](OnlineReachabilityPreservers/HalfFiveFittedDenseCrop.lean#L137)
[Exact indexed witness](OnlineReachabilityPreservers/HalfFiveFittedDenseCrop.lean#L185)
[Exact literal witness](OnlineReachabilityPreservers/HalfFiveFittedDenseCrop.lean#L234)

On a checked dense full-five-free family the fixed-cut path return
budget fails. Synchronized mirrored cuts instead give a full-five-free
witness for that input at the original caps with mass \(6M/11\).
[Dense obstruction and repair](OnlineReachabilityPreservers/HalfFiveReversePairDenseAudit.lean#L50).

Original-average half-five cleaning for general inputs remains open.

For Lemmas 23 and 39, the [contiguous six-bridge lift](OnlineReachabilityPreservers/CyclicSplits.lean)
uses the original relative order of pieces in addition to the mirrored-cut
condition. It assumes full exclusion through size three. With unique
intersections and mass at least both positive input counts, the
[checked width-block cleaning](OnlineReachabilityPreservers/ContiguousSixCleaning.lean)
preserves full exclusion through size six with both original budgets and
all four frozen caps, retaining at least one sixteenth of the input mass.
With unique intersections, full exclusion through size three also
suffices for both width splits at half cutoff six. If the first two
projected steps end at the river's terminal, they form a full
three-bridge with the river.
The indexed and literal starting-average witnesses keep both budgets
and at least \(M/16\). For arbitrary intersections, pruning before
rectangle selection yields output-average witnesses retaining at least
\(M/392\) in the indexed convention and \(M/7056\) in the literal
convention. These still assume both half-six and full-three exclusion
on the original family.
[Projection](OnlineReachabilityPreservers/HalfSixProjection.lean#L21)
· [Both splits](OnlineReachabilityPreservers/HalfSixProjection.lean#L62)
· [Indexed starting caps](OnlineReachabilityPreservers/HalfSixProjection.lean#L113)
· [Indexed output caps](OnlineReachabilityPreservers/HalfSixProjection.lean#L130)
· [Literal output caps](OnlineReachabilityPreservers/HalfSixProjection.lean#L154)
· [Literal starting caps](OnlineReachabilityPreservers/HalfSixProjection.lean#L173).
For arbitrary intersections and the same two input exclusions, both
starting-average upper caps hold with either exact lower cap, provided
the other lower coefficient is at most \(13/60\). More generally the
coefficients can be in \([0,1/4]\) with sum at most \(7/15\).
Both conventions meet the original budgets and retain at least
\(M/930\). If the opposite-pruned mass is at least \(13M/24\), the
same crop and peel give all four exact caps and at least \(M/288\).
[Indexed lower fractions](OnlineReachabilityPreservers/HalfSixStartingLowerCaps.lean#L30)
· [Literal lower fractions](OnlineReachabilityPreservers/HalfSixStartingLowerCaps.lean#L49)
· [Indexed exact caps](OnlineReachabilityPreservers/HalfSixStartingLowerCaps.lean#L71)
· [Literal exact caps](OnlineReachabilityPreservers/HalfSixStartingLowerCaps.lean#L98).
The general cyclic existence claim at half cutoff six remains open.

At any cutoff \(k\) and in either mode, assume simple input with the
selected bridge exclusion and incidence girth greater than \(k\). A bridge in the width
blocks projects to a closed trail in the bipartite graph on rows and
vertices because each original incidence has one retained copy. If
any interior label repeats, the two circuits on its two sides together
have length at most \(2k\), although each contains a cycle longer than
\(k\). Thus row and vertex labels project distinctly, and the half
mode keeps strict last-arc arrival by the parent order. On positive
budgets and dense input, the indexed and literal versions give both
budgets, all four original caps and \(M/16\). With caps at the witness's
own averages they give \(M/392\) indexed or \(M/7056\) literal.
The literal results use cutoff at least two and distinct nonempty
simple paths.
[Incidence projection](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L565)
· [Width splits](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L744)
· [Indexed starting caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L813)
· [Literal starting caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L860)
· [Indexed output caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L899)
· [Literal output caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L926).

The same guarantees follow when two edge-disjoint incidence cycles
through any one label always have combined length greater than \(2k\).
The two closed trails from a projection collision each contain a
cycle through the repeated label, with disjoint edges and within the
same combined length. Conversely, appending two edge-disjoint cycles
of combined length at most \(2k\) gives a closed trail with a repeated
interior label. Under this condition both original budgets, the bridge
cutoff and the same four types of witnesses hold even when some cycles
are short. A graph with one cycle, for example, satisfies the condition
at every cutoff.
[Trail equivalence](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L148)
· [Widths](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L735)
· [Indexed starting caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L799)
· [Literal starting caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L846)
· [Indexed output caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L873)
· [Literal output caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L910).

The combined bound \(2k\) includes imbalanced lengths. A simple
ten-row example on twenty vertex labels excludes every half-bridge.
The original widths are four and eight. Splitting creates a half-six
bridge at the common terminal of two incidence cycles of lengths
four and eight. Every incidence cycle of length at most six uses
one specified edge, so two edge-disjoint cycles each of length at
most six are absent even though the split fails.
[Input and bridge](OnlineReachabilityPreservers/IncidenceCyclePairAudit.lean#L76)
· [Combined length](OnlineReachabilityPreservers/IncidenceCyclePairAudit.lean#L134)
· [Separate length check](OnlineReachabilityPreservers/IncidenceCyclePairAudit.lean#L206).

Only duplicated occupied labels need the cycle-pair test for the
projection. In the standard consecutive splits, distinct occupied
pieces from one row imply its length exceeds the path width. Distinct
occupied copies of one vertex imply its degree exceeds the degree
width. Impose the test at those original labels. Simple input with
either bridge exclusion at cutoff \(k\) then has a witness with the
same exclusion, all four starting caps, both positive budgets, and
at least \(M/16\) of the mass when \(M\) is at least both budgets.
The distinct nonempty literal version uses \(k\ge2\).
[Pointwise condition](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L16)
· [Occupied-label projection](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L521)
· [Width tests](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L673)
· [Indexed starting caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L778)
· [Literal starting caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L824).

In full mode the degree split already preserves every input bridge
cutoff. The subsequent split needs the pointwise condition only at
overlong rows of the actual degree-copied incidence graph. When the
test holds there, both original budgets, all four starting caps,
and retention \(M/16\) follow. Testing the overlong rows in the original
graph also suffices, because the copied graph projects injectively
on its edges. The pointwise test transfers under this projection.
Both tests give indexed and distinct nonempty literal witnesses.
[Copied-row width theorem](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L999)
· [Indexed copied-row criterion](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1041)
· [Literal copied-row criterion](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1059)
· [Indexed original-row criterion](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1080)
· [Literal original-row criterion](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1097).

For output-average caps, the linear-mass construction covers input
of mass at most \(392\max(n,p)\). Otherwise select a rectangle with
at least \(M/49\) incidences in at most one quarter of each support.
Both widths computed from its mass are at least sixteen. Thus only
original rows of length above sixteen need the cycle-pair test in
either mode. In half mode the test also applies to vertices of degree
above sixteen. With simple input and both positive budgets and density
assumptions, the indexed and literal witnesses have the same cutoff,
both budgets, and all four own-average caps, retaining \(M/392\) or
\(M/7056\), respectively. Literal input and output are distinct and
nonempty, with cutoff at least two.
[Rectangle rule](OnlineReachabilityPreservers/LocalAverageCleaning.lean#L324)
· [Indexed output caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1117)
· [Literal output caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1177).

The splitting rule can instead group neighbors by component after
deleting their common incidence label. Two copies of that label in one
component of the split graph would admit a simple connecting path. The
portion between the first exit and the first return to the original
label projects to a walk in the deleted graph. The grouping rule forces
the return to be to the first copy, violating simplicity. All the labels
of a bridge lie in a single incidence component, so the projected
bridge preserves all distinct labels. A monotone parent order preserves
the last-arc comparison in half mode.
[Injectivity in a component](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L86)
· [Bridge exclusion](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L113).

After the original-width degree split, check that the neighbors of
each copied row in any one component after deleting that row fit its
original path width \(\lfloor4M/p\rfloor\). Pack the groups whole, with
at most one piece of half width or less per row. The packing keeps all
degrees and incidences. With admissible degree copies, simple input and
mass at least both positive budgets, the cleaned witness keeps the
original cutoff, both budgets and four starting-average caps. The indexed
mass is at least \(M/4\). For cutoff at least two the literal theorem
also assumes exclusion on the original distinct nonempty simple rows.
Its output has distinct nonempty simple rows and retains \(M/8\).
In full mode the standard degree split is admissible, and the component
sizes can also be bounded in the original graph because copying cannot
increase them.
[Packing](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L253)
· [Indexed witness](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L310)
· [Full witness after copying](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L328)
· [Size under projection](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L182)
· [Full witness from original groups](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L342)
· [Literal witness](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L363).

The nine-vertex, nine-row example has three nonempty rows
\([0,1,2,3,4,5]\), \([5,0]\), and \([4,1]\). It excludes every full
bridge and has mass ten, giving both original widths equal to four.
After degree copying, two edge-disjoint incidence four-cycles share
the overlong first row. The consecutive pieces allow the river
\(4\to1\) and the detour \(4\to5\to0\to1\), a full four-bridge.
Grouping the neighbors after deleting the first row allows the pieces
\([0,1,4,5]\) and \([2,3]\). They preserve both bridge exclusions at
every cutoff. All neighbor groups fit, so the indexed full cleaner
has the original budgets and all four starting-average caps, and
retains at least \(M/4\) at every cutoff.
[Original exclusion](OnlineReachabilityPreservers/IncidenceComponentAudit.lean#L107)
· [Widths](OnlineReachabilityPreservers/IncidenceComponentAudit.lean#L118)
· [Copied graph's cycles](OnlineReachabilityPreservers/IncidenceComponentAudit.lean#L189)
· [New bridge](OnlineReachabilityPreservers/IncidenceComponentAudit.lean#L159)
· [Grouped exclusion](OnlineReachabilityPreservers/IncidenceComponentAudit.lean#L114)
· [Group-size bound](OnlineReachabilityPreservers/IncidenceComponentAudit.lean#L208)
· [Frozen witness](OnlineReachabilityPreservers/IncidenceComponentAudit.lean#L223).

The incidence transpose lists incident rows at each original vertex.
Swapping the two sides maps incidence edges exactly. After deleting
an original vertex, group its incident rows by component and pack those
groups within the original degree width. Each original vertex has at
most one copy whose degree is at most half the width. The projection
recovers every original row in order and the grouping preserves both
bridge exclusions through the selected cutoff.
[Incidence membership](OnlineReachabilityPreservers/IncidenceDegreeComponentCleaning.lean#L18)
· [Deleted-vertex group](OnlineReachabilityPreservers/IncidenceDegreeComponentCleaning.lean#L35)
· [Grouped degree copies](OnlineReachabilityPreservers/IncidenceDegreeComponentCleaning.lean#L43).

Check both kinds of groups in the original incidence graph, using
\(\lfloor 4M/n\rfloor\) on the vertex side and \(\lfloor 4M/p\rfloor\)
on the row side. Copying vertices preserves every row and cannot enlarge
its deleted-row groups. Pack the copied rows with the second width.
For each side the threshold profile bounds the restriction loss by
\(M/8\), and peeling to the two lower caps costs at most \(M/2\).
For admissible simple input on positive budgets with \(M\) at least both,
the indexed witness retains at least \(M/4\) with both budgets, all four
starting-average caps, and the original cutoff in either mode. At
cutoff at least two, the literal theorem takes and gives distinct
nonempty simple rows and retains at least \(M/8\).
[Indexed frozen witness](OnlineReachabilityPreservers/IncidenceDegreeComponentCleaning.lean#L225)
· [Literal frozen witness](OnlineReachabilityPreservers/IncidenceDegreeComponentCleaning.lean#L243).

In the twenty-incidence mixed-cycle example, every original row has
length two. The only vertex of degree above two is the terminal of the
new half-six bridge under standard degree copying. Delete this vertex
and color the remaining graph by a function constant on each edge. At
most two of the terminal's incident rows have any one color. This
bounds every deleted-vertex or deleted-row neighbor group by two.
The group-based degree copies have width four and preserve the original
rows and admissibility at any chosen half cutoff. Using the original
path width eight, the same input gives an indexed frozen witness with
both budgets, all four starting-average caps and at least \(M/4\) at
every half cutoff.
[Standard split obstruction](OnlineReachabilityPreservers/IncidenceCyclePairAudit.lean#L76)
· [Group-size certificate](OnlineReachabilityPreservers/IncidenceDegreeComponentAudit.lean#L59)
· [Grouped degree copies](OnlineReachabilityPreservers/IncidenceDegreeComponentAudit.lean#L82)
· [Frozen half witness](OnlineReachabilityPreservers/IncidenceDegreeComponentAudit.lean#L95).

The group-size conditions can be certified after deleting incidences.
Keep sublists of total mass \(K\ge2M/3\), where \(M\) is the original
mass of the simple admissible family. Keep both original widths and
test the neighbor group sizes in the retained incidence graph. The
quadratic bounds on the two trims, each at most \(K^2/(8M)\), guarantee
at least \(5M/9\) before enforcing the lower caps. Thus the cleaner
keeps \(M/18\) or more, the selected cutoff, both original budgets and
all four starting-average caps. In the literal theorem with cutoff at
least two, the original and output rows are distinct, nonempty and simple.
[Fixed-mass group trims](OnlineReachabilityPreservers/IncidenceDegreeComponentCleaning.lean#L176)
· [Trim bound at two thirds](OnlineReachabilityPreservers/ShortReturnOverflow.lean#L126)
· [Indexed restriction](OnlineReachabilityPreservers/IncidenceComponentRestriction.lean#L13)
· [Literal restriction](OnlineReachabilityPreservers/IncidenceComponentRestriction.lean#L39).

A bridge of size at most \(k\) traces a closed incidence walk of length
at most \(2k\) through all its labels. Any two visited labels are joined
by a walk of length at most \(k\), using the shorter portion of the
closed walk. If they are distinct copies of one original label, take a
simple path of that length or shorter and stop at the first positive
return to the original label. Removing its first and last edges leaves
a projected walk of length at most \(k-2\) that avoids the common label.
Forcing its original neighbor incidences into one copy excludes this
collision. All corners, arc labels and the river label then project
injectively. Preserving incidences makes the projected walks valid.
Preserving comparisons and parent arrival order transports the chosen
bridge exclusion through the selected cutoff.
[Bridge's closed walk](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L380)
· [Half-length walk](OnlineReachabilityPreservers/ShortIncidenceProjection.lean#L13)
· [First-return bound](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L29)
· [Projection in either mode](OnlineReachabilityPreservers/ShortIncidenceProjection.lean#L56).

Within a row, join each pair of its neighbors that connects by a walk
of at most \(k-2\) edges after deleting the row. The connected groups of
this graph fit inside the corresponding deletion components. Each
group must fit in the original path width. Packing whole groups
preserves all incidences, degrees and the chosen cutoff. Each original
row gives at most one piece of half width or less.
For simple inputs of mass at least both positive budgets and admissible
degree copies, the resulting indexed frozen witness retains \(M/4\)
or more with both budgets and all four starting-average caps. The
literal theorem also uses original admissibility with distinct nonempty
simple input and output at cutoff at least two, retaining \(M/8\) or more.
In full mode, checking the groups before degree copying also suffices.
[Short-link group inclusion](OnlineReachabilityPreservers/ShortIncidenceRowPacking.lean#L49)
· [Size under copying](OnlineReachabilityPreservers/ShortIncidenceRowPacking.lean#L73)
· [Packing](OnlineReachabilityPreservers/ShortIncidenceRowPacking.lean#L109)
· [Indexed witness](OnlineReachabilityPreservers/ShortIncidenceRowPacking.lean#L166)
· [Original-group full witness](OnlineReachabilityPreservers/ShortIncidenceRowPacking.lean#L198)
· [Literal witness](OnlineReachabilityPreservers/ShortIncidenceRowPacking.lean#L220).

The transpose carries a short connection through the graph with a
vertex deleted to a connection of the same length with that transposed
row deleted. Use these links to group incident rows for each vertex
copy. The two group-size tests use the original graph, since the
path-side group sizes cannot grow under copying. After packing, each
original label has at most one copy or piece at most half its original
width. The same two quadratic trims and original lower
caps give an indexed \(M/4\) witness or a literal \(M/8\) witness,
under the original admissibility, width and density conditions.
Both budgets, all four starting-average caps and the selected cutoff
hold in either mode. The literal theorem takes and gives distinct
nonempty simple rows at cutoff at least two.
[Transposed groups](OnlineReachabilityPreservers/ShortIncidenceDegreePacking.lean#L13)
· [Grouped degree copies](OnlineReachabilityPreservers/ShortIncidenceDegreePacking.lean#L21)
· [Fixed starting mass](OnlineReachabilityPreservers/ShortIncidenceDegreePacking.lean#L89)
· [Profile trim](OnlineReachabilityPreservers/IncidenceDegreeComponentCleaning.lean#L111)
· [Indexed witness](OnlineReachabilityPreservers/ShortIncidenceDegreePacking.lean#L139)
· [Literal witness](OnlineReachabilityPreservers/ShortIncidenceDegreePacking.lean#L157).

Enumerate each incidence in both directions from the input lists and
remove arcs touching a given label. Backward search of depth \(r\)
then decides whether a walk of length at most \(r\) avoids the
removed label, given a starting label distinct from it.
The neighbor graph built from these searches computes the same
short-link groups as the walk definition. For whole deletion
groups, a simple path has fewer edges than the total number of
incidence labels, which gives a sufficient search depth. The search
collects only the neighbors of the deleted label. Degree grouping uses
the transpose.
[Incidence arc enumeration](OnlineReachabilityPreservers/IncidenceConnectionSearch.lean#L19)
· [Exact bounded search](OnlineReachabilityPreservers/IncidenceConnectionSearch.lean#L60)
· [Short-link groups](OnlineReachabilityPreservers/IncidenceConnectionSearch.lean#L117)
· [Whole deletion groups](OnlineReachabilityPreservers/IncidenceConnectionSearch.lean#L129).

In a family with nine vertices and eighteen indexed rows, the long row
has vertices \(0,\ldots,5\). Two rows reverse its first and last triples.
A corridor between the ends of those rows joins all six of the long
row's neighbors after the long row is deleted. Its original path width
is four. The kernel checks that every radius-two group has size at most
three and that the original family excludes full bridges through four.
The original degree width is eight and the degree groups fit there.
The indexed full witness at cutoff four has both budgets, all four
starting-average caps and at least a quarter of the starting mass.
[Widths](OnlineReachabilityPreservers/ShortIncidenceRowAudit.lean#L16)
· [Full-four exclusion](OnlineReachabilityPreservers/ShortIncidenceRowAudit.lean#L31)
· [Whole deletion group](OnlineReachabilityPreservers/ShortIncidenceRowAudit.lean#L50)
· [Radius-two groups](OnlineReachabilityPreservers/ShortIncidenceRowAudit.lean#L61)
· [Frozen witness](OnlineReachabilityPreservers/ShortIncidenceRowAudit.lean#L88).

The size-seven counterexample below
applies to the printed midpoint split. The factor-four block split before trimming and peeling also creates
a full size-seven bridge in the dense branch on a simple input with unique
intersections, all-size full exclusion, and zero pruning loss.
[Dense width-block counterexample](OnlineReachabilityPreservers/FrozenWidthSplitAudit.lean#L539).

On that same input, only the padded four-vertex row splits across width
blocks. A tested return's endpoints lie among its four consecutive
core positions because no other row contains any padding vertex.
The parent span is at most three, so the short-span cover gives a
frozen \(M/27\) witness at every full cutoff \(k\ge7\). The original
budgets and all four original caps hold.
[Span bound](OnlineReachabilityPreservers/FrozenWidthSplitAudit.lean#L599)
· [Dense input repaired](OnlineReachabilityPreservers/FrozenWidthSplitAudit.lean#L651).

Through full cutoff seven, disjoint contiguous pieces preserve the
exclusion when one-step reversals stay on one piece and there is no
crossed two-step return through two distinct other parents. For a
seven-bridge, disjointness, original parallel-step exclusion and the
one-step condition rule out a shared parent at cyclic distance one or
two. A repeat at distance three either gives an original bridge of size three or four,
or supplies a two-step return across the reversed pieces. In the
existing seven-vertex example the one-step condition holds, and the
steps \(3\to4\to0\) cross the split of the original row \((0,1,2,3)\)
against its order.
[Two-step return test](OnlineReachabilityPreservers/CyclicSplits.lean#L336) · [Seven-bridge lift](OnlineReachabilityPreservers/CyclicSplits.lean#L383) · [Preservation through seven](OnlineReachabilityPreservers/CyclicSplits.lean#L506) · [Two-step return in the example](OnlineReachabilityPreservers/UniqueSplitAudit.lean#L92) · [One-step condition in the example](OnlineReachabilityPreservers/UniqueSplitAudit.lean#L101).

Under the same one-step and two-step conditions, disjoint sublists
may interleave. Only the order of the two gap corners in a common
parent is needed. If both intervening steps are arcs, that order either
gives a full three-bridge or a forbidden two-step return. If one is the
river, either order gives a full three-bridge. The lift assumes full
three-exclusion of the parents, and it preserves any full cutoff up to
seven given the corresponding original exclusion. A graph of retained
comparisons can certify the absence of returns with radius two.
In particular, the test on the actual pieces after the degree and path
width splits gives an indexed frozen \(M/16\) witness through full cutoff
seven for simple input of mass \(M\) at least both positive budgets.
It keeps both budgets and all four original-average caps.
[Lift with interleaving](OnlineReachabilityPreservers/CyclicSplits.lean#L698) · [Full preservation](OnlineReachabilityPreservers/CyclicSplits.lean#L724) · [Graph certificate](OnlineReachabilityPreservers/FullSevenWidthCleaning.lean#L11) · [Width-cut application](OnlineReachabilityPreservers/FullSevenWidthCleaning.lean#L39) · [Frozen witness](OnlineReachabilityPreservers/FullSevenWidthCleaning.lean#L66).

The full cutoff eight extension adds a three-step condition. After
the previous tests exclude repeated parents at cyclic distances one,
two and three, any remaining repeated pair has opposite slots. One
of the two gaps avoids the river. Its three arc parents are distinct
from each other and from the repeated parent. A matching comparison
in that parent gives a full four-bridge. An opposite comparison gives
a three-step return across the pieces. Ruling out these returns gives
full preservation at the same cutoff for any full cutoff through eight.
[Three-step return condition](OnlineReachabilityPreservers/CyclicSplits.lean#L750) · [Size-eight parent lift](OnlineReachabilityPreservers/CyclicSplits.lean#L781) · [Preservation through eight](OnlineReachabilityPreservers/CyclicSplits.lean#L848).

An eight-vertex audit shows a disjoint order-preserving split
that passes the radius-two test and creates a full eight-bridge. The seven
original rows are simple with unique intersections and exclude all
full bridges. The only row longer than the original mean of \(16/7\)
has length four. Its midpoint split covers the original rows. The return
\(1\to2\to3\to4\) crosses the split. A finite search proves
original exclusion by ruling out
every alternative route with distinct rows at the bounded length forced
by the number of row labels.
[Simple rows and covering split](OnlineReachabilityPreservers/FullEightSplitAudit.lean#L50) · [Original full exclusion](OnlineReachabilityPreservers/FullEightSplitAudit.lean#L34) · [Radius-two test](OnlineReachabilityPreservers/FullEightSplitAudit.lean#L65) · [New bridge](OnlineReachabilityPreservers/FullEightSplitAudit.lean#L84) · [Finite search certificate](OnlineReachabilityPreservers/RainbowListSearch.lean#L53).

At any full cutoff \(k\ge7\), the shortened return bound is
\(k-5\). For a bridge of size \(s\ge8\), exclude repeated pairs at
cyclic distances one through three. Among the remaining pairs with
the same parent, choose the smallest linear gap with the river last.
The slot index difference is at most \(s-4\). Its \(s-5\) or fewer interior
steps are forward comparisons on distinct other parents. The order
of the two corners in the repeated parent determines either a
shorter full bridge or a forbidden crossed return. This projects
every bridge through the chosen cutoff. A passing test on the
actual standard degree and path pieces gives an indexed or feasible
literal witness of at least \(M/16\) with both original budgets and
all four frozen caps. The input rows are simple and exclude full
bridges through \(k\), and the mass reaches both positive budgets.
[Crossed return predicate](OnlineReachabilityPreservers/CyclicSplits.lean#L906) · [Projection at the original cutoff](OnlineReachabilityPreservers/CyclicSplits.lean#L1033) · [Standard width test](OnlineReachabilityPreservers/FullReturnRadius.lean#L40) · [Indexed witness](OnlineReachabilityPreservers/FullReturnRadius.lean#L67) · [Literal witness](OnlineReachabilityPreservers/FullReturnRadius.lean#L89).

For a fixed split into simple pieces, a set of labeled incidences covers
all short crossed returns by meeting each return's start or end incidence
on the parent's pieces or either labeled endpoint of a step in the original
pieces. This is equivalent to the absence of those returns after deleting the
set. The comparison between the return endpoints in the pre-split
parent stays fixed. When the split is disjoint and order preserving and
the original family excludes full bridges through \(k\ge7\), applying
this test with radius \(k-5\) preserves that exclusion on the retained pieces.
[Incidence cover](OnlineReachabilityPreservers/FullReturnIncidenceCover.lean#L17)
· [Exact deletion criterion for crossed returns](OnlineReachabilityPreservers/FullReturnIncidenceCover.lean#L30)
· [Preservation at the original cutoff](OnlineReachabilityPreservers/FullReturnIncidenceCover.lean#L63).

Assume simple input excluding full bridges through \(k\ge7\), with mass
at least both positive budgets. At the original factor-four widths,
choose vertex and piece labels fitting those budgets. The quadratic
loss bounds leave at least \(5M/6\) incidences in their rectangle before
erasure. A cover of all crossed returns of at most \(k-5\) steps in the
original pieces, of size at most \(5M/16\), leaves at least \(25M/48\)
incidences in the chosen rectangle. Peeling pays at most \(M/2\) and
gives full exclusion through the original cutoff, retention of at least
\(M/48\), both original budgets and all four original-average caps. The
cover condition is needed when \(M>8\max(n,p)\).
The literal witness has distinct nonempty rows for feasible literal input.
[Rectangle mass](OnlineReachabilityPreservers/FrozenQuadraticTrimming.lean#L426)
· [Cover budget](OnlineReachabilityPreservers/FrozenFullReturnCover.lean#L52)
· [Indexed frozen witness](OnlineReachabilityPreservers/FrozenFullReturnCover.lean#L64)
· [Literal frozen witness](OnlineReachabilityPreservers/FrozenFullReturnCover.lean#L144).

A cover can be chosen after selecting vertex labels \(A\) and piece labels
\(B\) within the original budgets. Test returns only on the retained
rectangle, with parent comparisons on the degree-copied rows before the
path split. Let \(R\) count its original incidences and let \(S\) cover all
its crossed returns of at most \(k-5\) steps. If the positive integer \(r\) satisfies
\(M/r+M|A|/(4n)+M|B|/(4p)+|S|\le R\), the witness keeps at least \(M/r\).
For simple input excluding full bridges through \(k\ge7\) with mass at
least both positive budgets, this gives the same cutoff, both budgets and
all four original-average caps. For feasible literal distinct nonempty
input, \(r\ge8\) yields a distinct nonempty witness with the same bound.
[Rectangle restriction](OnlineReachabilityPreservers/FrozenFullReturnSupportedCover.lean#L13)
· [Supported cover and cost](OnlineReachabilityPreservers/FrozenFullReturnSupportedCover.lean#L32)
· [Indexed witness](OnlineReachabilityPreservers/FrozenFullReturnSupportedCover.lean#L49)
· [Literal witness](OnlineReachabilityPreservers/FrozenFullReturnSupportedCover.lean#L150).

When both original averages are at least eight, rounding the widths
leaves capacity at least \(31M/8\) in each dimension. The two quadratic
charges then give a rectangle of at least \(27M/31\) incidences within
both original budgets. For \(M>8\max(n,p)\), a cover of all crossed
returns of at most \(k-5\) steps in the original pieces can cost up to
\(M/3\). The retained rectangle pays at most \(M/2\) for peeling and
still gives a frozen witness of mass at least \(M/27\). The low-mass
branch needs no cover bound. For simple input excluding full bridges
through \(k\ge7\) with mass at least both positive budgets, both the
indexed and feasible literal versions preserve the cutoff, budgets and
four original-average caps.
[Dense rectangle bound](OnlineReachabilityPreservers/FrozenQuadraticTrimming.lean#L443)
· [One-third cover condition](OnlineReachabilityPreservers/FrozenFullReturnSupportedCover.lean#L167)
· [Indexed witness](OnlineReachabilityPreservers/FrozenFullReturnSupportedCover.lean#L179)
· [Literal witness](OnlineReachabilityPreservers/FrozenFullReturnSupportedCover.lean#L218).

With the standard copied rows and path width \(L=\lfloor4M/p\rfloor\),
a crossed return whose endpoints have distance at most \(b\) along its
parent starts within the first \(b\) positions of the later block.
Erasing those positions in all noninitial blocks costs at most
\(b\sum_i \lfloor|\pi_i|/L\rfloor\). For simple input excluding full
bridges through \(k\ge7\), assume positive budgets and \(M\ge\max(n,p)\).
When \(M>8\max(n,p)\), require every tested return of at most \(k-5\)
steps to have parent span at most \(\lfloor L/3\rfloor\).
The boundary erasure then supplies a cover of size at most \(M/3\).
The low-mass case needs no span premise. The indexed and feasible literal
witnesses retain at least \(M/27\) with both original budgets, all four
original caps and the same cutoff.
[Boundary cost](OnlineReachabilityPreservers/FullReturnBoundaryCover.lean#L30)
· [Endpoint test](OnlineReachabilityPreservers/FullReturnBoundaryCover.lean#L76)
· [Cover from the span test](OnlineReachabilityPreservers/FullReturnBoundaryCover.lean#L122)
· [Indexed witness](OnlineReachabilityPreservers/FullReturnBoundaryCover.lean#L179)
· [Literal witness](OnlineReachabilityPreservers/FullReturnBoundaryCover.lean#L192).

The same width-boundary erasure also repairs half-bridge exclusion.
In the actual comparison graph of the width pieces, test walks from a
later position to an earlier position in another block of the same
parent, within \(\max(0,k-3)\) steps.
For simple half-free input through \(k\ge2\), assume positive budgets
and \(M\ge\max(n,p)\). When \(M>8\max(n,p)\), require the standard degree
copies to exclude half-bridges through \(k\) and all the tested returns
to span at most \(\lfloor L/8\rfloor\) positions of their copied parent.
Erasing the boundary marks then costs at most \(M/8\), and the original
arrival order permits a frozen \(M/32\) witness at the same cutoff.
Both budgets and all four original caps hold for the indexed and feasible
literal versions. The low-mass branch needs neither test.
[Width-walk span test](OnlineReachabilityPreservers/HalfReturnBoundaryCover.lean#L24)
· [Returns after erasure](OnlineReachabilityPreservers/HalfReturnBoundaryCover.lean#L60)
· [Half-bridge preservation](OnlineReachabilityPreservers/HalfReturnBoundaryCover.lean#L94)
· [Indexed witness](OnlineReachabilityPreservers/HalfReturnBoundaryCover.lean#L119)
· [Literal witness](OnlineReachabilityPreservers/HalfReturnBoundaryCover.lean#L188).

For half exclusion, both tests can be confined to the width pieces
inside a selected rectangle after erasure. Keep the original degree
copies and width labels. Reconstruct each parent as the ordered sublist
of copied vertices that survive in its own pieces. Test backward returns
to an earlier degree copy using comparisons in these reconstructed
parents, including comparisons between different pieces of one parent.
Test backward returns across width pieces on the retained comparison
graph, using the original copied parent's order at the endpoints.
Both tests use radius \(\max(0,k-3)\). The half-bridge projection then
preserves the original cutoff on the retained pieces.

For simple input excluding half-bridges through \(k\), with mass \(M\)
at least both positive budgets, let \(R\) be the original width mass
inside supports \(A,B\) and let \(S\) be the certified erased incidences.
If the two tests pass and
\(M/r+M|A|/(4n)+M|B|/(4p)+|S|\le R\) for a positive integer \(r\),
the witness retains at least \(M/r\) with both original budgets and
all four original-average caps. For feasible literal input at \(k\ge2\)
and \(r\ge8\), the witness has distinct nonempty rows.
[Reconstructed parents](OnlineReachabilityPreservers/HalfWidthRectangleRepair.lean#L13)
· [Half exclusion on the retained pieces](OnlineReachabilityPreservers/HalfWidthRectangleRepair.lean#L39)
· [Supported erasure and cost](OnlineReachabilityPreservers/HalfWidthRectangleRepair.lean#L75)
· [Indexed witness](OnlineReachabilityPreservers/HalfWidthRectangleRepair.lean#L94)
· [Literal witness](OnlineReachabilityPreservers/HalfWidthRectangleRepair.lean#L167).

When \(M>8\max(n,p)\), the original widths admit rectangles of mass at
least \(27M/31\) within both budgets. For simple half-free input with
positive budgets, \(M\ge\max(n,p)\), and \(k\ge2\), require such a rectangle whose tested
width walks span at most \(\lfloor L/3\rfloor\) in their original copied
parent. Mark that many initial positions of every noninitial original
block before restricting to the rectangle. Erase the marks in the
rectangle, charging at most \(M/3\) for the entire mark set. The retained pieces have no crossed return
within radius \(\max(0,k-3)\). The degree-return test is on the parents
reconstructed after this erasure, with the same radius. If it passes,
the supported repair preserves the input cutoff, both original budgets
and all four original caps with \(M/27\) retention. The low-mass branch
needs neither test. The feasible literal witness is distinct and nonempty.
[Dense rectangle certificate](OnlineReachabilityPreservers/HalfWidthRectangleBoundary.lean#L13)
· [Indexed short-span repair](OnlineReachabilityPreservers/HalfWidthRectangleBoundary.lean#L31)
· [Literal short-span repair](OnlineReachabilityPreservers/HalfWidthRectangleBoundary.lean#L71).

Refine the standard copied vertices by assigning a colour to each
parent occurrence. A tested crossed return survives exactly when each
corner has a colour consistent with both occurrences at that corner.
Separating a corner on every return of at most \(k-5\) steps preserves
full exclusion through \(k\ge7\) with the same path pieces and all their
incidences. Start from simple input excluding full bridges through
\(k\), with positive budgets and \(M\ge\max(n,p)\). When
\(M>8\max(n,p)\), require a separating colouring with at most \(4n/3\)
occupied vertex copies. The indexed and feasible literal witnesses retain
at least \(M/16\) with both original budgets, the same cutoff and all four
original caps. Low mass requires no colouring.
[Exact return criterion](OnlineReachabilityPreservers/FullReturnCopyColours.lean#L75)
· [Full preservation](OnlineReachabilityPreservers/FullReturnCopyColours.lean#L102)
· [Copy support premise](OnlineReachabilityPreservers/FullReturnCopyColours.lean#L140)
· [Indexed witness](OnlineReachabilityPreservers/FullReturnCopyColours.lean#L153)
· [Literal witness](OnlineReachabilityPreservers/FullReturnCopyColours.lean#L211).

With two colours, a copied vertex outside a chosen exception set uses
a fixed tag across its occurrences. Each exception adds at most one
occupied vertex label. At mean degree at least eight, the standard
degree blocks number at most \(39n/31\), so exceptions on at most
\(7n/93\) copied vertices fit the \(4n/3\) support allowance. If the
binary refinement separates every tested return, it therefore supplies
the support premise for the full \(M/16\) cleaning witness.
[Width budget](OnlineReachabilityPreservers/LocalFrozenCleaning.lean#L1101)
· [Binary copy count](OnlineReachabilityPreservers/FullReturnBinaryCopies.lean#L11)
· [Small exception certificate](OnlineReachabilityPreservers/FullReturnBinaryCopies.lean#L44).

The same radius \(k-5\) works for grouped path splitting at every
full cutoff \(k\ge7\). When every group on the standard copies
fits the original path width, pack whole groups and trim both
supports. For simple input excluding full bridges through \(k\)
with mass at least both positive budgets, the original-width
witness then keeps at least \(M/4\). The original rows can also be
used for the group-size test because the copied comparisons and
their groups project to the original ones. For feasible literal
input the original-row test gives a distinct nonempty witness of
mass at least \(M/8\) with the same cutoff, budgets and four caps.
[Packing](OnlineReachabilityPreservers/FullReturnGroupedCleaning.lean#L14) · [Copied-group test](OnlineReachabilityPreservers/FullReturnGroupedCleaning.lean#L39) · [Original-group test](OnlineReachabilityPreservers/FullReturnGroupedCleaning.lean#L61) · [Literal witness](OnlineReachabilityPreservers/FullReturnGroupedCleaning.lean#L76).

For simple paths excluding full bridges through a cutoff of at least three,
restrict to a set of vertices contained in one reference row. Among the other rows, starts of
consecutive comparisons are distinct. Two comparisons with a shared start
would be parallel or would form a full 3-bridge using the reference row's
comparison between their ends. The starts also avoid the reference row's
first vertex in the restriction, since all other comparisons follow the
reverse order there. This bounds the total restricted excess by
\(2\max(0,|S|-1)\). For \(t\) covering rows, assign every occurring vertex to
one row that contains it. Summing the resulting estimates gives
\(M\le tp+2n\). At most six covering rows put the input within the low-mass
cleaning regime. For positive budgets and mass at least both of them, the
indexed or feasible literal witness retains at least \(M/8\), with the same
cutoff, both budgets and all four original-average caps.
[Restricted excess](OnlineReachabilityPreservers/FullCoveringRow.lean#L142)
· [Mass with covering rows](OnlineReachabilityPreservers/FullCoveringRow.lean#L293)
· [Indexed witness](OnlineReachabilityPreservers/FullCoveringRow.lean#L339)
· [Literal witness](OnlineReachabilityPreservers/FullCoveringRow.lean#L372).

For simple input excluding half bridges through a cutoff of at least three,
assign each occurring vertex to the row of its first occurrence. The
reference comparison between the ends of two other comparisons would be
the final arc on an earlier row, so the same shared-start argument applies
within each assigned vertex set. If there are \(t\) first-occurrence rows,
the mass bound is again \(M\le tp+2n\). With \(t\le6\) and mass reaching
both positive budgets, the witness retains at least \(M/8\) and can exclude
full bridges through any chosen cutoff. This gives a conditional instance
of the comparison in the literal Lemma 39 when a half-bridge maximizer
has such a cover. The feasible literal witness is distinct and nonempty,
and both versions meet the four original-average caps within the original
budgets.
[Shared starts with an earlier row](OnlineReachabilityPreservers/FullCoveringRow.lean#L31)
· [Restricted excess](OnlineReachabilityPreservers/FullCoveringRow.lean#L164)
· [Mass bound](OnlineReachabilityPreservers/FullCoveringRow.lean#L303)
· [Indexed full witness](OnlineReachabilityPreservers/FullCoveringRow.lean#L406)
· [Literal full witness](OnlineReachabilityPreservers/FullCoveringRow.lean#L451).

Both covering-row mass proofs count only nonempty restrictions. Let \(A\)
be the sum, over input rows, of the numbers of assigned vertex sets they
meet. The mass estimate becomes \(M\le A+2n\), since the excess in each
vertex set still contributes at most twice its cardinality. With the same
positive budgets, density, original cutoff of at least three and either
corresponding cover premise, \(A+2n\le8\max(n,p)\) supplies the frozen
\(M/8\) witness. A sufficient condition is that each row meets at most six
assigned sets. The full-input witness retains the original cutoff. The
half-input witness can exclude full bridges through any chosen cutoff.
The literal versions apply to feasible distinct nonempty families.
[Count nonempty restrictions](OnlineReachabilityPreservers/FullCoveringRow.lean#L187)
· [Per-row bound](OnlineReachabilityPreservers/FullCoveringRow.lean#L190)
· [Full mass bound](OnlineReachabilityPreservers/FullCoveringRow.lean#L264)
· [Half mass bound](OnlineReachabilityPreservers/FullCoveringRow.lean#L277)
· [Indexed full input](OnlineReachabilityPreservers/FullCoveringRow.lean#L322)
· [Literal full input](OnlineReachabilityPreservers/FullCoveringRow.lean#L353)
· [Indexed half input](OnlineReachabilityPreservers/FullCoveringRow.lean#L388)
· [Literal half input](OnlineReachabilityPreservers/FullCoveringRow.lean#L421).

For any simple indexed input excluding half or full bridges through a
cutoff of at least three, with a positive path budget, assign each used
vertex to its first row. Keep that whole assigned set on its reference
row. Restrict every other row to at most one representative from that
set. The loss in each set is exactly the sum of the excesses over one
on the nonreference rows. The reference row contributes \(|S|-1\) when
\(S\) is nonempty, so the restricted excess bound gives total loss at most
\(\max(0,|S|-1)\) there. The sets are disjoint, giving a loss of at most
\(n\) overall. All first occurrences remain, and sublists preserve the
same bridge exclusion and original path labels.
[First-occurrence assignment](OnlineReachabilityPreservers/FirstOccurrenceTrimming.lean#L11)
· [Half-input trimming](OnlineReachabilityPreservers/FirstOccurrenceTrimming.lean#L45)
· [Full-input trimming](OnlineReachabilityPreservers/FirstOccurrenceTrimming.lean#L179).

For simple input excluding half bridges through five, suppose two vertices
have the same first row whenever their comparisons occur in both directions
on different rows.
The preceding trimming deletes at least one comparison in each pair. Parallel
comparisons are already forbidden, so the surviving rows have pairwise
intersections of size at most one. For positive budgets and mass \(M\) at
least both budgets, the low-mass construction applies
when \(M\le8\max(n,p)\). Above that threshold the trimmed rows retain
at least \(7M/8\). Their unique intersections protect both splits at
the original widths. Restriction and peeling give an indexed or feasible
literal frozen witness of mass at least \(M/32\), using both original
budgets and all four original-average caps at half cutoff five.
[First-occurrence premise](OnlineReachabilityPreservers/FirstOccurrenceHalfFive.lean#L13)
· [Unique intersections](OnlineReachabilityPreservers/FirstOccurrenceHalfFive.lean#L89)
· [Indexed witness](OnlineReachabilityPreservers/FirstOccurrenceHalfFive.lean#L139)
· [Literal witness](OnlineReachabilityPreservers/FirstOccurrenceHalfFive.lean#L177).

Allow opposite comparisons to cross first-occurrence groups. Let \(S\)
be a set of original incidences containing one of the four endpoints,
with its row label, of each such pair. Use first-occurrence trimming
for the pairs within a group and erase \(S\) for the cross-group pairs.
The resulting rows have unique intersections and total loss at most
\(n+|S|\). For simple input excluding half bridges through five, with
positive budgets and mass at least both of them, the low-mass construction
handles \(M\le8\max(n,p)\). Otherwise require \(8(n+|S|)\le M\) to
retain at least \(7M/8\) before the original-width splits. The resulting
indexed or feasible literal frozen witness retains at least \(M/32\)
with half exclusion through five, both budgets and all four caps.
[Cross-group cover](OnlineReachabilityPreservers/FirstOccurrenceHalfFive.lean#L19)
· [Erasure and incidence loss](OnlineReachabilityPreservers/FirstOccurrenceHalfFive.lean#L26)
· [Indexed witness](OnlineReachabilityPreservers/FirstOccurrenceHalfFive.lean#L108)
· [Literal witness](OnlineReachabilityPreservers/FirstOccurrenceHalfFive.lean#L158).

The loss from opposite-intersection pruning after first-occurrence trimming
can be bounded before trimming. Use the graph of neighboring common vertices
that have opposite orders on two rows. Restrict its original links to endpoints
in different first-occurrence groups and let \(E\) be the number of those links.
The surviving opposite links all cross groups. Each surviving link's endpoints
are joined by a chain of original links within its original interval, so that
chain contains a link across groups. Orient the charge by the two row labels.
Exclusion of parallel comparisons determines those labels, and different surviving
intervals on the same pair of rows cannot share a charged link. Hence the
charges are injective. For a simple family with a positive path budget and
half exclusion through \(k\ge3\), the combined pruning gives unique
intersections, keeps that cutoff and loses at most \(n+E\) incidences.
[Crossing link within an interval](OnlineReachabilityPreservers/CrossGroupOppositeLinks.lean#L23)
· [Graph of cross-group links](OnlineReachabilityPreservers/CrossGroupOppositeLinks.lean#L76)
· [Cardinality bound](OnlineReachabilityPreservers/CrossGroupOppositeLinks.lean#L94)
· [Combined pruning](OnlineReachabilityPreservers/CrossGroupOppositeLinks.lean#L148).

At half cutoff five, the original cross-group link count \(E\) yields a frozen
witness if \(24(n+E)\le11M\) in the range \(M>8\max(n,p)\). The loss bound
leaves at least \(13M/24\) on the unique-intersection sublists before width
splitting and trimming. For simple input with positive budgets and mass at
least both budgets, the witness retains \(M/288\) or more, fits both original
budgets and all four original-average caps, and preserves half-five exclusion.
The same guarantee applies to feasible literal distinct nonempty input and
output. The low-mass branch needs no link bound.
[Unique sublist version](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L702)
· [Indexed cross-group witness](OnlineReachabilityPreservers/CrossGroupFrozenCleaning.lean#L14)
· [Literal cross-group witness](OnlineReachabilityPreservers/CrossGroupFrozenCleaning.lean#L40).

The first-occurrence sublist condition permits a degree-splitting failure.
On an indexed family with twelve vertices, forty-three rows and mass
forty-eight, each occupied first-occurrence group has one vertex. The five
active rows retain the order of the earlier half-five example. The added singleton
rows shift the degree blocks and introduce no comparisons. All half bridges
are excluded in the original family. The degree width is sixteen and the
path width is four. The actual degree split contains a half-five bridge.
The two arcs of its terminal detour project to opposite original
comparisons across groups. The low-mass construction supplies a separate
witness at these budgets.
[Exact widths](OnlineReachabilityPreservers/FirstOccurrenceDegreeSplitAudit.lean#L89)
· [First-occurrence condition](OnlineReachabilityPreservers/FirstOccurrenceDegreeSplitAudit.lean#L100)
· [Cross-group opposites](OnlineReachabilityPreservers/FirstOccurrenceDegreeSplitAudit.lean#L107)
· [Half-five bridge after the degree split](OnlineReachabilityPreservers/FirstOccurrenceDegreeSplitAudit.lean#L115).

The graph radius is sharp for the disjoint split test at every
full cutoff \(k\ge7\). A checked indexed family on \(k\) vertices
and \(k\) labels excludes full bridges at all sizes. The split
preserves the order of each piece, covers every original incidence and passes
the \(k-6\) graph test on the actual pieces. The explicit return
from 1 to \(k-4\) fails the \(k-5\) test. The split pieces contain
a full bridge of size \(k\). The witness audits preservation by a
split, and the general frozen existence question remains open.
[Condition at radius \(k-6\)](OnlineReachabilityPreservers/FullReturnRadiusSharpness.lean#L382) · [Crossing at radius \(k-5\)](OnlineReachabilityPreservers/FullReturnRadiusSharpness.lean#L438) · [Uniform example](OnlineReachabilityPreservers/FullReturnRadiusSharpness.lean#L453).

The full-seven lift also permits packing the original-width path
pieces from components of returns of at most two steps in the
whole copied rows. Each connected group of endpoints must fit
the original length width. This retains at least \(M/4\) at full
cutoff seven with both original budgets and all four original-average
caps, for simple input excluding full bridges through seven and
mass \(M\) at least both positive budgets.
Testing the original row components instead also suffices because
copied components only project inside original ones.
For feasible literal distinct nonempty input, the witness can
be distinct and nonempty with retention at least \(M/8\).
[Packing theorem](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L353) · [Frozen witness on copied components](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L195) · [Original component test](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L215) · [Literal witness](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L230).

The radius-two group condition also works after initial rowwise
deletions. Keep the two original widths and charge the initial
loss together with the radius-two path excess on the restricted
rows. At most \(\lfloor M/3\rfloor\) combined loss gives a
full-seven frozen witness of mass at least \(M/18\) with both
original budgets and all four caps. The simple original input
excludes full bridges through seven, and its mass \(M\) is at
least both positive budgets. The transfer to feasible literal
input gives the same guarantee with distinct nonempty output rows.
[Mass threshold after grouping](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L229) · [Two-thirds restriction](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L252) · [Recomputed excess test](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L275) · [Literal witness](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L316).

In an indexed family on six vertices and nine row labels with
mass nine, the original widths are six and four. The input
excludes full bridges at every size. On the standard copied pieces,
the return \(4\to5\to0\) crosses the consecutive width-four cut of
the long row. The original radius-four component exceeds width four
and every original radius-two component fits that width. The grouped
test gives a full-seven frozen quarter-mass witness with both budgets
and all four original-average caps.
[Original widths](OnlineReachabilityPreservers/FullSevenGroupedAudit.lean#L20) · [Consecutive cut obstruction](OnlineReachabilityPreservers/FullSevenGroupedAudit.lean#L66) · [Radius-two room](OnlineReachabilityPreservers/FullSevenGroupedAudit.lean#L93) · [Radius-four size](OnlineReachabilityPreservers/FullSevenGroupedAudit.lean#L101) · [Frozen witness](OnlineReachabilityPreservers/FullSevenGroupedAudit.lean#L106).

For a two-step return to an earlier vertex of a parent, fix the first
alternative row and the common start vertex on the parent. Under full
exclusion through four, distinct third rows give distinct corners
whose orders agree along the parent and first alternative row.
Lemma 24 applies in an auxiliary arrival order with the parent first.
The number of third rows is at most the number of parent predecessors
and at most the number of first-row successors at the fixed vertex.
Under unique intersections, each third row has exactly one pair of
corners, so counting all witnesses gives the same count.
[Return relation](OnlineReachabilityPreservers/TwoStepReturnMatching.lean#L83) · [Order agreement](OnlineReachabilityPreservers/TwoStepReturnMatching.lean#L90) · [Both cardinality bounds](OnlineReachabilityPreservers/TwoStepReturnMatching.lean#L130) · [Exact witness count with unique intersections](OnlineReachabilityPreservers/TwoStepReturnMatching.lean#L164).

For full-three-free parent rows, assume comparisons lift from the
pieces, the pieces are order convex, and the one-step condition holds.
A two-step return crossing two parent pieces has no original direct
reverse between its two parent corners. The statement refers to the
parent rows immediately before the path split, including vertex labels
from a preceding degree split. If those pieces cover their parents,
each of the three corners is absent from the opposite row of the
return triangle. For full-seven-free parents, disjoint pieces satisfying
the same one-step and convexity conditions preserve full-seven
exclusion if every original two-step return through distinct other
parents has a direct reverse comparison.
[Convex standard width blocks](OnlineReachabilityPreservers/FullSevenReverseComparison.lean#L18) · [No direct reverse](OnlineReachabilityPreservers/FullSevenReverseComparison.lean#L78) · [Corner memberships](OnlineReachabilityPreservers/FullSevenReverseComparison.lean#L168) · [Preservation theorem](OnlineReachabilityPreservers/FullSevenReverseComparison.lean#L213).

When the pieces cover their parents, the one-step condition is
enough to deduce all three absent-corner memberships for an
actual crossed two-step return, including with interleaved pieces.
For disjoint order-preserving covering pieces of full-seven-free
rows, the one-step condition and a check of only these induced
returns on the actual pieces suffice at full cutoff seven. A
sufficient static condition keeps the endpoints of all such induced
returns and direct reversals together. Under full-three exclusion,
the noninduced returns are implied by one or two direct reversals,
so the sets of feasible static width partitions are equal.
[Induced return](OnlineReachabilityPreservers/FullSevenInducedReturns.lean#L14) · [Actual piece test](OnlineReachabilityPreservers/FullSevenInducedReturns.lean#L32) · [Endpoint condition](OnlineReachabilityPreservers/FullSevenInducedReturns.lean#L55) · [Decomposition of links](OnlineReachabilityPreservers/FullSevenInducedReturns.lean#L74) · [Equivalent static partitions](OnlineReachabilityPreservers/FullSevenInducedReturns.lean#L101).

Every set of forward pairs on a nonempty ordered row can be the
exact induced-return link set of a system that excludes all full
bridges and has unique intersections. Each pair uses its own private vertex
and two detour rows. The resulting mass is \(n+4m\) on \(n+m\)
vertices and \(2m+1\) rows, so the construction lies in the low-mass
regime. The links can cross in row order.
[Prescribed links](OnlineReachabilityPreservers/FullSevenArbitraryReturns.lean#L253).

The component test can use the row labels of the return steps.
A comparison is protected if it has a direct reverse or a return
through two distinct other rows. Put its endpoints in the same
part. This rule suffices for full exclusion through any cutoff
up to seven on disjoint order-preserving pieces of parents
with the corresponding full exclusion. At a prescribed width,
a partition respecting these comparisons exists exactly when
the symmetric graph's components on each row fit that width.
These components refine the components from the radius-two
precedence graph.
[Protected comparisons](OnlineReachabilityPreservers/FullSevenPathLinks.lean#L20) · [Full exclusion through seven](OnlineReachabilityPreservers/FullSevenPathLinks.lean#L42) · [Width-bounded partition equivalence](OnlineReachabilityPreservers/FullSevenPathLinks.lean#L88) · [Refinement](OnlineReachabilityPreservers/FullSevenPathLinks.lean#L105).

Width-bounded packing of those groups preserves both mass and
vertex degrees. With the corresponding original full exclusion,
it preserves full exclusion through every chosen cutoff at most
seven. Apply it at the factor-four path width on the standard
degree copies. If the components on those copies fit that width,
the two support trims and frozen peeling give an indexed full-seven
witness retaining at least \(M/4\), with both original budgets and
all four original-average caps. The original input is simple and
full-seven-free, with mass \(M\) at least both positive budgets.
[Group packing](OnlineReachabilityPreservers/FullSevenLinkedCleaning.lean#L14) · [Copied component test](OnlineReachabilityPreservers/FullSevenLinkedCleaning.lean#L33).

An exact projection of each copied row to a simple original row
preserves the labels and comparisons of its returns. The projection
maps the copied component into the original component and is injective
on the copied row, so the original component bounds also give the
same indexed \(M/4\) witness. For feasible distinct nonempty input,
the same original width test gives a distinct nonempty \(M/8\)
witness at full cutoff seven with both original budgets and all
four original-average caps.
[Linked comparison projection](OnlineReachabilityPreservers/FullSevenLinkedCleaning.lean#L57) · [Component size comparison](OnlineReachabilityPreservers/FullSevenLinkedCleaning.lean#L73) · [Original component test](OnlineReachabilityPreservers/FullSevenLinkedCleaning.lean#L101) · [Literal witness](OnlineReachabilityPreservers/FullSevenLinkedCleaning.lean#L125).

If the union of row comparisons excludes directed triangles, including
triangles with repeated row labels, the protected links form a matching
on every row. This gives the indexed
\(M/4\) and distinct nonempty \(M/8\) full-seven witnesses, within both
budgets and all four original-average caps. If a set of deleted
incidences removes every directed comparison triangle and has actual
charge at most \(M/3\), the original widths and the quadratic trimming
bound give an \(M/14\) witness under either convention. The original
simple input excludes full bridges through seven. The original budgets
are positive and \(M\ge n\). In the indexed case require \(M\ge p\), which
follows from nonempty input in the literal case.
[Matching bound](OnlineReachabilityPreservers/FullSevenTriangleFreeLinks.lean#L26)
· [Indexed witness](OnlineReachabilityPreservers/FullSevenTriangleFreeLinks.lean#L59)
· [Literal witness](OnlineReachabilityPreservers/FullSevenTriangleFreeLinks.lean#L75)
· [Indexed erasure](OnlineReachabilityPreservers/FullSevenTriangleErasure.lean#L52)
· [Literal erasure](OnlineReachabilityPreservers/FullSevenTriangleErasure.lean#L76).

In the dense case, a separate full-seven construction synchronizes
opposite cuts and trims the path pieces before splitting degrees.
The existing all-size construction covers low mass. On simple full-seven
input, only directed triangles supported by three distinct rows have
to be excluded. The indexed and distinct nonempty witnesses both
retain at least \(M/8\) with the two original budgets and all four caps.
Erasing at most \(2M/7\) actual original incidences to eliminate the
three-row triangles gives the same caps and \(M/232\) retention. The
original budgets are positive and \(M\ge n\). Indexed input requires
\(M\ge p\), which follows from nonempty literal rows.
[Preservation with synchronized cuts](OnlineReachabilityPreservers/FullSevenSynchronizedTriangles.lean#L13)
· [Indexed witness](OnlineReachabilityPreservers/FullSevenSynchronizedCleaning.lean#L26)
· [Literal witness](OnlineReachabilityPreservers/FullSevenSynchronizedCleaning.lean#L39)
· [Indexed erasure](OnlineReachabilityPreservers/FullSevenSynchronizedCleaning.lean#L54)
· [Literal erasure](OnlineReachabilityPreservers/FullSevenSynchronizedCleaning.lean#L69).

For any finite cutoff \(k\ge7\), the same construction applies when
all closed comparison chains of three to \(k-4\) steps with distinct
row labels are excluded. This is the earlier three-row triangle
condition at \(k=7\). Under both conventions the resulting family fits
both original budgets, all four original caps and full exclusion
through \(k\). With no initial deletion it retains \(M/8\). An initial
erasure of actual incidence mass at most \(2M/7\) that removes the
chains gives retention \(M/232\). The original simple full-free input
has positive budgets and \(M\ge n\), and the indexed input has \(M\ge p\).
[General comparison condition](OnlineReachabilityPreservers/SynchronizedDistinctRowCycles.lean#L11)
· [Preservation](OnlineReachabilityPreservers/SynchronizedDistinctRowCycles.lean#L42)
· [Indexed witness](OnlineReachabilityPreservers/SynchronizedFullCleaning.lean#L170)
· [Literal witness](OnlineReachabilityPreservers/SynchronizedFullCleaning.lean#L190)
· [Indexed erasure](OnlineReachabilityPreservers/SynchronizedFullCleaning.lean#L207)
· [Literal erasure](OnlineReachabilityPreservers/SynchronizedFullCleaning.lean#L239).

For simple input excluding full bridges through \(k\ge7\), a cover
of all crossed returns through radius \(k-5\) on synchronized width
pieces suffices. Charge at most one fifth of the original incidence
mass. The resulting \(M/104\) witness fits both positive original budgets
and all four original-average caps. The indexed input has \(M\ge\max(n,p)\).
The distinct nonempty input has \(M\ge n\) and gives a distinct nonempty
witness. The theorem takes the cover as input.
[Cover condition](OnlineReachabilityPreservers/SynchronizedFullReturnErasure.lean#L12)
· [Indexed witness](OnlineReachabilityPreservers/SynchronizedFullReturnErasure.lean#L183)
· [Literal witness](OnlineReachabilityPreservers/SynchronizedFullReturnErasure.lean#L216).

The synchronized cover can be supplied by assigning each actual cut
its own nonnegative integer margin. Mark up to that many packed ranks
ending at the cut's left-hand rank on the same row. The sum of
all margins bounds the number of distinct erased incidences. If each
actual crossed return through radius \(k-5\) has an endpoint in one
window and the margin sum is at most \(M/5\), this gives the
\(M/104\) witnesses above. A common margin \(m\) also suffices
when \(10m\le\lfloor4M/p\rfloor\) and the packed-rank span of each
actual crossed return at that radius is at most \(m\).
[Endpoint test](OnlineReachabilityPreservers/SynchronizedRankBoundaryCover.lean#L85)
· [Individual margins](OnlineReachabilityPreservers/SynchronizedRankBoundaryCover.lean#L196)
· [Common margin](OnlineReachabilityPreservers/SynchronizedRankBoundaryCover.lean#L216).

The same window certificate works for any selection of cuts in the
packed ranks, with \(31|C|\le16p\) and every resulting piece bounded
by \(\lfloor4M/p\rfloor\). Test the crossed returns on those pieces
and keep the \(M/5\) window charge. Both conventions yield the full
\(M/104\) witnesses at the same original averages. Whether suitable
cuts and margins always exist remains open.
[Indexed window witness](OnlineReachabilityPreservers/SynchronizedRankBoundaryCover.lean#L247)
· [Distinct nonempty window witness](OnlineReachabilityPreservers/SynchronizedRankBoundaryCover.lean#L274).

At full cutoff seven it suffices to test the retained opposite
comparisons and two types of crossed two-step returns. In a
bridge created by the split, two detour arcs with the same
parent have their other endpoints strictly inside the original
return interval. If an arc and the river project to the same
parent, the river's comparison lies strictly inside the arc in
the original order and a return crosses at one end.
Separated pieces pass the two-step tests when every crossed
two-step return has span at most two in the original order. With
the same positive budgets, cut count and width bounds, an erasure
of at most \(M/5\) actual incidences passing all three tests gives
the \(M/104\) witnesses with all four original-average caps.
[Projection through seven](OnlineReachabilityPreservers/CyclicSplits.lean#L1505) · [Original-span criterion](OnlineReachabilityPreservers/CyclicSplits.lean#L1306) · [Erasure test](OnlineReachabilityPreservers/FullSevenReturnErasure.lean#L13) · [Indexed witness](OnlineReachabilityPreservers/FullSevenReturnErasure.lean#L51) · [Distinct nonempty witness](OnlineReachabilityPreservers/FullSevenReturnErasure.lean#L79).

With five vertices and seven indexed rows, the first two rows
`[0,1,2,3,4]` and `[4,0]` carry all seven incidences. There are no
full bridges at any size. The path width is four. The protected
group of vertex 0 in the first row has size two, and the broad
radius-two group at the same vertex has size five. All the protected
groups fit and give the indexed frozen witness at full cutoff seven.
[Input and full exclusion](OnlineReachabilityPreservers/FullSevenPathLinkAudit.lean#L25) · [Exact group sizes](OnlineReachabilityPreservers/FullSevenPathLinkAudit.lean#L77) · [Width test](OnlineReachabilityPreservers/FullSevenPathLinkAudit.lean#L86) · [Frozen witness](OnlineReachabilityPreservers/FullSevenPathLinkAudit.lean#L99).

At half cutoff four, a [balanced midpoint split with no valid arrival permutation](OnlineReachabilityPreservers/HalfFourSplitOrderAudit.lean#L103)
starts from a half-free indexed family with uniform degree two and mean
length \(7/2\). Its sole length-six path splits into two length-three
pieces. The split system has a 3-bridge and a 4-bridge imposing opposite
relative arrival constraints on one piece and one unchanged row.
A [separate witness](OnlineReachabilityPreservers/HalfFourSplitOrderAudit.lean#L118)
fits the original budgets and caps.

At full cutoff six, [output-average cleaning](OnlineReachabilityPreservers/LocalAverageCleaning.lean)
starts at the unrestricted maximum over indexed simple paths. It retains
at least \(M/392\) of the maximizing mass \(M\), keeps both budgets, and
meets all four factor-four caps around the cleaned witness's own averages.
The same construction preserves half exclusion through six for an input
that also excludes full bridges through four and whose mass is at least
both positive budgets.

For simple nonempty input with positive starting budgets, mass
at least the vertex budget and mean row length at most sixteen, the
integer crop charge gives an indexed original-average witness at half
cutoff five. It also gives the distinct nonempty witness from distinct
nonempty input. Both retain \(M/288\), preserve the two budgets, and
enforce all four original caps.
[Charge inequality](OnlineReachabilityPreservers/FrozenHalfFiveMeanLength.lean#L100)
· [Indexed original averages](OnlineReachabilityPreservers/FrozenHalfFiveMeanLength.lean#L151)
· [Literal original averages](OnlineReachabilityPreservers/FrozenHalfFiveMeanLength.lean#L164).

An indexed witness may also start with some empty row labels.
The pruning credit uses the count of nonempty rows, and the integer
lower length charge uses the full row budget. The sufficient test
keeps both budgets and all four original caps with mass at least
\(M/288\). Distinct nonempty input at mean length from seventeen
through twenty satisfies the test and gives a distinct nonempty witness.
[Indexed original-average witness](OnlineReachabilityPreservers/FrozenHalfFiveMeanLength.lean#L181)
· [Distinct nonempty witness](OnlineReachabilityPreservers/FrozenHalfFiveMeanLength.lean#L195).

When the opposite-pruned width splits are admissible at the given
half cutoff, a strict surplus over the integer peeling charge suffices.
Repeat the surviving positive block to obtain \(M/8\) within both old
budgets and all four original caps. At half cutoff five, simple
nonempty input has enough pruning credit under
\(124aMp+4p^2<27M^2+54Mp\), where \(a=\lfloor(M-1)/(4p)\rfloor\).
The distinct nonempty version takes the simpler sufficient condition
\(M>5p\) and \(620ap\le135M+266p\), including mean lengths
\([82/5,20]\) and \([21,24]\).
[Positive crop margin](OnlineReachabilityPreservers/HalfFivePositiveCrop.lean#L13)
· [Half-five quadratic test](OnlineReachabilityPreservers/HalfFivePositiveCrop.lean#L73)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfFivePositiveCrop.lean#L125).

Each odd sum of original degree and pruned start count strengthens
the mass bound by one incidence in the doubled count. For simple
indexed input at half-five with positive budgets and \(M\ge n,p\),
let \(T\) be the sum of \(M\), the number of nonempty rows and the
number of these odd sums. The test \(4T^2+124MC<62MT\) uses the
exact integer peeling charge \(C\). Having at least \(3M/40\) odd
original degrees gives a simpler input-only test, also for distinct
nonempty output from distinct nonempty input. Both keep both original
budgets, all four original caps, and mass at least \(M/8\).
[Pruning with vertex parity](OnlineReachabilityPreservers/HalfFivePruningParity.lean#L38)
· [Original odd degrees](OnlineReachabilityPreservers/HalfFivePruningParity.lean#L63)
· [Exact half-five charge test](OnlineReachabilityPreservers/HalfFivePruningParity.lean#L173)
· [Distinct nonempty odd-degree witness](OnlineReachabilityPreservers/HalfFivePruningParity.lean#L189).

At half cutoffs of at least three, each omitted incidence can be
charged within its group of rows having the same terminal later
reverse partner. Rounding separately increases or preserves the
credit used by the exact half-five charge test. The test requires
simple input, positive budgets at most \(M\), and a strict surplus
over the charge. It counts nonempty original rows in the indexed
case and uses \(p\) for distinct nonempty input, giving distinct
nonempty output. Both conclusions keep both budgets, all four
original caps, and at least \(M/8\) incidences.
[Pruning within partner groups](OnlineReachabilityPreservers/OppositePruningComponents.lean#L156)
· [Comparison with vertex rounding](OnlineReachabilityPreservers/OppositePruningComponents.lean#L192)
· [Indexed charge test](OnlineReachabilityPreservers/OppositePruningComponents.lean#L227)
· [Distinct nonempty charge test](OnlineReachabilityPreservers/OppositePruningComponents.lean#L244).

For simple input at half cutoffs of at least three, each omitted
incidence at a vertex pairs with a different retained incidence. These pairs form a matching
of reverse-partner comparisons, with pruned path starts excluded.
A minimum vertex cover and a maximum matching have equal sizes because
comparisons go from earlier rows to their unique later partners.
For supplied covers of total size \(B\), the pruned mass satisfies
\(K+B\ge M\). At half cutoff five, use \(T=2\max(0,M-B)\) in the strict
integer charge test \(4T^2+124MC<62MT\). Simple input with positive
budgets at most \(M\) then gives a witness retaining at least \(M/8\),
with both original budgets and all four original caps. Distinct
nonempty input gives distinct nonempty output.
[Matching for omitted incidences](OnlineReachabilityPreservers/OppositePruningMatching.lean#L25)
· [Cover and matching equality](OnlineReachabilityPreservers/OppositePruningMatching.lean#L79)
· [Mass bound from covers](OnlineReachabilityPreservers/OppositePruningMatching.lean#L89)
· [Indexed cover test](OnlineReachabilityPreservers/OppositePruningMatching.lean#L117)
· [Distinct nonempty cover test](OnlineReachabilityPreservers/OppositePruningMatching.lean#L137).

A regular path family with any common integer degree and row
length at least two can exclude full bridges at every prescribed
finite cutoff. Disjoint copies preserve the exact regularity. When
both original averages are at most 128 and both budgets are
sufficiently large for the cutoff, this gives an original-average
witness with both original budgets and at least \(M/8\) incidences.
The original rows are distinct, nonempty, simple, half-two-free and
have mass \(M\ge n\). The witness excludes full bridges through the
prescribed finite cutoff and has distinct nonempty simple rows.
[Exact regularity](OnlineReachabilityPreservers/RegularBridgeFreePaths.lean#L147)
· [Repeated family](OnlineReachabilityPreservers/RepeatedRegularPaths.lean#L140)
· [Bounded-average witness](OnlineReachabilityPreservers/RepeatedRegularPaths.lean#L242).

For any finite cutoff and common row length at least two, a finite
family may have a prescribed common vertex degree. The two side
counts use the same positive multiplier. The rows are distinct,
nonempty and simple and exclude all full bridges through the cutoff.
[Incidence girth](OnlineReachabilityPreservers/BiregularBridgeFreePaths.lean#L107)
· [Prescribed degree and row length](OnlineReachabilityPreservers/BiregularBridgeFreePaths.lean#L141).

With path length \(w\ge2\) and vertex degree \(d\ge1\), increasing
coordinate fibers give a full-bridge-free family at every cutoff on
exactly \(w^d\) vertices and \(d w^{d-1}\) rows. Repeat one grid when
it fits both original budgets and the mass and its regular values
meet the four caps. The result has mass between \(M/8\) and \(M\).
For supported budgets one can take \(d=\lceil M/(4n)\rceil\) and
\(w=\max(2,\lceil M/(4p)\rceil)\). If both means are bounded by
\(C\), the condition \(g^{g+1}\le\min(n,p)\), for
\(g=\max(2,\lceil C/4\rceil)\), suffices at every cutoff.
[Coordinate fibers](OnlineReachabilityPreservers/CoordinateFiberPaths.lean#L165)
· [Compatible grid](OnlineReachabilityPreservers/CoordinateFiberPaths.lean#L235)
· [Rounded dimensions](OnlineReachabilityPreservers/CoordinateFiberPaths.lean#L261)
· [Cutoff-independent threshold](OnlineReachabilityPreservers/CoordinateFiberPaths.lean#L303).

The common upper bound on the two input means may be any fixed
natural number. The threshold on both original budgets can depend on
that bound and the finite cutoff. The output fits both budgets and
all four original caps, has mass from \(M/8\) to \(M\), and is full-free
through the selected cutoff. The input conditions are the same as for
the bound 128 above.
[Rectangular block packing](OnlineReachabilityPreservers/RepeatedRegularPaths.lean#L154)
· [Arbitrary bounded input means](OnlineReachabilityPreservers/BoundedMeansFullCleaning.lean#L40).

For any \(k\ge2\) and positive budgets, let
\(D=\max(\lfloor M/n\rfloor,\lfloor M/p\rfloor)\). Under
\(M\ge8\max(n,p)\) and \(8(D+1)^{2k-1}\le\max(n,p)\), there is a
distinct nonempty simple full-free witness through \(k\) that fits both
budgets and all four original-average caps. It has mass from \(M/4\) to
\(M\). The two alternatives for each side of the maximal incidence
graph allow the walk ball to be compared to the larger budget.
[Both incidence mass bounds](OnlineReachabilityPreservers/HighGirthDegreePacking.lean#L230)
· [Original-average witness](OnlineReachabilityPreservers/HighGirthOriginalCaps.lean#L74).

Writing \(d=\lfloor M/n\rfloor\), \(w=\lfloor M/p\rfloor\) and
\(B=(dw+1)^{k-1}\), the same witness exists under either
\(8wB\le n\) or \(8dB\le p\), with the same density and cutoff conditions.
The deficient endpoints lie on the opposite side, so the relevant
walks are odd. After the initial step, the \(k-1\) rounds can either keep
the endpoint or advance by two steps with at most \(dw\) choices.
At \(k=7\), for example, \(n=2^{71}\), \(p=2^{67}\), and \(M=2^{74}\)
satisfy the separate-cap criterion while the maximum-degree budget
condition above fails.
[Degree-capped construction with separate limits](OnlineReachabilityPreservers/HighGirthDegreePacking.lean#L248)
· [Original-average witness](OnlineReachabilityPreservers/HighGirthOriginalCaps.lean#L93).

The prime moment construction also gives both original budgets and
all four starting caps without the walk-ball condition. Let
\(d=\lceil M/(4n)\rceil\), \(w=\lceil M/(4p)\rceil\) and
\(r=\min(k,w)\). For positive budgets, \(k\ge2\), and
\(M\ge8\max(n,p)\), suppose
\(w(2\max(d,w))^{r-1}\le n\) and
\(d(2\max(d,w))^{r-1}\le p\). Choose a prime \(q\) between the larger
integer lower width and twice that width. Restrict the moment rows
to the first \(w\) layers and \(d\) slopes, keeping every intercept.
The regular block uses \(wq^{r-1}\) vertices and \(dq^{r-1}\) rows
with degree \(d\) and length \(w\). Disjoint copies satisfy the
caps and retain mass from \(M/8\) to \(M\). If \(k\ge w\) then
every bridge is excluded. For instance \(n=p=2^{11}\),
\(M=2^{15}\), and \(k=7\) satisfy the moment bound, with the two
budget inequalities at equality. The alternating walk-ball
condition does not apply at these counts.
[Rectangular moment rows](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L557)
· [Frozen caps with an explicit budget test](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L118)
· [Full exclusion at every size](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L132).

Counting distinct slopes further lowers the moment rank to
\(r=\min(k,w,d)\) under the same density and budget conditions.
The same guarantees follow from
\(w(2\max(d,w))^{r-1}\le n\) and
\(d(2\max(d,w))^{r-1}\le p\). Using \(r=\min(w,d)\) gives one
witness for every cutoff. For \(n=128\), \(p=32\), \(M=1024\)
and \(k=7\), the rounded lower widths are \(d=2\) and \(w=8\).
The new two budget tests hold at equality, and the previous
layer-only rank seven does not give a fitting block.
[Slope support in a bridge](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L541)
· [Finite cutoff](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L155)
· [All cutoffs](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L171).

Let \(D=\max(d,w)\) and \(f=(d-1)!\). The determinant argument
allows the bound \(Q=\min(2D,1+f\lceil(D-1)/f\rceil)\) on the
residue modulus. Use \(wQ^{r-1}\le n\) and \(dQ^{r-1}\le p\)
with \(r=\min(k,w,d)\), or \(r=\min(w,d)\) for an all-size witness.
The density, mass, simplicity, distinctness, budget and frozen-cap
conditions are the same as for prime moduli. At \(n=729\), \(p=243\),
\(M=8748\), the lower widths are \(d=3,w=9\) and \(Q=9\).
Both budget tests hold at equality for \(r=3\). Every prime large
enough for the nine layers is at least eleven and fails that fit test.
[Rectangular rows over a residue ring](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L507)
· [Bound a compatible modulus](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L243)
· [Finite cutoff](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L270)
· [All cutoffs](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L288).

Over a field of order \(q=b^e\), with \(b\) prime and \(e\ge1\),
encode the layers in a basis over the prime subfield. Each coordinate
increases from zero to \(b-1\) before the next starts. For a selected
set of forward increments containing the first step, the coordinate
where that step begins grows by a positive amount at most \(b-1\).
The selected sum therefore survives even in small characteristic.
For rounded original lower widths \(d=\lceil M/(4n)\rceil\) and
\(w=\lceil M/(4p)\rceil\), the same moment block fits when
\(d\le b^e\), \(w\le e(b-1)+1\), \(wq^{r-1}\le n\) and
\(dq^{r-1}\le p\). Its rank is \(r=\min(k,w,d)\) for exclusion through
\(k\ge2\), or \(r=\min(w,d)\) for exclusion at every size. With positive
budgets and \(M\ge8\max(n,p)\), it gives at least \(M/8\) and all four
original caps. At \((n,p,M)=(48,64,768)\), the four-element field fits
both budgets exactly, with mass \(192\). The coprime residue method
needs a modulus of at least five for these four slopes, which needs
at least 75 vertices and 100 paths at rank three.
[Prime-power field rows](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L625)
· [Finite cutoff](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L336)
· [All-size exclusion](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L355).

The width bound \(e(b-1)+1\) is exact for the separating layer
encoding used here. Chevalley–Warning gives a nonempty zero-sum
subset of adjacent increments whenever their number exceeds
\(e(b-1)\). Starting the layer sequence at the first chosen increment
then violates the required separation test. The upper bound concerns
this encoding condition and leaves other constructions open.
[Exact layer capacity](OnlineReachabilityPreservers/MomentLayerCapacity.lean#L123).

For complete indexed moment blocks with two unit-separated slopes,
a nonseparating encoding gives an actual full bridge. The family
has one row for every slope and intercept tuple. Different labels
can represent identical lists when the encoding is constant.
Take a minimal
nonempty zero-sum set of increments. Use one slope on its selected
steps and the river slope in the intervening gaps. The gap row
differs from the river because the selected prefix is nonzero,
and its first moment multiplies that prefix by the unit slope
difference. The resulting ordered detour avoids the river.
Shortening repeated row labels gives a bridge. Consequently every
width above \(e(b-1)+1\) gives a bridge over the field of order \(b^e\)
whenever there are at least two distinct slopes and rank at least
two. With rank at least \(\min(w,d)\), where \(w\) is the width and
\(d\ge2\) is the slope count, the field bound is the exact all-size
threshold for complete moment blocks.
[Actual bridge](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L834)
· [Field obstruction](OnlineReachabilityPreservers/MomentLayerCapacity.lean#L132)
· [Exact threshold for moment blocks](OnlineReachabilityPreservers/MomentLayerCapacity.lean#L151).

Through cutoff five, the first arc's slope can repeat on the third
or fourth arc, with at most one repetition. Rows of the same slope
sharing a vertex coincide, so consecutive arcs have different slopes.
The layer condition then needs to separate one increment or the
sum of the increments on two disjoint intervals. The cubic graph
\(x\mapsto(x,x^3)\) in characteristic two separates both. For four
distinct parameters, a zero first-coordinate sum forces the
fourth to be the sum of the first three. The cubic sum then
factors as the product of their three pairwise differences.
A linear equivalence takes the pair of coordinates over the field
of order \(2^e\) into the field of order \(q=2^{2e}\).
This gives \(w\le2^e\) layers and \(d\le q\) slopes. For the
rounded starting lower caps and \(2\le k\le5\), set
\(r=\min(k,w,d)\). The tests \(wq^{r-1}\le n\) and \(dq^{r-1}\le p\)
keep at least \(M/8\) when the budgets are positive and
\(M\ge8\max(n,p)\), with all four original-average caps and
full exclusion through \(k\).
At \(q=64\), eight layers and 64 slopes give a rank-four block
of mass \(134{,}217{,}728\) that fits both budgets exactly at
\(n=2{,}097{,}152\), \(p=16{,}777{,}216\), and \(M=536{,}870{,}912\).
The complete indexed moment blocks over this field allow at most
seven layers for all-size exclusion. An eligible residue modulus for
the same widths and rank needs a larger block.
[Bounded layer test](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L444)
· [Binary cubic moment block](OnlineReachabilityPreservers/BinaryCubicMomentRows.lean#L12)
· [Original-average witness](OnlineReachabilityPreservers/BinaryCubicMomentRows.lean#L28).

For any \(s\ge1\), use the first \(s\) odd powers of each
layer parameter over the field of order \(2^e\). In a bridge
through \(2\le k\le2s+1\), the selected nonconsecutive arcs of the
first slope have at most \(2s\) distinct endpoints, an even
positive number. If the selected advances vanish, the odd
power sums of the endpoints vanish. Repeated squaring gives
the even power sums, and power zero vanishes by even
cardinality. The Vandermonde matrix on the distinct endpoints
would then force the vector of ones to vanish. Transporting
these coordinates to the field of order \(q=2^{se}\) allows
\(w\le 2^e\) layers and \(d\le q\) slopes. The block and the
original-average witness use the same rank and fit conditions
as the cubic case. The two-coordinate result remains the
\(s=2\) specialization.

For \(s=3\), \(e=4\) and \(k=7\), take \(w=16\), \(d=4096\),
\(n=2^{76}\), \(p=2^{84}\) and \(M=2^{90}\). The rank-seven
block fits both budgets at equality and has mass \(M/4\).
Complete indexed blocks over this field with at least two
distinct slopes allow at most 13 layers for all-size exclusion.
A unit-gap residue modulus
with the same widths and rank needs a larger block.
[Odd-power separation](OnlineReachabilityPreservers/BinaryOddMomentRows.lean#L54)
· [Regular construction](OnlineReachabilityPreservers/BinaryOddMomentRows.lean#L79)
· [All original caps](OnlineReachabilityPreservers/BinaryOddMomentRows.lean#L124).

In a complete moment block with at least two distinct slopes and
unit slope differences, failure of the finite layer test produces a
bridge within the same cutoff. The moment rank need only be at least
two for this direction. At rank at least \(\min(k,w,d)\), the test
characterizes full exclusion through cutoff \(k\).
[Bounded bridge](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L850)
· [Equivalence](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L883).

In characteristic two the finite test excludes zero sums on every
nonempty even set of at most \(k\) layer indices. Pairing consecutive
members of such a set in sorted order gives the selected arcs for
one direction. For the other direction, the nonconsecutive selected
arcs have disjoint endpoints. Through \(k\ge2s\), any two distinct
\(s\)-subsets with the same sum would give a forbidden zero sum on
their symmetric difference. Thus \(\binom{w}{s}\le q\) for every
complete binary moment block over a field of order \(q\) with at
least two distinct slopes, rank at least two and full exclusion
through \(k\ge2s\). For example, at
cutoff seven over the field of order 4096, there can be at most
30 layers. This bound applies to complete moment blocks.
[Even-set test](OnlineReachabilityPreservers/BinaryMomentLayerCapacity.lean#L14)
· [Subset-sum injection](OnlineReachabilityPreservers/BinaryMomentLayerCapacity.lean#L94)
· [Packing bound](OnlineReachabilityPreservers/BinaryMomentLayerCapacity.lean#L132).

For positive even \(e\), the field of order \(2^e\) has exact
layer capacity \(e+2\) through cutoff \(e+1\). The encoding uses
zero, the \(e\) basis vectors over the two-element field, and their
sum. A zero sum that includes the last vector must include every
basis vector. An even nonempty zero sum therefore uses all
\(e+2\) layers. For the upper bound, take \(e+3\) layers and add a
parity coordinate to the linear map on their binary subset vectors.
The kernel has dimension at least two. Each nonzero kernel vector
would have even support larger than \(e+1\), so it omits exactly one
coordinate. Adding two distinct such vectors gives a forbidden
nonzero vector of support at most two. With at least two distinct
slopes and sufficient rank, this also gives the exact width of
complete indexed moment blocks at cutoff \(e+1\).
[Exact layer capacity](OnlineReachabilityPreservers/BinaryParityMomentRows.lean#L211)
· [Exact block width](OnlineReachabilityPreservers/BinaryParityMomentRows.lean#L233).

For \(2\le k\le e+1\), use at most \(e+2\) layers and \(2^e\)
slopes. The regular construction needs rank at least two and at
least \(\min(k,w,d)\). The frozen witness takes \(w,d\) from the
original lower caps, so \(w,d\ge2\) under the density hypothesis
and \(\min(k,w,d)\) is a valid rank. When the two dimensions fit
the positive budgets and \(M\ge8\max(n,p)\), the witness keeps
all four original caps and incidence mass between \(M/8\) and \(M\).
For \(e=6\), eight layers and 64 slopes at rank seven fit
\(n=2^{39}\), \(p=2^{42}\), and \(M=2^{47}\). Both dimensions
fit at equality, and the witness has mass \(2^{45}=M/4\).
Complete indexed blocks over this field with at least two
distinct slopes admit at most seven layers for all-size
exclusion, with equality at sufficient rank.
[Regular block](OnlineReachabilityPreservers/BinaryParityMomentRows.lean#L248)
· [Original-average witness](OnlineReachabilityPreservers/BinaryParityMomentRows.lean#L275).

Another all-size construction uses just the first two slope
coordinates. For layer count \(w\ge2\) and slope count \(d\ge1\),
take a prime \(q>wd^2\) and slopes from zero through \(d-1\).
Any bridge advances monotonically in the layer index. Its
first and second slope-moment sums agree with the river sums
modulo \(q\). All four sums are below \(q\), so the equalities
hold over the integers. The weighted sum of squared differences
from the river slope is zero. Each arc has a positive layer
increment, so every arc uses the river slope. The first arc
shares a vertex with the river, and its slope and intersection
determine the same row. This contradicts the bridge definition.

The block has constant length \(w\), constant degree \(d\),
\(wq^2\) vertices and \(dq^2\) rows. For positive original budgets
and \(M\ge8\max(n,p)\), take \(w,d\) to be the rounded original
lower widths. The two fit tests give all four original-average
caps, full exclusion at every size, and mass in \([M/8,M]\).
Bertrand's postulate gives an explicit polynomial fit test
using \((2wd^2)^2\) in place of \(q^2\).

For the specified-prime test, take \(w=d=16\), \(q=4099\),
\(n=p=16q^2\) and \(M=1024q^2\). Both budget fit inequalities
hold at equality, and the block has mass \(M/4\).
An earlier field construction at the same width and degree
using rank 16 requires scale at least \(17^{15}\) over a prime
field. The new fit condition gives a separate sufficient regime
for all-size cleaning.
[All-size regular block](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L1026)
· [Frozen caps with a given prime](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L381)
· [Polynomial fit test](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L410).

The two integer sums can use a single residue coordinate. Set
\(B=wd+1\) and encode slope \(s\) as \(s+Bs^2\). For layer count
\(w\ge2\), if \(q>w(d+Bd^2)\), neither the arc sum nor the river sum
wraps modulo \(q\). Each first-moment sum is below \(B\).
Reducing the integer equality modulo \(B\) recovers the first
moments, and subtracting them recovers the second moments.
The same variance calculation then excludes every full bridge.
Adjacent layers differ by one, so distinct slopes distinguish rows
also over composite moduli. The block uses \(wq\) vertices and \(dq\)
distinct nonempty simple rows of length \(w\), with degree \(d\).

For positive budgets and \(M\ge8\max(n,p)\), use the rounded
original lower widths and the explicit modulus \(q=1+w(d+Bd^2)\).
If \(wq\le n\) and \(dq\le p\), the resulting all-size witness
meets all four original-average caps and keeps mass in \([M/8,M]\).
At \(w=d=16\), the composite modulus is \(q=1{,}052{,}929=17\cdot61{,}937\).
The budgets \(n=p=16q\) fit at equality for \(M=1024q\), and the
regular block itself has mass \(M/4\). The two-coordinate
specified-prime test at these widths needs scale greater than \(4096^2\).
[One-coordinate regular block](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L1211)
· [Exact original caps at the packed modulus](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L435).

For positive budgets and \(M\ge8\max(n,p)\), the single inequality
\(M^6\le128n^4p^3\) implies both one-coordinate fit tests. Indeed
\(8pw\le3M\) and \(8nd\le3M\) for the two rounded lower widths,
and the explicit modulus is at most \(2w^2d^3\) since \(w,d\ge2\).
Thus the stated density condition supplies both budgets, all four
original caps and an all-size full witness of mass at least \(M/8\).
This gives a sufficient starting-mass scale \(n^{2/3}p^{1/2}\).
[Explicit density condition](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L489).

A different one-coordinate regular block uses \(d\) slopes on a sphere
in an integer box with \(h\) digits from \(0\) to \(a-1\). It is available
when \(d(h(a-1)^2+1)\le a^h\). For \(w\ge2\) layers, a weighted sum
along a bridge has total weight at most \(w-1\), so radix
\(B=(w-1)(a-1)+1\) prevents carries.
The modulus \(q=B^h\) also prevents wrapping. A bridge would make the
river slope a weighted mean of vectors of the same squared norm, forcing
each positively weighted slope to agree with the river's. The block has
\(wq\) vertices, \(dq\) distinct simple rows of width \(w\), degree \(d\),
and full exclusion at every size.

For positive budgets and \(M\ge8\max(n,p)\), take \(w,d\) to be the
rounded original lower widths. If \(wq\le n\) and \(dq\le p\),
the all-size full witness has both budgets, all four original caps,
and mass in \([M/8,M]\). This condition adds a range of feasible
budgets. The unrestricted cleaning claim remains open.
[Weighted-mean construction](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L1170)
· [Digit-sphere block](OnlineReachabilityPreservers/BehrendSlopeRows.lean#L100)
· [Witness at the original averages](OnlineReachabilityPreservers/BehrendSlopeRows.lean#L151).

The alphabet choice can be absorbed into the budget test. For
\(r\ge1\) choose \(h=r+2\) and a power of two \(a\) with
\(hd\le a^r\le2^rhd\). Then \(d(h(a-1)^2+1)\le a^h\), and
\(q^r\le F=((w-1)^r\,2^rhd)^h\). Thus \(w^rF\le n^r\) and
\(d^rF\le p^r\) suffice for the same all-size full witness,
with all four original caps and mass in \([M/8,M]\) in the dense regime.
If the input mean length is at most \(4W\), the single condition
\((4W)^r ((W-1)^r\,2^rh(4W))^h p^h\le n^{2r+2}\) also suffices.
The specific hypotheses still leave unrestricted cleaning open.
[Alphabet choice](OnlineReachabilityPreservers/BehrendSlopeRows.lean#L183)
· [Power tests](OnlineReachabilityPreservers/BehrendSlopeRows.lean#L238)
· [Bounded-mean budget condition](OnlineReachabilityPreservers/BehrendSlopeRows.lean#L266).



At half cutoff five, [output-average cleaning](OnlineReachabilityPreservers/HalfFiveAverageCleaning.lean)
holds for arbitrary simple half-five-free input of mass at least both
positive budgets and for the unrestricted indexed maximum at every pair
of positive budgets. The witness retains at least \(M/392\) within both
original budgets and meets all four caps relative to its own averages.
Pruning produces unique intersections, so the two width splits preserve
half-five exclusion after both supports are restricted.

[Literal output-average cleaning](OnlineReachabilityPreservers/OutputAverageDistinctCleaning.lean)
covers the feasible distinct nonempty path maximum at cutoff four in
either mode, half cutoff five, and full cutoff six. It gives both budgets,
all four caps relative to the output averages, and at least \(M/7056\).
A short row in the indexed witness bounds its mean length by four. In
that case a single spanning row or a uniform directed bipartite family
replaces the indexed witness within both original budgets. When all
indexed witness rows have length at least two they are already distinct.

[Output-average cleaning for each small cutoff](OnlineReachabilityPreservers/OutputAverageShortCleaning.lean)
covers half cutoffs through five and full cutoffs through six at every
positive indexed maximum. It covers the corresponding feasible literal
maxima of distinct nonempty paths from cutoff two. The retention factors
are \(M/392\) and \(M/7056\), respectively. Both models meet both
budgets and all four caps relative to the output averages.


The [weak uniformization argument](https://eccc.weizmann.ac.il/report/2005/095/)
of Alon, Newman, Shen, Tardos and Vereshchagin gives a
subsequence-based indexed output-average guarantee at arbitrary
cutoffs. Start with simple paths already excluding the chosen
half or full bridges through the cutoff, with positive incidence
mass \(M\). Refine a set of
incidences along its two projections. Each step thresholds fiber
sizes and retains at least half of the surviving incidences.
A pair of steps bounds the next exponent by
\(\lfloor a/2\rfloor+3\) when the current bound is \(a\). The extracted set keeps at least
\(M/[4(1+\lfloor\log_2 M\rfloor)^2]\), with each maximum fiber
size at most 64 times the mean over occupied fibers.

Peeling at one 256th of the two resulting width bounds costs at
most half of the extracted mass. The witness fits both original
budgets, preserves the given bridge exclusion at its cutoff, and
satisfies all four output-average bounds with factor 256. It keeps
at least \(M/[8(1+\lfloor\log_2 M\rfloor)^2]\) in the indexed
convention. For distinct nonempty input, cutoff at least two,
positive budgets and \(M\ge n\), the distinct witness keeps at
least \(M/[9216(1+\lfloor\log_2 M\rfloor)^2]\). A short surviving
row bounds the total mass in terms of the path budget and permits
a uniform full-free replacement. The general constant-retention
factor-four conclusion stays open in the remaining cases.
[Projection refinement](OnlineReachabilityPreservers/UniformSubfamilyCleaning.lean#L164)
· [Indexed witness](OnlineReachabilityPreservers/UniformSubfamilyCleaning.lean#L260)
· [Distinct nonempty witness](OnlineReachabilityPreservers/UniformSubfamilyCleaning.lean#L420).

The density-maximizing incidence rectangle has squared mass divided
by support product at least that of the initial rectangle. Its
one-sided density comparisons bound the clipping loss. Intersecting
the two clipped subsets retains at least three quarters of the
maximizer's mass. A second optimum over the clipped incidences has
both lower caps at four fifteenths of its own means and retains
at least \(67/125\) of the first rectangle's mass. When both means
of the first rectangle are at least 100, it also has both upper
caps at \(15/4\) of its own means.
[Maximum and clipping](OnlineReachabilityPreservers/DensityRectangleCleaning.lean#L226)
· [Relative caps in one rectangle](OnlineReachabilityPreservers/DensityRectangleCleaning.lean#L436).

For a nonempty incidence set with both weak upper caps at factor 64
and both means at least 25,600, the residual extraction gives pieces
disjoint on both supports with total mass at least \(T/131072\).
Each removal costs at most 65,536 times the mass it retains, and each
surviving mean is at least \(1/512\) of the corresponding starting
mean. Pooling one pair of geometric bins of ratio \(16/15\) gives
factor-four caps with mass at least \(T/2^{33}\).
With the earlier weak refinement, a nonempty input of mass \(M\)
either obeys the bound \(102400(1+\lfloor\log_2 M\rfloor)^2\)
times the size of one of its occupied supports or retains an incidence
subset with both factor-four caps and mass at least
\(M/[2^{35}(1+\lfloor\log_2 M\rfloor)^2]\).
[Disjoint extraction](OnlineReachabilityPreservers/DensityRectanglePacking.lean#L192)
· [Pooling](OnlineReachabilityPreservers/DensityRectanglePacking.lean#L360)
· [Incidence alternatives](OnlineReachabilityPreservers/DensityRectanglePacking.lean#L518).

The incidence transfer preserves exact mass, occupied support sizes,
and the input mode and cutoff. Give a target mass \(M\) and a region
of mass in \([M/C,M]\) whose means are at least 25,600. If every row
and vertex fiber is at most 64 times its corresponding mean, copies of
one extracted block give retention \(M/(1024C)\). When \(M\) is
the input mass, weak refinement supplies \(C=4(1+\lfloor\log_2 M\rfloor)^2\).
Repeated singletons or one spanning path handle the low-mean cases.
For all positive input masses the indexed theorem retains at least
\(M/[102400(1+\lfloor\log_2 M\rfloor)^2]\). The distinct theorem
assumes positive budgets, distinct nonempty input and cutoff at least
two. It pays a further factor of 18 and retains all mass when \(M<n\).
The witness meets all four bounds at its own averages, including
when the input maximizes mass for its own exclusion mode. The general
constant-retention and half-to-full benchmark claims remain open.
[Exact occupied supports](OnlineReachabilityPreservers/DensityRectanglePathCleaning.lean#L13)
· [Copies from one weakly capped region](OnlineReachabilityPreservers/DensityRectanglePathCleaning.lean#L127)
· [Indexed witness](OnlineReachabilityPreservers/DensityRectanglePathCleaning.lean#L220)
· [Distinct witness](OnlineReachabilityPreservers/DensityRectanglePathCleaning.lean#L310).

For either exclusion mode and its given cutoff, repeating a factor-four
block on disjoint labels preserves both output averages. A fitting
block with each mean at least the corresponding target mean divided by
\(C\) gives a witness of mass in \([M/(2C),M]\). More generally, a
finite collection of factor-four blocks admissible at the same cutoff
and in the same mode, with total mass in \([M/C,M]\) and summed support
sizes within both original budgets, gives a witness of mass in
\([M/(8C),M]\). Where every supplied block has distinct nonempty rows,
the construction gives distinct nonempty rows. This is conditional
on a block or collection and leaves the general retention claim open.
[Copy preservation](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L84)
· [Single-block witness](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L135)
· [Selection criterion](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L164)
· [Criterion for a collection of blocks](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L207).

One fitting simple block with all four bounds at the starting averages
and positive mass at most \(M\) suffices for a witness of mass in
\([M/8,M]\). Repeat the block on disjoint labels. Every degree and row
length keeps its original bound, and the bridge mode and cutoff are
preserved. At an indexed maximum the ceiling follows by padding a
single copy and comparing with the maximum. General existence of the
positive block remains open.
[Preserve both sets of caps](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L11)
· [Original-average repetition](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L243)
· [Reduction at an indexed maximum](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L286).

For positive reference budgets at most \(M\), assume a simple
admissible family of mass at most \(M\) satisfies both original upper
caps on arbitrary finite ambient labels. A fitting rectangle need only
exceed the rounded peeling charge, with rates
\(\lfloor(M-1)/(4n)\rfloor\) per vertex and \(\lfloor(M-1)/(4p)\rfloor\)
per row. Peeling gives a positive block with the four original caps.
Repetition gives mass in \([M/8,M]\), both budgets and the original
mode and cutoff. The distinct nonempty version assumes \(M>4p\) and
cutoff at least two. The real-valued test implies the rounded test.
For an indexed input on the given \(n\) vertex labels and \(p\) row
labels, clipping lengths and then degrees also suffices. The two
successive losses plus the rounded peeling charge for all those labels,
including unused ones, must sum to less than the input mass. For
simple indexed input at cutoff at least three in either mode, the
budget-only test bounds the length loss by half-two exclusion and the
subsequent degree loss by half-three exclusion on the shortened rows.
It yields the same retention when its strict inequality holds. General
existence of a suitable rectangle remains open.
[Real-valued peeling margin](OnlineReachabilityPreservers/FrozenCappedRectanglePositiveMargin.lean#L67)
· [Rounded peeling margin](OnlineReachabilityPreservers/FrozenCappedRectanglePositiveMargin.lean#L16)
· [Distinct nonempty witness](OnlineReachabilityPreservers/FrozenCappedRectanglePositiveMargin.lean#L85)
· [Exact clipping loss](OnlineReachabilityPreservers/FrozenCappedRectanglePositiveMargin.lean#L138)
· [Budget-only clipping test](OnlineReachabilityPreservers/FrozenCappedRectanglePositiveMargin.lean#L186).

For a chosen row and vertex support, an integral incidence flow checks
whether simultaneous clipping can pay its rounded peeling charge. A cut
charges the row cap for each omitted row, the degree cap for each omitted
label, and counts the incidences in the retained rectangle. The minimum
of these charges is the exact maximum mass that capped sublists can keep.
A positive margin gives an original-average witness with at least \(M/8\)
under both budgets and at the starting cutoff. For simple input rows, when the
whole-input test fails and both averages are at least eight, the weighted
complement bound identifies a small set of rows and labels incident to
over half the input mass.
[Exact clipping criterion](OnlineReachabilityPreservers/FrozenIncidenceCutCleaning.lean#L373)
· [Indexed witness](OnlineReachabilityPreservers/FrozenIncidenceCutCleaning.lean#L565)
· [Distinct nonempty witness](OnlineReachabilityPreservers/FrozenIncidenceCutCleaning.lean#L617)
· [Small complement when the test fails](OnlineReachabilityPreservers/FrozenIncidenceCutCleaning.lean#L677).

At a minimum cut, an optimal selection keeps every incidence in the
retained rectangle and fills each omitted row and label to its cap
using incidences across the cut. The retained rectangle satisfies both
original upper caps before clipping. A positive rounded margin in any
of the three occupied rectangles of the optimal selection gives the same
\(M/8\) guarantee. When both starting averages are at least eight,
omitting at least \(2/29\) of either original budget suffices.
[Tight cut](OnlineReachabilityPreservers/FrozenIncidenceCutCleaning.lean#L408)
· [Bounds on the four sides](OnlineReachabilityPreservers/FrozenIncidenceCutCleaning.lean#L433)
· [Saturated low-capacity cut](OnlineReachabilityPreservers/FrozenIncidenceCutCleaning.lean#L696)
· [Rectangle margin](OnlineReachabilityPreservers/FrozenIncidenceCutCleaning.lean#L733)
· [Sufficient omission fraction](OnlineReachabilityPreservers/FrozenIncidenceCutCleaning.lean#L809).

The logarithmic-square loss of the factor-256 indexed witness has the
correct order for fixed-factor subsequence deletion on full-bridge-free
systems. For a positive number
\(t\) of levels, take a disjoint union of regular profiles indexed by
\(0\le i,j<t\). Profile \((i,j)\) has row length \(2^{i+1}\) and
vertex degree \(2^j\). Copies of the two-moment construction make every
profile have equal mass \(P=2^{2t}q^2\), with a common prime
\(2^{3t}<q\le2^{3t+1}\). A nonzero surviving profile forces the two
common scales to be at most \(c\) times its respective original widths.
The original row and vertex counts separately bound its surviving mass
using the two upper caps. The smallest surviving index in each coordinate
then gives two geometric upper bounds whose minimum sums to at most
\(16Pc^2\). The input has mass \(M=t^2P\) and
\(1+\lfloor\log_2 M\rfloor\le13t\). The theorem gives distinct nonempty
simple rows, full exclusion at every size, and both input budgets at
most \(M\). Every subsequence selection with factor-\(c\) caps has mass
at most \(2704c^2 M/(1+\lfloor\log_2 M\rfloor)^2\). The scales may
be the output means, the input means, or any other common scales.
The deletion keeps the original row and vertex identities, up to relabeling.
For these same inputs, repeating the first dyadic width and degree that
reach the respective starting averages gives a uniform replacement on
no more vertices or paths. It has mass exactly \(M\), distinct nonempty
simple paths, and excludes full bridges of every size. All four
factor-four bounds hold at both the starting and replacement averages.
The general constant-retention existence claims remain open.
[Geometric profile bound](OnlineReachabilityPreservers/FullBridgeSublistObstruction.lean#L74)
· [Full-free lower instance](OnlineReachabilityPreservers/FullBridgeSublistObstruction.lean#L680)
· [Equal-mass replacement](OnlineReachabilityPreservers/FullBridgeSublistObstruction.lean#L421).



[Output-average full component cleaning](OnlineReachabilityPreservers/IncreasingFullAverageCleaning.lean)
retains at least \(M/523\) with both original budgets and all four caps
relative to the output averages. At a cutoff of at least three, it applies
to simple full-bridge-free input through that cutoff with mass at least
both positive budgets, provided each precedence component excludes full
bridges at every size. When the cutoff covers the smaller budget, it
applies at the unrestricted indexed maximum and the output excludes every
full bridge. The [literal transfer](OnlineReachabilityPreservers/OutputAverageDistinctCleaning.lean)
gives the corresponding feasible literal maximum with distinct nonempty
rows and retention \(M/9414\). It also gives a literal witness under the
finite full component condition at the input cutoff.

An opposite-neighbor link joins consecutive common vertices of two
oppositely ordered paths. In an input excluding full bridges through size
three, a simple cycle of \(r\) links produces a full bridge of size at most
\(r\). At full cutoff \(k\ge3\), every cycle has length greater than \(k\).
The existing pruning charges each removed incidence to a distinct link
using half exclusion through size two. With full exclusion at every size,
the link graph is a forest and the loss is at most \(n-1\) for \(n>0\).
[Cycle bound](OnlineReachabilityPreservers/OppositeLinkForest.lean#L331)
· [Finite cutoff](OnlineReachabilityPreservers/OppositeLinkForest.lean#L410)
· [Charge in half mode](OnlineReachabilityPreservers/OppositeLinkForest.lean#L468)
· [Pruning bound](OnlineReachabilityPreservers/OppositeLinkForest.lean#L528).

For simple paths with full exclusion through six or half exclusion through
four, let \(E\) count these links. If \(M\ge8E\) and the mass \(M\) is
at least both positive budgets, there is a cleaned family within both
budgets with the input's cutoff and bridge mode, all four original-average
caps, and mass at least \(M/32\).
[Full cutoff six](OnlineReachabilityPreservers/ContiguousSixCleaning.lean#L136)
· [Half cutoff four](OnlineReachabilityPreservers/ContiguousHalfCleaning.lean#L340).

For an input excluding full bridges at every size, the same size-six
cleaning conclusion holds at every mass at least both positive budgets.
The lower-mass case uses explicit witnesses. The larger-mass case uses the
forest bound and the original cap widths.
[All-size input](OnlineReachabilityPreservers/ContiguousSixCleaning.lean#L151).

The [common-order deletion](OnlineReachabilityPreservers/OfflineBridgeConverse.lean#L209)
also yields [cleaning with full exclusion at every size](OnlineReachabilityPreservers/FullBridgeCleaning.lean#L37)
for input that excludes every full bridge and has mass \(M\) at least
both positive budgets. It meets the two budgets and all four original
caps with retention \(M/32\) when \(M\le8\max(n,p)\) or \(24n\le M\).
In the latter range, deleting at most \(3n\) incidences leaves at least
seven eighths of the original mass and a common order. The resulting
precedence graph allows both width splits at any cutoff. The output
excludes every full bridge by its path budget.

The [stronger deletion bound](OnlineReachabilityPreservers/OfflineBridgeConverse.lean#L209)
removes at most two incidences per vertex. If \(M>8\max(n,p)\), the retained
mass \(K\) is at least \(3M/4\). For either support, the original width cuts
expand the budget by a factor at most \((31M+8K)/(31M)\). With the sparse
witness in the other range, the [all-mass theorem](OnlineReachabilityPreservers/FullBridgeCleaning.lean#L271)
gives a cleaned system excluding every full bridge, with at least \(M/40\),
both original budgets, and all four original-average caps. Its input
excludes every full bridge and has mass at least both positive budgets.

At a specified finite full cutoff \(k\), each precedence component can
be handled on its own if it excludes all full bridges locally. For
example, [at most \(k\) rows with strict steps inside a component](OnlineReachabilityPreservers/OfflineBridgeConverse.lean#L292)
give all-size local exclusion, because the river and chain use distinct
rows. At each elimination, a remaining component of maximal condensation
rank supplies a [vertex with at most two outgoing rows](OnlineReachabilityPreservers/OfflineBridgeConverse.lean#L221).
The [finite-cutoff cleaning theorem](OnlineReachabilityPreservers/FullBridgeCleaning.lean#L203)
uses this deletion bound to meet both original budgets and all four
original-average caps while retaining \(M/40\).

[After rowwise deletions](OnlineReachabilityPreservers/FullBridgeCleaning.lean#L218), the same local all-size premise
can be checked on the surviving precedence components. If the deletions
cost at most \(M/28\), a further loss of at most two incidences per
vertex still permits frozen cleaning at the original finite cutoff,
retaining at least \(M/128\). The original budgets and all four
original-average caps hold. The [row-count test](OnlineReachabilityPreservers/FullBridgeCleaning.lean#L250)
is one sufficient way to certify the surviving components.

Every bridge corner belongs to two distinct original rows with internal
steps in its component. The [corner count](OnlineReachabilityPreservers/FullBridgeComponentSupports.lean#L39)
therefore gives another bound on the size of a local bridge. The
[mixed support theorem](OnlineReachabilityPreservers/FullBridgeComponentSupports.lean#L96)
accepts either at most \(k\) internal rows or at most \(k\) vertices
shared by two such rows in each component. The choice is independent
across components.

The [oversized component visit theorem](OnlineReachabilityPreservers/FullBridgeComponentSupports.lean#L269)
applies when neither original support bound fits in some components.
These visits retain their first vertex and lose only their excess over
one. At loss at most \(M/28\), the surviving graph gives the same
\(M/128\) frozen guarantee through the original finite full cutoff.

For half-bridge exclusion through size three, the
[opposite-link graph has no triangles](OnlineReachabilityPreservers/OppositeLinkForest.lean#L576).
Each link joins consecutive common vertices of two paths that traverse
them in opposite orders. The [two-link property](OnlineReachabilityPreservers/OppositeLinkForest.lean#L620)
puts the intermediate vertex on any path that contains both distinct endpoints.
At cutoff four, the [four-cycle exclusion](OnlineReachabilityPreservers/OppositeLinkForest.lean#L793)
uses that property to compare the last arcs in competing detours. It
shows that [every cycle has length at least five](OnlineReachabilityPreservers/OppositeLinkForest.lean#L846).

Under half-bridge exclusion through five, every cycle of consecutive
opposite links has length at least six. If no row contains all five
vertices of a putative five-cycle, no row can contain four, by the
two-link property. A gap in the latest row used by the links yields
a detour of at most four steps using earlier rows only. Consecutive
repeated labels can be compressed to a single step. If one row contains
all five vertices, choose a sink whose two neighbors are higher in that
row. A comparison in the spanning row and the complementary detour
give two bridges requiring opposite arrival orders at the sink. The
complementary detour uses at most one spanning-row comparison and
compressing repeated labels keeps its final arc.
[Spanning-row reduction](OnlineReachabilityPreservers/HalfFiveOppositeCycles.lean#L161) · [Five-cycle exclusion](OnlineReachabilityPreservers/HalfFiveOppositeCycles.lean#L566) · [All cycle lengths](OnlineReachabilityPreservers/HalfFiveOppositeCycles.lean#L575).

With full-three exclusion and half-six exclusion, opposite links have no
cycle of length at most six. In a half-six-free family, an opposite
six-cycle is enough to infer a full three-bridge.
[Cycle length](OnlineReachabilityPreservers/HalfSixFullThreeOppositeLinks.lean#L336)
· [Full three-bridge](OnlineReachabilityPreservers/HalfSixFullThreeOppositeLinks.lean#L368).

For such half-six families with full-three exclusion, the opposite-link
bound \(E\le wn\) holds at any integer \(w\) with \(n<(w+1)w^2\).
If the input rows are simple, both budgets are positive,
\(M\ge\max(n,p)\), and \(24wn\le11M\), a cleaned witness retains at
least \(M/288\) with both budgets and all four starting-average caps.
For distinct nonempty input rows, \(M\ge p\) follows from nonemptiness
and the witness is distinct and nonempty.
[Opposite-link count](OnlineReachabilityPreservers/OppositeLinkDensitySix.lean#L53)
· [Indexed cleaning](OnlineReachabilityPreservers/OppositeLinkDensitySix.lean#L78)
· [Literal cleaning](OnlineReachabilityPreservers/OppositeLinkDensitySix.lean#L90).

For simple half-six-free rows whose strict comparison graph has no directed
triangle, opposite pruning retains at least \(3M/4\) of the original
incidences. This condition allows full three-bridges and applies to the
union of comparisons from all rows. The two width splits on the pruned
input preserve half-six exclusion. With positive budgets
and \(M\ge\max(n,p)\), the output retains at least \(M/8\) within the
original budgets and all four original-average caps. With distinct
nonempty input, \(M\ge n\) suffices and the output is distinct and
nonempty.
[Pruning mass](OnlineReachabilityPreservers/HalfSixComparisonTriangles.lean#L186)
· [Both width splits](OnlineReachabilityPreservers/HalfSixComparisonTriangles.lean#L132)
· [Indexed cleaning](OnlineReachabilityPreservers/HalfSixComparisonTriangles.lean#L213)
· [Literal cleaning](OnlineReachabilityPreservers/HalfSixComparisonTriangles.lean#L244).

In the original-width construction, unique intersections can coexist
with failure of either individual split at half cutoff six. Distinct
nonempty simple indexed rows exclude half-bridges at every cutoff before
the splits. One example with \(M=16,n=16,p=8\) creates a new bridge using
only vertex copying at width four. The other, with \(M=25,n=p=12\),
creates one using only a contiguous row cut at width eight. Both
outputs still exclude half-bridges through five. These examples concern
split preservation. The unrestricted existential statement is open.
[First example's unique intersections](OnlineReachabilityPreservers/HalfSixUniqueSplitAudit.lean#L129)
· [First exact widths](OnlineReachabilityPreservers/HalfSixUniqueSplitAudit.lean#L134)
· [Vertex-copy obstruction](OnlineReachabilityPreservers/HalfSixUniqueSplitAudit.lean#L148)
· [No path cut](OnlineReachabilityPreservers/HalfSixUniqueSplitAudit.lean#L233)
· [Second example's unique intersections](OnlineReachabilityPreservers/HalfSixUniqueSplitAudit.lean#L185)
· [Second exact widths](OnlineReachabilityPreservers/HalfSixUniqueSplitAudit.lean#L190)
· [Path-cut obstruction](OnlineReachabilityPreservers/HalfSixUniqueSplitAudit.lean#L205)
· [No vertex copy](OnlineReachabilityPreservers/HalfSixUniqueSplitAudit.lean#L236).

For disjoint path pieces kept in parent arrival order, assume every
retained reverse comparison keeps its two endpoints in one piece of
the opposite parent. If the original paths exclude half bridges through
six and full bridges through three, any new half-six bridge uses two
pieces of one parent as its third arc and its river. In that parent's
original order the river lies strictly inside the third arc. The
right-hand two-step return ends on a piece arriving before the river,
so excluding just those right-hand returns is sufficient for half-six
exclusion even for interleaving pieces. The five-row example starts
fully bridge-free at every size. Splitting its long row
`[2,0,5,3]` into `[2,3]` and `[0,5]` creates a nested half-six bridge
while keeping all original incidences.
[Nested-river projection](OnlineReachabilityPreservers/CyclicSplits.lean#L1651)
· [Earlier right-return test](OnlineReachabilityPreservers/CyclicSplits.lean#L1670)
· [Either-direction nested test](OnlineReachabilityPreservers/CyclicSplits.lean#L1704)
· [Original exclusion](OnlineReachabilityPreservers/HalfSixNestedRiverAudit.lean#L39)
· [Split satisfies the other hypotheses](OnlineReachabilityPreservers/HalfSixNestedRiverAudit.lean#L57)
· [Created bridge](OnlineReachabilityPreservers/HalfSixNestedRiverAudit.lean#L78).

For a fitted opposite-safe partition with full-three and half-six
exclusion in the original rows, a nested right return can be broken
at the terminal of its river piece or at the same vertex in its
earlier final arc. A cover chooses at least one of those incidences
for every candidate. Its exact erasure loss counts each occupied
incidence once. The two left endpoints can be fixed to the first
vertex of the outer piece and the immediate predecessor of the river
terminal in the inner piece. In an all-size full-free input with
two nested rivers, the returns use the same final-arc incidence.
One erasure keeps 21 of the 22 incidences and restores half-six exclusion.
When a supplied packing fits both original budgets and upper widths,
a charge for this cover and the quarter-width peeling costs gives
a witness regular at its own averages with the specified retention.
[Boundary rank test](OnlineReachabilityPreservers/HalfSixNestedTerminalCover.lean#L47)
· [Cheaper endpoint cover](OnlineReachabilityPreservers/HalfSixNestedTerminalCover.lean#L141)
· [Exact cover erasure](OnlineReachabilityPreservers/HalfSixNestedTerminalCover.lean#L284)
· [Output-average caps](OnlineReachabilityPreservers/HalfSixNestedTerminalCover.lean#L304)
· [One shared return incidence](OnlineReachabilityPreservers/HalfSixNestedTerminalCoverAudit.lean#L114)
· [Retain 21 incidences](OnlineReachabilityPreservers/HalfSixNestedTerminalCoverAudit.lean#L164).

Under the same split assumptions and original half-six exclusion, the
original paths can contain full three-bridges. If a new half-six
bridge has two pieces projecting to the same parent, it either gives one
of three explicit original full three-bridges on its projected rows, or
has the strictly nested river described above. Each of the three
projected alternatives repeats a parent that participates in that
original three-bridge. Keeping at most one nonempty piece on every
row participating in an original full three-bridge therefore leaves
only the earlier nested right-return test. Other rows may have
interleaving pieces.
[Three projected alternatives](OnlineReachabilityPreservers/CyclicSplits.lean#L1622)
· [Keep three-bridge rows in one piece](OnlineReachabilityPreservers/CyclicSplits.lean#L1813).

A retained simple partner-unique half-six-free family that uses at most one
quarter of its original path budget can be packed with path width
\(L=\lfloor3M/p\rfloor\). Assume the supplied rows participating in an
original full three-bridge have length at most \(L\). Such rows keep
one piece, even while other paths are cut. A nested right-return final
incidence charges a distinct original incidence, namely the end of
the last arc of a directed two-step return whose final row arrives
before the row carrying the comparison that closes the triangle.
If \(E\) counts those original incidences, \(64E\le M\) and
\(8Dn\le9M\) for an input degree cap \(D\) pay for the output-average
bounds. Here \(M\) is the mass of the retained input and \(p\le M\).
The indexed witness retains at least \(M/64\) within both original
budgets. When \(0<n\le M\) and \(p\le n^2\), a distinct nonempty
witness retains at least \(M/1152\).
[Keep short rows intact](OnlineReachabilityPreservers/HalfFiveLocalPartnerCleaning.lean#L484)
· [Erase with intact three-bridge rows](OnlineReachabilityPreservers/HalfSixNestedTerminalCover.lean#L258)
· [Construct the candidate packing](OnlineReachabilityPreservers/HalfSixShortThreeRowsTerminalPacking.lean#L165)
· [Charge to original incidences](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L271)
· [Indexed output caps](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L951)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1262).

The original return count can be restricted further to triangles
whose closing row exceeds \(L\). The closing row of any new nested
return has two distinct nonempty pieces. The packing allows at most
one nonempty piece per original row of length at most \(L\). The same
injection into original final-arc incidences therefore charges only
returns with a longer closing row. With the other hypotheses above,
the restricted count suffices for both the indexed \(M/64\) and
distinct nonempty \(M/1152\) guarantees.
[Record each intact short row](OnlineReachabilityPreservers/HalfSixShortThreeRowsTerminalPacking.lean#L138)
· [Restrict the original charge](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L257)
· [Indexed output caps](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L931)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1239).

Keep at most one nonempty piece for each original full three-bridge
river and first arc, and for a final arc that arrives before its
first arc. In the repeated second and fifth arc positions, the half-six
piece bridge has its final arc before its river. This places the
original final arc before its first arc. With the protected rows
fitting \(L=\lfloor3M/p\rfloor\), the same return charge, budgets, and
output-average caps give indexed \(M/64\) and distinct nonempty
\(M/1152\) witnesses under the respective existing hypotheses.

[Role-sensitive projection](OnlineReachabilityPreservers/CyclicSplits.lean#L1782)
· [Terminal cover erasure](OnlineReachabilityPreservers/HalfSixNestedTerminalCover.lean#L231)
· [Role-sensitive packing](OnlineReachabilityPreservers/HalfSixShortThreeRowsTerminalPacking.lean#L93)
· [Indexed output caps](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L653)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L972).

Only the two relevant corners of each protected bridge comparison
have to stay in the same piece. Mark these corners on their original
rows. If the union of the whole aligned chunks meeting the marks on
each row fits the width, the packing keeps those corners together
and can split the rest of an overlong row. The original return charge
still applies because rows within the width stay intact. The other
premises, both budgets, all four output-average caps, and the retention
guarantees \(M/64\) and \(M/1152\) are the same for the respective forms.

[Keep the necessary bridge corners together](OnlineReachabilityPreservers/CyclicSplits.lean#L1722)
· [Marked vertices and their aligned chunks](OnlineReachabilityPreservers/HalfFiveLocalPartnerCleaning.lean#L341)
· [Terminal cover with corner protection](OnlineReachabilityPreservers/HalfSixNestedTerminalCover.lean#L200)
· [Packing of protected corners](OnlineReachabilityPreservers/HalfSixShortThreeRowsTerminalPacking.lean#L27)
· [Indexed output caps](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L907)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L999).

The original closing comparison of a nested return needs two
predecessors in its closing row. Count an earlier return terminal
only if one of its overlong closing rows has those predecessors.
Several qualifying triangles can share one charged terminal.
The same \(M/64\) charge allowance now applies to this smaller original set.

[Original interior terminal set](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L208)
· [Project the terminal charge](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L228)
· [Indexed output caps](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L678)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1025).

A cover can choose either the closing-row incidence or the
final-arc incidence for each original interior return on an overlong
closing row. Each occupied original incidence lifts to at most one
piece, so the erasure costs at most the size of the chosen cover.
One closing incidence can cover several returns with different final
arcs. The same \(M/64\) allowance applies to the cover, and the
retention guarantees and output-average caps stay in force.

[Original interior return pair](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L48)
· [Lift the original terminal cover](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L187)
· [Indexed output caps](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L703)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1052).

The positive packing width \(L\) may instead be chosen directly. Write
\(C=\lfloor L/2\rfloor+1\). There are at most \(r\) short pieces
and at most \(\lfloor M/C\rfloor\) longer pieces. Thus the path
budget fits when \(r+\lfloor M/C\rfloor\le p\). Apply the same
combined charge and linked-component conditions at the chosen width.

[Chosen-width indexed result](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L806)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1158).

Each nonempty short piece already uses one incidence. For
\(B=\min(r,M)\) and \(C=\lfloor L/2\rfloor+1\), the nonempty
piece count is at most \(Q=B+\lfloor(M-B)/C\rfloor\).
With \(Q\le p\), charge the peel on a vertex set \(A\)
containing all original occupied labels. The combined budget is
\(64E+16(D|A|+LQ)\le63M\), where \(E\) counts the supplied
cover of earlier interior return pairs on overlong rows, or the
cover formed from the per-terminal minima. The output retains
at least \(M/64\), or \(M/1152\) in the distinct nonempty form,
with both budgets and all four output-average caps.

[Peeling on a covering support](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L143)
· [Nonempty piece bound](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L283)
· [Indexed result with a supplied cover](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L830)
· [Indexed result with terminal minima](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L881)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1183).

The original incidence mask can hit corner links as well as
nested terminal pairs. Omit a required corner link if one endpoint
is in the mask on its supporting row. Pack the remaining linked
components with the aligned opposite chunks. The same mask must
meet every earlier interior return pair on an overlong row. Its
pullback covers the nested terminals and removes every occupied
incidence marked by the mask. Each marked original incidence
is charged at most once. For mask size \(E\), the occupied
row bound and the combined budget \(64E+16(D|A|+LQ)\le63M\)
give both retention guarantees and all four output-average caps.

[Cohabitation after erasure](OnlineReachabilityPreservers/HalfSixNestedTerminalCover.lean#L158)
· [Packing the surviving corner links](OnlineReachabilityPreservers/HalfSixShortThreeRowsTerminalPacking.lean#L208)
· [Lift an original mask](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L159)
· [Indexed single-mask result](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L855)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1210).

When different rows share at most one vertex, consecutive blocks
eliminate the nested-return obstruction. The original mask only
needs to meet required corner pairs whose endpoints lie in
different blocks of their supporting row. Let \(Q\) count the
nonempty blocks of the consecutive split. For \(Q\le p\), charge
the occupied vertex support and the nonempty blocks using
\(64E+16(D|A|+LQ)\le63M\). Here \(D\) bounds degrees and \(E\)
counts the incidences in the original corner cover. Both output
forms retain the same respective fractions and satisfy all four
output-average caps.

[Lift a mask on occupied incidences](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L140)
· [Consecutive blocks with a corner cover](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1461)
· [Indexed output averages](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1539)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1587).

If the required corner pairs span at most \(S\le L\) positions,
mark the last \(S\) positions before each boundary with an occupied
successor. Each crossing pair loses its left endpoint. The number
of marked incidences is at most \(S\sum_i\lfloor(\ell_i-1)/L\rfloor\),
where \(\ell_i\) is the original row length and subtraction is
truncated on empty rows. In the same charge inequality, this bound
can supply the incidence cost directly from row lengths and corner
spans. Both output forms keep the same retention and caps.

[Mark crossing corners](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1647)
· [Charge marked positions](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1712)
· [Indexed output averages](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1720)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1746).

For rows with repeated intersections, the same mask may also
cover opposite comparisons. When a forward pair crosses a
boundary and the reverse pair in another row occupies one block,
mark any of their four original incidences. Combined with the
crossing corner cover, this gives the same charge and both retention
bounds. For example, the width-two split of the bridge-free rows
\([0,1,2,3],[3,0],[2,1]\) creates a half-four bridge. Marking label
3 on the second row and label 2 on the third covers both opposite
comparisons and preserves six of the eight incidences.

[Four-incidence condition](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1286)
· [Consecutive split with a combined cover](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1429)
· [Indexed output averages](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1483)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1561).

Choose a separate band width \(S_i\le L\) on each source row.
Each relevant crossing corner or opposite comparison must start
within that band on the row where it crosses. This criterion uses
the starting rank relative to its block boundary and applies even
when the comparison spans several blocks. The same charge uses
\(\sum_i S_i\lfloor(\ell_i-1)/L\rfloor\) for the erasure count,
so rows with no relevant crossing can use width zero. Both
retention bounds and all four caps are preserved.

[Row-specific boundary mask](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1611)
· [Charge each row separately](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1667)
· [Indexed output averages](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1772)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1806).

One can also choose each row’s offset before taking its consecutive
blocks. Measure crossings and the nonempty block count at those
offsets. The same original-incidence cover handles crossing corners
and crossing comparisons whose reverse pair occupies one block.
Sibling blocks remain separated, so they still cannot create a nested
return. The same charge gives both retention bounds, both budgets and
all four output-average caps.

[Erasure on separated blocks](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1399)
· [Shifted crossing covers](OnlineReachabilityPreservers/HalfSixShiftedContiguousCleaning.lean#L181)
· [Indexed output averages](OnlineReachabilityPreservers/HalfSixShiftedContiguousCleaning.lean#L288)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixShiftedContiguousCleaning.lean#L315).

The protected spans also give a sufficient charge with phases and
a cover chosen by averaging. A pair at rank difference \(b-a\)
crosses for exactly \(\min(L,b-a)\) of the \(L\) phases. Sum this
quantity over the protected pairs in rows longer than \(L\), counting
both orientations of opposite comparisons when eligible. Keep phase
zero on shorter rows. Choose the other phases independently and mark
the earlier endpoint of every crossing pair. If the span sum is
\(S\), the mask size \(E\) satisfies \(LE\le S\). A bound \(Q\le p\)
on the occupied block count for all allowed phases, together with
\(64S+16L(D|A|+LQ)\le63LM\), gives both retention bounds and all
four caps.

[Count crossing offsets](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L25)
· [Choose phases and a cover](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L358)
· [Indexed output averages](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L403)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L436).

For a nonempty row of length \(m\) with phase \(t<L\), exactly
\(1+\lfloor(m-1+t)/L\rfloor\) blocks are occupied. Empty rows use no
blocks. This gives the exact maximum occupied count when every
overlong row may use any phase and the other rows keep phase zero.

A tighter row budget can assign allowances \(Q_i\) separately.
Restrict each row to phases that fit its allowance. Phase zero
is available if the allowance covers the unshifted row count.
Average the number of distinct first endpoints of protected
crossings over each allowed set, rounding down row by row. If
the sum is \(E\) and \(Q=\sum_i Q_i\le p\), then
\(64E+16(D|A|+LQ)\le63M\) gives the same two retention guarantees
and all four output-average caps.

[Exact shifted block count](OnlineReachabilityPreservers/HalfSixShiftPhaseBudget.lean#L12)
· [Attained uniform ceiling](OnlineReachabilityPreservers/HalfSixShiftPhaseBudget.lean#L111)
· [Cover from distinct marked endpoints](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L318)
· [Average over allowed phases](OnlineReachabilityPreservers/HalfSixShiftPhaseBudget.lean#L191)
· [Indexed budgeted phases](OnlineReachabilityPreservers/HalfSixShiftPhaseBudget.lean#L226)
· [Distinct nonempty budgeted phases](OnlineReachabilityPreservers/HalfSixShiftPhaseBudget.lean#L256).

For a jointly chosen set of phases, an opposite comparison needs
a mark only if it crosses in its forward row while its reversal
stays in one block of the other row. Mark the distinct earlier
endpoints of these comparisons and of the crossing protected
corners. Choose phases independently and uniformly from the
allowed sets. A corner contributes its crossing probability.
An opposite comparison contributes its forward crossing probability
times the reverse-row probability of staying in one block.
The sum of these probabilities bounds the mean number of marks.
Using that bound in the same charge inequality gives both retention
guarantees with the row allowances and all four output-average caps.

[Cover from surviving opposite comparisons](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L157)
· [Product of phase probabilities](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L117)
· [Bound the joint mean](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L256)
· [Indexed output with the pair bound](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L369)
· [Distinct nonempty output with the pair bound](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L395).

The joint mean can also be computed exactly by conditioning on
the phase of each occupied incidence’s row. A crossing corner
forces a mark. Otherwise, for each other row compute the chance
that none of its surviving reversals can mark the incidence.
Multiply those chances, subtract from one, and average over the
incidence row’s allowed phases. Sum these probabilities over the
occupied incidences. This gives the exact mean without enumerating
all phase assignments, and supplies the same charge for both
output guarantees.

[Condition on the phase of one row](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L482)
· [Exact endpoint probability sum](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L568)
· [Indexed output with exact charge](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L626)
· [Distinct nonempty output with exact charge](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L648).

The mass guarantee can also be kept in additive form. If \(M\)
is the input mass and \(C\) is the output mass, then
\(4M\le4C+4E+D|A|+LQ\), charging a cover of size \(E\), occupied
vertex support \(A\), and \(Q\) occupied blocks. When the cover is
selected by joint averaging, use its exact endpoint mean \(\bar E\)
in the charge. For any positive integer \(R\), the inequality
\(4M+R(4\bar E+D|A|+LQ)\le4RM\) yields retention \(M/R\) in
indexed form and \(M/(18R)\) in distinct nonempty form, with the same
budgets and all four caps.

[Additive mass guarantee](OnlineReachabilityPreservers/HalfSixShiftedContiguousCleaning.lean#L255)
· [Indexed retention with slack](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L671)
· [Distinct nonempty retention with slack](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L728).

The removal charges can use the integer number of incidences that
a deleted vertex or row could still have. The respective costs per
removed support element are \(\lfloor(D-1)/4\rfloor\) and
\(\lfloor(L-1)/4\rfloor\), with zero cost for width zero. The retained
degrees and row lengths still satisfy the same four output-average
caps. For an exact expected cover size \(\bar E\), support size
\(|A|\), and row allowance \(Q\), the resulting sufficient charge is
\(M+R(\bar E+\lfloor(D-1)/4\rfloor|A|+
\lfloor(L-1)/4\rfloor Q)\le RM\). It gives the same two retention
guarantees and both original budgets.

[Integer removal charges](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L58)
· [Rounded shifted cover bound](OnlineReachabilityPreservers/HalfSixShiftedContiguousCleaning.lean#L204)
· [Indexed retention with integer charges](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L755)
· [Distinct nonempty retention with integer charges](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L815).

The source mask determines the surviving shifted blocks directly.
Charge their actual nonempty rows and their actual vertices after
erasure. Check the path budget on those rows as well. A phase
assignment can therefore be feasible even when its unmasked split
has too many blocks. Over the finite set of feasible assignments,
average the mask size and the rounded fees on the surviving
supports as one charge. If its mean is \(F\) and \(M+RF\le RM\),
the two witnesses retain \(M/R\) and \(M/(18R)\), respectively,
inside both budgets and all four output-average caps.

[Concrete shifted and masked blocks](OnlineReachabilityPreservers/HalfSixShiftedContiguousCleaning.lean#L368)
· [Rounded charge on surviving supports](OnlineReachabilityPreservers/HalfSixShiftedContiguousCleaning.lean#L408)
· [Feasible masked phase assignments](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L842)
· [Indexed retention on surviving supports](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L858)
· [Distinct nonempty retention on surviving supports](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L898).

For simple half-six-free rows with pairwise unique intersections,
choose a vertex shift that fits the vertex budget and keeps the
river and final prefix-arc incidences of each backward terminal
pattern in one copy. Index just the occupied copies. The copy
degree is at most the vertex block width, and every source row
keeps its length. The subsequent shifted row split and mask use
the copy-degree bound in the rounded charge and test the path
budget after erasure. The indexed and distinct guarantees keep
the same retention factors and all four output-average caps
under the combined charge condition.

[Occupied vertex indexing](OnlineReachabilityPreservers/HalfSixShiftedVertexBlocks.lean#L240)
· [Shifted row lengths and capped copy degree](OnlineReachabilityPreservers/HalfSixTwoAxisPhases.lean#L19)
· [Indexed retention after both shifts](OnlineReachabilityPreservers/HalfSixTwoAxisPhases.lean#L60)
· [Distinct nonempty retention after both shifts](OnlineReachabilityPreservers/HalfSixTwoAxisPhases.lean#L85).

A local vertex phase can separate either of the two joins at a
backward terminal or keep its river and final prefix-arc incidences
together. On simple half-six-free input with unique intersections,
this test preserves half-six exclusion after the vertex split. For
a vertex of positive degree \(a\) and offset \(s<D\), the number of
occupied copies is exactly \(1+\lfloor(a-1+s)/D\rfloor\). A vertex
of degree zero contributes nothing. If every vertex has an allowable
offset, choosing the smallest one at each vertex minimizes the label
count for this local test. The minimum equals
the unshifted count plus one per vertex whose allowable offsets
all require an extra block. A shift satisfying this count and the
subsequent masked row conditions gives the same retention bounds
and all four caps. In the eight-row example, width three admits
a local safe phase even though every phase separates the original
terminal pair.

[Exact occupied vertex count](OnlineReachabilityPreservers/HalfSixVertexPhaseBudget.lean#L50)
· [Local terminal test](OnlineReachabilityPreservers/HalfSixVertexPhaseBudget.lean#L118)
· [Exact budget for the local test](OnlineReachabilityPreservers/HalfSixVertexPhaseBudget.lean#L154)
· [Count unavoidable extra copies](OnlineReachabilityPreservers/HalfSixVertexPhaseBudget.lean#L188)
· [Indexed output with the local test](OnlineReachabilityPreservers/HalfSixVertexPhaseBudget.lean#L214)
· [Distinct nonempty output with the local test](OnlineReachabilityPreservers/HalfSixVertexPhaseBudget.lean#L241)
· [Strict width-three example](OnlineReachabilityPreservers/HalfSixVertexPhaseBudget.lean#L273).

For simple half-six-free rows with unique pairwise intersections,
replacing vertices by row-dependent copies creates a half-six
bridge exactly when an original terminal pattern retains all six
joins and separates the
two copies of its terminal. This gives an exact test for safe
shifted vertex phases within the label budget. In the ten-row
width-three example, the zero phase fits nine labels and breaks
a join away from the terminal. Every phase passing the local
terminal test uses at least ten labels.

For the output construction, keep only the safe vertex phases
within budget that admit a masked row phase within the path
budget. If at least one usable vertex phase exists, first average
the rounded charge over its feasible row phases for each usable
vertex phase. Then average these conditional means. If this mean is \(F\) and
\(M+RF\le RM\), the indexed witness retains \(M/R\) and the
distinct nonempty witness retains \(M/(18R)\). Both meet the two
original budgets and all four output-average caps.

[Exact six-join obstruction under vertex relabeling](OnlineReachabilityPreservers/HalfSixRankedVertexBlocks.lean#L383)
· [Exact safe vertex phases within budget](OnlineReachabilityPreservers/HalfSixGlobalVertexPhases.lean#L35)
· [Vertex phases that admit a masked row phase](OnlineReachabilityPreservers/HalfSixGlobalVertexPhases.lean#L55)
· [Indexed output from the conditional phase means](OnlineReachabilityPreservers/HalfSixGlobalVertexPhases.lean#L100)
· [Distinct nonempty output from the conditional phase means](OnlineReachabilityPreservers/HalfSixGlobalVertexPhases.lean#L120)
· [Strict nine-label example](OnlineReachabilityPreservers/HalfSixGlobalVertexPhases.lean#L224)
· [Half-six exclusion in the example](OnlineReachabilityPreservers/HalfSixGlobalVertexPhases.lean#L281).

The exact terminal obstruction extends to repeated intersections
when the vertex phase aligns each opposite comparison. If the
two rows of an opposite comparison share one endpoint copy, they
must share the other. Under this condition a new half-six bridge
occurs exactly when an original terminal pattern keeps all six
joins and its six copied vertices are distinct. The phase test
checks this criterion and the occupied label budget. The same
nested mean over vertex phases with feasible masked rows gives
both retention guarantees and all four caps under the charge
bound. In the eleven-row width-three example, two original rows
share both endpoints in opposite order. Their two directions
survive at the same pair of copies, and nine labels suffice.

[Alignment at opposite comparison endpoints](OnlineReachabilityPreservers/HalfSixRankedVertexBlocks.lean#L55)
· [Exact obstruction under aligned opposite comparisons](OnlineReachabilityPreservers/HalfSixRankedVertexBlocks.lean#L359)
· [Exact budget and safety test for aligned phases](OnlineReachabilityPreservers/HalfSixAlignedVertexPhases.lean#L24)
· [Indexed output for aligned phases](OnlineReachabilityPreservers/HalfSixAlignedVertexPhases.lean#L43)
· [Distinct nonempty output for aligned phases](OnlineReachabilityPreservers/HalfSixAlignedVertexPhases.lean#L63)
· [Repeated-intersection example](OnlineReachabilityPreservers/HalfSixAlignedVertexPhases.lean#L143)
· [Half-six exclusion in the aligned example](OnlineReachabilityPreservers/HalfSixAlignedVertexPhases.lean#L159).

On half-three-free input the terminal pattern already uses five
distinct original labels. A collision with its first cycle corner
would give a half-three bridge, and a collision with its second
cycle corner would give a parallel comparison. The exact aligned
phase test can therefore check the six joins and the separation
of the terminal copies directly.

For two rows, sum the arrival rank gaps over the labels they share.
This equals the number of shared labels plus the number of
intervening rows meeting those labels. Half-two exclusion allows
each such row to account for at most one gap. A total charge below
the block width suffices for one offset aligning all opposite
comparisons. A separate per-vertex bound charges the distinct
rank intervals for repeated comparisons and backward terminal
pairs. When each charge is below the width, one can choose each
vertex offset independently and preserve half-six exclusion.
The occupied-label and masked-row budgets are additional tests
for the output construction. In a width-two example, independent
offsets align the repeated comparisons within five labels, while
both common offsets fail.

[Five distinct original terminal labels](OnlineReachabilityPreservers/HalfSixProjectedCorners.lean#L16)
· [Exact aligned obstruction using just the joins and the terminal split](OnlineReachabilityPreservers/HalfSixProjectedCorners.lean#L90)
· [Aligned phase test with simplified terminal condition](OnlineReachabilityPreservers/HalfSixProjectedCorners.lean#L108)
· [Exact sum of shared vertex rank gaps](OnlineReachabilityPreservers/HalfSixOppositeGapCharge.lean#L62)
· [Common offset from a total rank-gap bound](OnlineReachabilityPreservers/HalfSixOppositeGapCharge.lean#L135)
· [Safe offset choices from per-vertex rank charges](OnlineReachabilityPreservers/HalfSixOppositeGapCharge.lean#L281)
· [Strict independent-offset example](OnlineReachabilityPreservers/HalfSixOppositeGapCharge.lean#L303).

Restricting to a set of vertices keeps the arrival rank of every
retained vertex and can only remove alignment and terminal
intervals. For simple half-six-free input with \(3\le n\le M\),
select \(\lfloor n/3\rfloor\) vertices of largest total incidence
weight. This retains at least \(M/5\). If the per-vertex interval
charge is below the original width \(D=\lfloor4M/n\rfloor\), the
aligned shifts can keep every vertex already within the degree
cap at offset zero. The degree split fits the original vertex
budget and preserves half-six exclusion and all incidences of
the slice. The path budget and final four average bounds still
require a row construction.

[Rank preservation for retained vertices](OnlineReachabilityPreservers/HalfSixAlignedVertexSlice.lean#L23)
· [Interval charge under vertex restriction](OnlineReachabilityPreservers/HalfSixAlignedVertexSlice.lean#L33)
· [Leave low-degree vertices at offset zero](OnlineReachabilityPreservers/HalfSixOppositeGapCharge.lean#L254)
· [Aligned slice inside the original vertex budget](OnlineReachabilityPreservers/HalfSixAlignedVertexSlice.lean#L258).

After deleting incidences, compress each original arrival rank by
counting the surviving occurrence ranks below it. At each vertex,
every remaining alignment interval comes from an original
interval under one compression map. These maps do not increase
interval lengths, so the total charge over distinct intervals
cannot increase.

For simple half-six-free rows with \(n,p\ge3\) and \(M\ge n,p\),
choose \(\lfloor p/3\rfloor\) arrivals and then \(\lfloor n/3\rfloor\)
labels by incidence weight. Under the same per-vertex interval
condition, the aligned vertex copies preserve at least \(M/25\)
incidences within the original vertex budget and degree width.
At the original length width, the zero row phase already fits
the original path budget. Erasing incidences only reduces the
occupied row count. The vertex-copied rows are half-six-free.
Half-six exclusion after the row split and the final average
bounds require separate checks.

[Arrival ranks after deleting incidences](OnlineReachabilityPreservers/HalfSixRowRankCompression.lean#L34)
· [Interval charge after sublist restriction](OnlineReachabilityPreservers/HalfSixRowRankCompression.lean#L137)
· [Fit the unmasked row count](OnlineReachabilityPreservers/HalfSixAlignedRectangle.lean#L36)
· [Fit the row count after any mask](OnlineReachabilityPreservers/HalfSixAlignedRectangle.lean#L65)
· [Retain one twenty-fifth within both budgets](OnlineReachabilityPreservers/HalfSixAlignedRectangle.lean#L76).

For \(n,p\ge12\) and \(M\ge529\max(n,p)\), keep one twelfth
of the arrivals and then one twelfth of the labels, rounding
both counts down. The weighted choices retain at least \(M/529\).
If the original per-vertex interval charge is below
\(\lfloor4\lfloor M/529\rfloor/n\rfloor\), the retained family
admits safe aligned copies at the degree width computed from
its own mass. Both original count budgets hold. At phase zero,
the rounded support charges together are at most eleven twelfths
of the retained mass. If the prescribed zero-phase joint mask marks at most
one twenty-fourth of that mass, the cleaner keeps at least
\(M/12696\) inside both budgets, with half-six exclusion and all
four output-average bounds. For \(p\le n^2\), the distinct
nonempty form retains \(M/(18\cdot12696)\).

[General weighted support bound](OnlineReachabilityPreservers/HalfSixAlignedVertexSlice.lean#L107)
· [Occupied rows decrease under erasure](OnlineReachabilityPreservers/HalfSixAlignedRectangle.lean#L53)
· [Retain one twenty-fourth after the mask and peeling](OnlineReachabilityPreservers/HalfSixSparseRectangle.lean#L66)
· [Sparse rectangle and conditional output bounds](OnlineReachabilityPreservers/HalfSixSparseRectangle.lean#L208)
· [Distinct nonempty output bounds](OnlineReachabilityPreservers/HalfSixSparseRectangle.lean#L269).

For the same selected rectangle, write \(K\) for its mass and
\(L=\lfloor4K/p\rfloor\). With a common row offset \(s\) in
\(0,\ldots,L-1\), let \(E_s\) count the marks of the prescribed
joint mask. If \(24\sum_s E_s\le LK\), the same two retention
guarantees follow. Each raw split fits the row budget. A nonempty
row of length \(\ell\) contributes exactly \(L+\ell-1\) pieces
when summed over the common phases. Average the support and mask
cost together and choose one phase meeting the joint budget.
The theorem still requires the input interval condition and the
bound on the mean number of marks.

[Exact sum of raw row pieces](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L19)
· [Every phase fits the row budget](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L50)
· [Choose a phase meeting the joint debit](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L113)
· [Indexed output bounds from the mean mask](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L309)
· [Distinct nonempty output bounds from the mean mask](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L339).

The mean mask condition also follows from a bound on comparison ranks.
Charge a protected corner by its rank span clipped at \(L\).
For each orientation of an opposite pair, count offsets that cut the
forward comparison while leaving its reverse intact. At equal starting rank
residues modulo \(L\), that count is the difference of the clipped
spans, truncated at zero. At other residues it is at most the smaller
of the forward crossing count and the reverse survival count.
Summing these charges bounds the total number of marked incidences
over all common offsets. If 24 times this sum is at most \(LK\),
the same output guarantees hold under the inherited sparse rectangle
and interval hypotheses.

[Exact count at equal residues](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L204)
· [Bound at arbitrary residues](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L242)
· [Rank bound on the total mask](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1026)
· [Indexed sparse rectangle under the rank bound](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L366)
· [Distinct nonempty sparse rectangle under the rank bound](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L392).

Use the exact opposite-case count for unequal starting residues as
well. In the residue coordinates of the forward comparison, the
reverse survival is the union of two possibly empty intervals, split
at the modular wrap. Intersect both with the forward crossing interval and
sum their lengths. The exact case-count sum is at most the earlier
marginal rank bound. It may still overcount incidences marked by
several cases. The same sparse rectangle guarantees follow when 24
times this exact case-count sum is at most \(LK\).

[Exact count at arbitrary residues](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L161)
· [Exact case-count bound on the total mask](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L954)
· [Comparison with the marginal rank bound](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1012)
· [Indexed sparse rectangle under the exact case bound](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L418)
· [Distinct nonempty sparse rectangle under the exact case bound](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L444).

A single original incidence can be marked by several active cases.
Its starting rank is fixed, so all its protected corner and reversal
windows use the same residue coordinate. Form their union before
counting phases. Summing these union sizes over the selected rectangle’s
incidences gives the total size of its common-phase masks. It is at most
the sum over exact case counts. If 24 times the sum over incidences is
at most \(LK\), the sparse rectangle gives the same output bounds under
the inherited interval and density hypotheses.

[Opposite-case residue windows](OnlineReachabilityPreservers/HalfSixShiftPhaseAverage.lean#L95)
· [Exact total from residue unions](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1199)
· [Comparison with exact case counts](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1210)
· [Indexed output using residue unions](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L470)
· [Distinct nonempty output using residue unions](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L497).

Each row may also start its phase cycle at a fixed origin \(o_i\).
At common phase \(s\) use offset \((s+o_i)\bmod L\) for row \(i\).
Every row sees the same offsets once each, so the raw piece sum is
unchanged. The support bound still fits every split into the original
row budget. If the chosen origins make 24 times the total joint mask
size over these phases at most \(LK\), the same sparse rectangle yields
both output bounds. The original density and per-vertex terminal
interval conditions still apply. Zero origins recover the unrotated
theorems.

[Exact sum after shifting the row origins](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L178)
· [Choose a common phase with these origins](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L198)
· [Indexed rotated-phase output](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L239)
· [Distinct nonempty rotated-phase output](OnlineReachabilityPreservers/HalfSixCommonRowPhaseMean.lean#L280).

Use the exact integer peeling fees to trade off mask size against
support within that same phase cycle. Each occupied label is charged
\(\lfloor(D-1)/4\rfloor\) per phase, where \(D\) bounds the degree.
Each raw occupied piece is charged \(\lfloor(L-1)/4\rfloor\).
The raw piece sum is exact over the rotated phases. Add these rounded
fees to the sum of the prescribed mask sizes and write \(B\) for the
result. For a positive factor \(r\), if \(LK+rB\le rLK\), some phase
leaves at least \(K/r\)
of the selected mass inside both original budgets at all four
output-average caps. Under the inherited dense rectangle conditions
this gives indexed retention \(M/(529r)\) and distinct nonempty
retention \(M/(18\cdot529r)\). Both rounded fees vanish when \(D,L\le4\).

[Exact rounded phase debit](OnlineReachabilityPreservers/HalfSixRotatedRoundedCharge.lean#L11)
· [Choose and clean a phase under the rounded bound](OnlineReachabilityPreservers/HalfSixRotatedRoundedCharge.lean#L36)
· [Indexed sparse output under the rounded bound](OnlineReachabilityPreservers/HalfSixRotatedRoundedCharge.lean#L91)
· [Distinct nonempty sparse output under the rounded bound](OnlineReachabilityPreservers/HalfSixRotatedRoundedCharge.lean#L123).

The mask term in the rounded charge can be evaluated directly from
the row ranks.
Add the chosen origin to both endpoint ranks of each comparison.
Reducing the actual offset modulo \(L\) changes the two block indices
by the same integer, so crossing is unchanged. Translate the corner
and reversal intervals this way and take their union at each occupied
incidence. The sum of the union sizes equals the true mask total.
Replacing that total in the rounded charge gives an equivalent
criterion for both output bounds.

[Marked incidence at a rotated phase](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1096)
· [Exact rotated mask sum from rank intervals](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1156)
· [Rounded charge from the rank intervals](OnlineReachabilityPreservers/HalfSixRotatedRoundedCharge.lean#L27).

Rows may be grouped so that their relative origins within a group
are fixed. Assign independent translations in \(0,\ldots,L-1\) to the
groups. Adding the same phase to all these translations permutes the
group profiles. The average charge over the profiles therefore equals
the average of their cycle means. At least one profile has mean charge
over its cycle at most the group-profile average. The exact integer
peeling fees are unchanged. Under the same sparse rectangle hypotheses,
the rounded bound scaled by the number of group profiles is sufficient
for the indexed and distinct nonempty guarantees.

[Equality of the two charge sums](OnlineReachabilityPreservers/HalfSixGroupedPhaseCharge.lean#L37)
· [Rounded charge summed over group profiles](OnlineReachabilityPreservers/HalfSixGroupedPhaseCharge.lean#L75)
· [Choose origins meeting the rounded bound](OnlineReachabilityPreservers/HalfSixGroupedPhaseCharge.lean#L85)
· [Indexed sparse output using groups](OnlineReachabilityPreservers/HalfSixGroupedPhaseCharge.lean#L138)
· [Distinct nonempty sparse output using groups](OnlineReachabilityPreservers/HalfSixGroupedPhaseCharge.lean#L170).

A bound on the group average can be computed from the comparison
ranks. Two rows in the same group share a translation of their
respective fixed origins. Across different groups, their translations
are independent. At scale \(L^2\), a corner contributes \(L\) times its
clipped rank span. An opposite case contributes \(L\) times its exact
joint count within one group, or the product of the marginal counts
across groups. Summing these charges bounds the scaled mask mean. Add the
rounded support term at the same scale to obtain a debit \(B\).
The grouped sparse rectangle conditions give both output guarantees
when \(L^2K+rB\le rL^2K\).

[Exact rank formula for the grouped case bound](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1412)
· [Grouped mask mean bound](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1443)
· [Rounded rank criterion](OnlineReachabilityPreservers/HalfSixGroupedRankCharge.lean#L43)
· [Indexed grouped-rank output](OnlineReachabilityPreservers/HalfSixGroupedRankCharge.lean#L84)
· [Distinct nonempty grouped-rank output](OnlineReachabilityPreservers/HalfSixGroupedRankCharge.lean#L113).

The required differences between row origins can be treated as
oriented edge weights modulo \(L\). The prescribed edge-weight system
admits origins exactly when every closed walk has total weight zero.
On a forest, opposite orientations with opposite weights suffice.
Every within-group reversal must have a matching edge, and that edge
must give a single difference for all the comparisons it covers. If
the paired clipped spans also match, all opposite cases
within a group have zero charge under the resulting origins. The
corner charges and the independent marginal charges between groups
then suffice for the rounded cleaning bound.

[Origins from closed walk weights](OnlineReachabilityPreservers/HalfSixGroupedOriginAlignment.lean#L51)
· [Origins on a forest](OnlineReachabilityPreservers/HalfSixGroupedOriginAlignment.lean#L84)
· [Aligned comparison starts from balanced weights](OnlineReachabilityPreservers/HalfSixGroupedOriginAlignment.lean#L166)
· [No charge for aligned pairs in one group](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1474)
· [Cleaning under aligned group origins](OnlineReachabilityPreservers/HalfSixGroupedOriginAlignment.lean#L184).

The reversal constraints can fail to balance even on simple rows
that exclude half-bridges of every size. At width three, the rows
\((0,1,2,3)\), \((1,0,4,5)\) and \((3,2,5,4)\) give a reversal on every
row pair. Both spans are one and each pair prescribes a consistent
difference. The directed triangle has weights zero, zero and one
modulo three, so there are no aligned origins when all three rows
form one group. The same family already has uniform degree two and
row length four and meets all four output-average caps.

[All-size half-bridge exclusion](OnlineReachabilityPreservers/HalfSixGroupedOriginObstruction.lean#L31)
· [Consistent differences and spans on each edge](OnlineReachabilityPreservers/HalfSixGroupedOriginObstruction.lean#L48)
· [Nonzero triangle sum](OnlineReachabilityPreservers/HalfSixGroupedOriginObstruction.lean#L66)
· [No aligned origins for the single group](OnlineReachabilityPreservers/HalfSixGroupedOriginObstruction.lean#L79)
· [The original family meets the caps](OnlineReachabilityPreservers/HalfSixGroupedOriginObstruction.lean#L96).

The fixed-group pair bound separates corner and cross-group terms
from the ordered excesses of clipped spans on same-group
comparisons. This gives a lower bound for all row origins and
an attained minimum under the short-pair alignment condition.
The same-group edge requirements include only pairs whose two
spans are strictly shorter than the width. Balance on closed
walks, or a forest with skew weights, suffices for the required
origins. The original width, row-count, degree and rounded
retention hypotheses remain in the output-average theorem.
[Fixed-group lower bound](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1572)
· [Attainment by aligning short spans](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1601)
· [Short comparison edge data](OnlineReachabilityPreservers/HalfSixGroupedSpanDifference.lean#L11)
· [Closed-walk criterion](OnlineReachabilityPreservers/HalfSixGroupedSpanDifference.lean#L32)
· [Rounded output-average criterion](OnlineReachabilityPreservers/HalfSixGroupedSpanDifference.lean#L50).

For fixed width, grouping and origins, the grouped rank-pair
debit equals the clipped-span expression if and only if
every same-group reversal with two short spans satisfies
the cyclic displacement inequality. The proof uses the
exact phase count and equality of sums with termwise lower
bounds. The separate three-row witness proves the comparison
is strictly more flexible than requiring equal starts on
all short pairs. It concerns the grouped pair bound used in
the conditional half-six result.

[Exact allowed displacements](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1643)
· [Criterion for attaining the grouped bound](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1670)
· [Half-bridge exclusion at every cutoff](OnlineReachabilityPreservers/HalfSixGroupedSlackWitness.lean#L30)
· [No matching starts at width three](OnlineReachabilityPreservers/HalfSixGroupedSlackWitness.lean#L51)
· [Minimum attained with zero origins](OnlineReachabilityPreservers/HalfSixGroupedSlackWitness.lean#L61).

The conditional endpoint formula equals the mean of the distinct
mark counts over the grouped phase profiles. It uses one joint
absence event per group conditional on the source group phase.
The resulting rational rounded cost is exactly the integer
grouped charge divided by the number of profiles. The corresponding
regularization statement retains the same width, degree and
row-fit conditions, both original count budgets, the stated
retention and all four output-average caps.

[Probability for a single incidence](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1757)
· [Exact grouped mean by incidences](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1771)
· [Exact normalization of the rounded charge](OnlineReachabilityPreservers/HalfSixGroupedEndpointCharge.lean#L17)
· [Cleaning from the exact grouped cost](OnlineReachabilityPreservers/HalfSixGroupedEndpointCharge.lean#L34).

An exact rank formula for the same grouped mean replaces each
source corner test by the largest protected span. For each source
phase and target row it selects the highest eligible predecessor
rank, when one exists. The source group is tested at its fixed
phase. The phase interval union for each other group determines
its factor in the conditional product. The normalized
rounded cost equals width times this rank-based sum plus the
original support fees. The cleaner retains its existing
hypotheses.

[Corner phases from the maximum span](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1873)
· [Nearest eligible reverse predecessor](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1907)
· [Reverse survival intervals](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L1983)
· [Exact grouped mean from ranks](OnlineReachabilityPreservers/HalfSixJointPhaseCharge.lean#L2126)
· [Rounded cost from ranks](OnlineReachabilityPreservers/HalfSixGroupedEndpointCharge.lean#L69).

The maximum individual reverse survival count is a lower bound
for a target-group union. It equals the union count when the
eligible ending residues agree, and an explicit retuning of the
target origins attains it for one fixed incidence and source
phase. The construction fixes the source origin and changes
only rows in the target group with eligible reverses.

[Survival test at the terminal residue](OnlineReachabilityPreservers/HalfSixAlignedGroupReversePhases.lean#L10)
· [Lower bound from the largest individual count](OnlineReachabilityPreservers/HalfSixAlignedGroupReversePhases.lean#L73)
· [Exact count when terminal residues align](OnlineReachabilityPreservers/HalfSixAlignedGroupReversePhases.lean#L150)
· [Choose origins attaining the minimum for one incidence and phase](OnlineReachabilityPreservers/HalfSixAlignedGroupReversePhases.lean#L183).

The target-union minimum is local to a specified source incidence
and phase. A half-free four-row example has two width-two source
queries at phase one and source origins zero. Both local minima
are one, and every common assignment to the two target origins
gives a sum of three. This obstructs simultaneous attainment of
the local minima for that example.

[Half-bridge exclusion at every cutoff](OnlineReachabilityPreservers/HalfSixSimultaneousReverseMinimumAudit.lean#L32)
· [Exact pair of union counts](OnlineReachabilityPreservers/HalfSixSimultaneousReverseMinimumAudit.lean#L94)
· [The two minima are incompatible](OnlineReachabilityPreservers/HalfSixSimultaneousReverseMinimumAudit.lean#L103).

The grouped rounded charge may use a smallest cover of the
sufficient shifted corner and opposite constraints at every
profile. This yields a charge at most the grouped charge of
the prescribed first-endpoint mask, with identical support
fees. The indexed regularization theorem keeps both original
count budgets, its stated retention and all four output-average
caps under the same row, width and degree hypotheses.

[Minimum constraint cover exists](OnlineReachabilityPreservers/HalfSixMinimumPhaseCover.lean#L41)
· [Minimum charge bounded by the prescribed mask charge](OnlineReachabilityPreservers/HalfSixMinimumPhaseCover.lean#L65)
· [Cleaning from the minimum cover charge](OnlineReachabilityPreservers/HalfSixMinimumPhaseCover.lean#L77).

Minimizing the actual surviving-support charge permits phases
whose raw split exceeds the available row budget. Each cover
under consideration leaves at most the allowed number of
occupied blocks, and the score uses those blocks and their
occupied labels. For any nonempty set of phase profiles, the
average of the optimized charges suffices for the indexed
retention statement under the given simplicity, half-six,
positive width and degree assumptions.

[Minimum charge over covers that fit](OnlineReachabilityPreservers/HalfSixMinimumSurvivingSupportCover.lean#L56)
· [Compare with the prescribed mask when it fits](OnlineReachabilityPreservers/HalfSixMinimumSurvivingSupportCover.lean#L74)
· [Cleaning from optimized surviving charges](OnlineReachabilityPreservers/HalfSixMinimumSurvivingSupportCover.lean#L84).

The shifted blocks give an exact mass partition under an
occupied mask. Over fitting covers the minimum charge is
equivalent to maximizing retained mass minus rounded support
fees. For any nonempty collection of profiles and a fitted cover
at each profile, the indexed output-average result follows when
the retention factor times the mean of this signed quantity is
at least the original mass.

[Exact partition of the retained and masked incidences](OnlineReachabilityPreservers/HalfSixShiftedContiguousCleaning.lean#L448)
· [Maximum retained mass after deducting fees](OnlineReachabilityPreservers/HalfSixMinimumSurvivingSupportCover.lean#L150)
· [Cleaning from retained mass after deducting fees](OnlineReachabilityPreservers/HalfSixMinimumSurvivingSupportCover.lean#L176).

At each fitted cover, use the actual degree and length maxima
of the masked split in the rounded support terms. With
positive split width and an original degree bound, the
minimum adaptive charge is at most the fixed-cap minimum.
The mean of the adaptive minima suffices for the same indexed
output-average guarantees.

[Smallest charge using the actual surviving caps](OnlineReachabilityPreservers/HalfSixMinimumSurvivingSupportCover.lean#L268)
· [Adaptive charge bounded by the fixed-cap charge](OnlineReachabilityPreservers/HalfSixMinimumSurvivingSupportCover.lean#L286)
· [Cleaning from the average adaptive charge](OnlineReachabilityPreservers/HalfSixMinimumSurvivingSupportCover.lean#L338).

For any phase profile and occupied initial mask fitting the
surviving row budget, a bound on disjoint packings of the
remaining shifted constraints gives an upper bound on the
minimum adaptive charge. Add four times the packing bound to
the initial mask charge. Averaging these bounds over a nonempty
set of profiles gives the indexed cleaning criterion. An
unrestricted estimate on the resulting charge remains open.

[Shifted covers exactly hit the active constraints](OnlineReachabilityPreservers/HalfSixShiftedConstraintPacking.lean#L61)
· [Disjoint patterns force extra erasures](OnlineReachabilityPreservers/HalfSixShiftedConstraintPacking.lean#L114)
· [Extend a seed using a residual packing bound](OnlineReachabilityPreservers/HalfSixShiftedConstraintPacking.lean#L133)
· [Bound the adaptive charge after extending the seed](OnlineReachabilityPreservers/HalfSixShiftedConstraintPacking.lean#L242)
· [Cleaning from average residual packing bounds](OnlineReachabilityPreservers/HalfSixShiftedConstraintPacking.lean#L259).

Fix a band width and mark the first positions of every shifted
block after the initial block. Every active constraint left
unhit has a forward crossing longer than the band. Over one
common phase cycle, each occupied incidence is marked in at
most the smaller of the band width and the block width many
phases. If these seed masks fit the row budget, the average
band cost, surviving support fees, and long packing bounds
give a sufficient budget for cleaning. The unrestricted
packing and support bounds remain open.

[Short crossing meets the boundary band](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L18)
· [Residual constraints have long crossings](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L50)
· [Band cost over all phases](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L73)
· [Adaptive charge from a fitted band and long packing](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L114)
· [Cleaning from the average band and packing costs](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L193).

The exact number of common phases marking an occupied
incidence at rank \(k\) is \(\min(L,\mathrm{span},k)\), since
the residue has to precede both the band width and the
incidence's original rank. Summing gives the exact erasure
total over all \(L\) phases. In a simple row of length \(\ell\),
set \(c=\min(L,\mathrm{span},\ell)\). This row contributes
\(c(c-1)/2+(\ell-c)c\). Dividing the sum by \(L\) gives
the boundary debit in the refined conditional criterion.

[Exact per-incidence phase count](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L237)
· [Summing the marked phases](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L272)
· [Exact formula from row lengths](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L327)
· [Cleaning from the exact boundary debit](OnlineReachabilityPreservers/HalfSixShiftedBoundaryBandPacking.lean#L351).

An increasing row and its reversal on the same \(8m\) labels
are full-bridge-free at every cutoff. At block width \(4m\),
offsets \((0,3m)\) and band width \(m>0\), the residual family
contains \(m\) disjoint opposite quartets, one per sixteenth
of the incidence mass. This rules out a uniform constant
bound of the form band width times packing size at most a
constant times mass across all phase profiles. Both zero
offsets align the cuts and give an empty active family for
these rows.

[All-cutoff full-bridge exclusion](OnlineReachabilityPreservers/HalfSixShiftedLongReversePackingAudit.lean#L44)
· [Disjoint residual opposite quartets](OnlineReachabilityPreservers/HalfSixShiftedLongReversePackingAudit.lean#L201)
· [Aligned zero offsets](OnlineReachabilityPreservers/HalfSixShiftedLongReversePackingAudit.lean#L225)
· [Failure of the uniform bound](OnlineReachabilityPreservers/HalfSixShiftedLongReversePackingAudit.lean#L274).

Suppose there is one choice of signs and origins for all
rows such that every pair of opposite comparisons has
equal reflected rank sums on its two labels, opposite signs
on its two rows, and shifted rank sum congruent to \(L-1\)
modulo \(L\). Moving the rows by a signed common phase
preserves this congruence. A comparison crosses a block
cut in one row exactly when it crosses a cut in its reverse.
If every protected corner comparison is short, the boundary
band covers the remaining constraints. The signs preserve
the total number of incidences marked over a full cycle.
The conditional cleaning conclusion uses fitted seed masks
and the average adaptive charge for the signed phases.

[Reflected ranks cross together](OnlineReachabilityPreservers/HalfSixShiftedOppositeReflection.lean#L38)
· [Alignment throughout the signed phase cycle](OnlineReachabilityPreservers/HalfSixShiftedOppositeReflection.lean#L78)
· [Boundary cover for the reflected case](OnlineReachabilityPreservers/HalfSixShiftedOppositeReflection.lean#L105)
· [Exact boundary cost is preserved](OnlineReachabilityPreservers/HalfSixShiftedOppositeReflection.lean#L180)
· [Conditional cleaning from the average adaptive charge](OnlineReachabilityPreservers/HalfSixShiftedOppositeReflection.lean#L208).

If the graph linking rows with opposite comparisons is
acyclic, the signs and origins can be constructed whenever
each linked pair has a constant reflected rank sum for its
opposite comparisons. Order the rows by recursively removing a
row with at most one neighbor and putting it last. The order
is used to assign the signs and origins while the path system
keeps its original arrival order. At any positive block width,
the signed phases then align the opposite comparisons. With
short protected corners, the sparse row bounds
\(3|\{i: \pi_i\ne\varnothing\}|\le p\) and \(3M\le Lp\) fit
all the shifted splits into the row budget. The exact mean
boundary debit and the rounded fees from the original degree,
block width, and both budgets give the retention criterion.

[Assign signs and pair residues along the auxiliary order](OnlineReachabilityPreservers/HalfSixShiftedReflectionForestOffsets.lean#L13)
· [Order a finite acyclic graph](OnlineReachabilityPreservers/HalfSixShiftedReflectionForestOffsets.lean#L188)
· [Align phases for acyclic opposite comparisons](OnlineReachabilityPreservers/HalfSixShiftedReflectionForestOffsets.lean#L232)
· [Cleaning with the sparse row and retention budgets](OnlineReachabilityPreservers/HalfSixShiftedReflectionForestOffsets.lean#L300).

Any signed phase comparison has a positive-phase
representative. For a row with negative sign, reflect the
end residue to get the new start, then preserve the original
rank span. Exact common-phase counts then give the number
of forward crossings with a surviving reverse, for arbitrary
fixed signs and origins. The count is bounded by the excess
of the clipped forward span plus the cyclic distance between
the two transformed start residues. Short protected corners
are covered by the boundary band. Mark the first incidence of
each long crossed corner or active opposite pair. The band
count and these case counts bound the total erasures over
the signed cycle. Together with the sparse row bounds and
rounded support fees, this gives an output-average cleaning
criterion for the supplied phase choices.

[Exact signed opposite-pair count](OnlineReachabilityPreservers/HalfSixShiftedReflectionPairCounts.lean#L75)
· [Bound by spans and cyclic distance](OnlineReachabilityPreservers/HalfSixShiftedReflectionPairCounts.lean#L121)
· [Cover all active constraints](OnlineReachabilityPreservers/HalfSixShiftedReflectionPairCounts.lean#L231)
· [Total signed-phase erasure bound](OnlineReachabilityPreservers/HalfSixShiftedReflectionPairCounts.lean#L324)
· [Cleaning with imperfect alignment](OnlineReachabilityPreservers/HalfSixShiftedReflectionPairCounts.lean#L341).

For opposite row signs, compare each pair of reflected rank
sums to an aligned boundary rank. If the start sum is at
least that rank minus \(T\) and the end sum is at most that
rank plus \(T\), any forward cut with a surviving reverse has
an endpoint within the two-sided band of width \(T\).
The signed phase changes both rank sums by the same amount
before wrapping. Across the full cycle, the band marks each
occupied incidence in exactly \(\min(L,2T)\) phases. The
ordinary boundary band covers crossed short protected corners. For
an acyclic opposite row graph, it suffices that the rank sums
on the shared labels of each edge lie within \(T\) of a
common center on that edge. This lets the proof choose
compatible origins and signs while preserving arrival order.
The cleaning criterion uses the sparse row and retention
budgets.

[Opposite crossings meet the two-sided band](OnlineReachabilityPreservers/HalfSixShiftedReflectionBoundaryError.lean#L91)
· [Cover from bounded reflection error](OnlineReachabilityPreservers/HalfSixShiftedReflectionBoundaryError.lean#L143)
· [Exact two-sided band cost](OnlineReachabilityPreservers/HalfSixShiftedReflectionBoundaryError.lean#L265)
· [Cleaning from bounded error](OnlineReachabilityPreservers/HalfSixShiftedReflectionBoundaryError.lean#L290)
· [Construct the phases on an acyclic graph](OnlineReachabilityPreservers/HalfSixShiftedReflectionBoundaryError.lean#L327)
· [Cleaning from the rank spread on each edge](OnlineReachabilityPreservers/HalfSixShiftedReflectionBoundaryError.lean#L394).

The two-sided band can be confined to rows where it is
certified to handle an opposite comparison. For each such
comparison, the last aligned rank at or before the upper
bound determines whether the lower bound can also be met.
Use the band on its crossing row when this rank test and the
opposite-sign test pass. Charge the other opposite cases
individually. Retain the ordinary boundary band and the
individual charges for long protected corners. The numerical
bound uses the mass of the rows selected for the band. At
width zero for the two-sided band it is bounded by the
original debit that charges every opposite
comparison. The mixed criterion gives the four output caps
under the same sparse row and retention bounds.

[Exact aligned-rank test](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L11)
· [The mixed mask covers all active constraints](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L375)
· [Total erasures from selected bands and exceptional cases](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L387)
· [Comparison at zero error width](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L396)
· [Cleaning from the mixed repair debit](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L410).

On an opposite comparison graph with opposite signs at
the ends of every edge, the required origin sums become
differences of vertex potentials. Prescribed differences can
be realized precisely when their sum along each directed
closed walk vanishes. For modular origins and edge centers
with bounded reflected-rank error, this compatibility
condition gives a phase assignment and the earlier
conditional two-sided cleaning criterion.

Two families with the same opposite four-cycle are
half-bridge-free at every cutoff. At width four, one has
a compatible reflection alignment. Adding one label to
a single row changes one reflected rank sum and makes
exact reflection alignment impossible at that width.

[Closed-walk criterion for vertex potentials](OnlineReachabilityPreservers/HalfSixShiftedReflectionCyclePotentials.lean#L47)
· [Closed-walk criterion for signed edge sums](OnlineReachabilityPreservers/HalfSixShiftedReflectionCyclePotentials.lean#L89)
· [Bounded-error cleaning under cycle compatibility](OnlineReachabilityPreservers/HalfSixShiftedReflectionCyclePotentials.lean#L179)
· [All-cutoff half-bridge exclusion for the examples](OnlineReachabilityPreservers/HalfSixShiftedReflectionCyclePotentials.lean#L230)
· [The common opposite four-cycle](OnlineReachabilityPreservers/HalfSixShiftedReflectionCyclePotentials.lean#L243)
· [Compatible reflected phases](OnlineReachabilityPreservers/HalfSixShiftedReflectionCyclePotentials.lean#L250)
· [Incompatible reflected phases after adding a label](OnlineReachabilityPreservers/HalfSixShiftedReflectionCyclePotentials.lean#L265).

Choose a graph on the original rows and certify the opposite
comparisons on its edges by compatible reflected centers.
Every exceptional comparison lies outside the chosen edges.
Before choosing the origins, bound its phase cost by the
smaller of the forward crossing count and reverse survival
count. Add these upper bounds to the two-sided band budget
on the whole input mass and the long and short corner charges.
The resulting debit
gives a conditional cleaner under the earlier sparse row
and retention assumptions. Taking a forest allows symmetric
edge centers to supply both the signs and origins.

[Marginal count for exceptional comparisons](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedGraphDebit.lean#L29)
· [Bound the debit from a graph of selected comparisons](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedGraphDebit.lean#L55)
· [Choose origins before applying the conditional cleaner](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedGraphDebit.lean#L120)
· [Choose phase labels on a forest](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedGraphDebit.lean#L156)
· [Cleaning from the selected-forest debit](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedGraphDebit.lean#L189).

An opposite comparison contributes no exceptional phase cost when
both ordered spans are at least the block width. It is therefore
enough to choose reflected centers and assign phases on the graph
of opposite row pairs that have a shorter span on at least one row.
When that graph is a forest, the same sparse input and retention
conditions give a conditional cleaner with no off-graph debit.
At width four a half-bridge-free four-row example has a cycle in
the full opposite graph and a path in the short graph. The cleaner
keeps all 23 incidences and satisfies the four output-average caps.

[Short opposite-comparison graph](OnlineReachabilityPreservers/HalfSixShiftedShortOppositeGraph.lean#L12)
· [Zero debit outside the short graph](OnlineReachabilityPreservers/HalfSixShiftedShortOppositeGraph.lean#L20)
· [Cleaning when the short comparison graph is a forest](OnlineReachabilityPreservers/HalfSixShiftedShortOppositeGraph.lean#L52)
· [The example’s short forest](OnlineReachabilityPreservers/HalfSixShiftedShortOppositeGraph.lean#L154)
· [The example’s full four-cycle](OnlineReachabilityPreservers/HalfSixShiftedShortOppositeGraph.lean#L170)
· [Full-mass cleaning for the example](OnlineReachabilityPreservers/HalfSixShiftedShortOppositeGraph.lean#L205).

The selected comparison cycle can use its own indexing while
the half-bridge condition retains the original row order. Allow each
edge’s reflected center to vary within a nonnegative integer
interval. With opposite signs at neighboring rows, the attainable
signed sums fill an integer interval. Compatible cut origins
exist exactly when it contains a multiple of the width. The
lower endpoint rounded up to a multiple gives a direct test.
If each admissible center has error at most the stated tolerance,
the same sparse input, band, corner and off-cycle budgets give
conditional cleaning. Allowing an error of one at width four for
the padded four-cycle gives a capped output retaining at least
nine of the original seventeen incidences.

[Integer interval sums](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleIntervals.lean#L9)
· [Exact modular interval test for the cycle](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleIntervals.lean#L90)
· [Cut phases from intervals of reflected centers](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleIntervals.lean#L154)
· [Test for a multiple of the width](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleIntervals.lean#L203)
· [Conditional cleaning on a selected cycle](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleIntervals.lean#L223)
· [Capped cleanup of the padded four-cycle](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleIntervals.lean#L317).

An ordered sequence of selected graphs can solve its local
phase constraints separately if each new graph meets the
earlier union in at most one vertex incident to edges in
both. Translating the new potentials makes the common value
agree and preserves every local difference. After switching
signs, this combines the modular origin choices, including
cycles embedded on subsets of the original rows. A common
sign assignment and error tolerance across the pieces, together
with the sparse repair budget for their union, give a
conditional cleaner.

[Translation across one shared vertex](OnlineReachabilityPreservers/HalfSixShiftedReflectionGraphPieces.lean#L10)
· [Independent potential choices on graph pieces](OnlineReachabilityPreservers/HalfSixShiftedReflectionGraphPieces.lean#L45)
· [Combine modular origin choices](OnlineReachabilityPreservers/HalfSixShiftedReflectionGraphPieces.lean#L66)
· [Separate interval test for an embedded cycle](OnlineReachabilityPreservers/HalfSixShiftedReflectionGraphPieces.lean#L102)
· [Conditional cleaning from local origin choices](OnlineReachabilityPreservers/HalfSixShiftedReflectionGraphPieces.lean#L131).

Choose which opposite comparisons will use the boundary
band. The band is then charged only on their source rows.
Other comparisons keep their individual marginal charges.
For a selected comparison graph with compatible reflected
centers, the numerical budget can be checked before choosing
origins. The four-row example with ten incidences has band
source mass four at width four and tolerance one. Charging
the selected sources lowers the total debit from 22 to 10.
The resulting budget gives a capped half-six-free witness
with at least half the original incidences.

[Choose which comparisons the band covers](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L331)
· [Cost on selected source rows](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedSourceDebit.lean#L11)
· [Comparison with the whole-input charge](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedSourceDebit.lean#L29)
· [Conditional cleaner with reflected centers](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedSourceDebit.lean#L71)
· [Strict reduction in the example](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedSourceDebit.lean#L205)
· [Capped witness for the example](OnlineReachabilityPreservers/HalfSixShiftedReflectionSelectedSourceDebit.lean#L215).

Fix the cut origins, signs and band width. On each source row,
compare the cost of its band with the sum of the individual
charges of eligible comparisons. If the band is cheaper,
it can handle every eligible comparison from that source.
Ineligible comparisons always contribute their individual
charges. The sum of the rowwise minima and the unchanged
corner charges is exactly the smallest debit among these
choices. This counts erasures through the same upper-bound
formula, and the sparse budget again gives a conditional
half-six cleaner.

[Choose the cheaper charge at each source](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalBandDebit.lean#L46)
· [Exact minimum debit for fixed origins and signs](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalBandDebit.lean#L175)
· [Bound from using every eligible case](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalBandDebit.lean#L196)
· [Conditional cleaning with the minimum debit](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalBandDebit.lean#L207).

Each source row can use its own two-sided boundary tolerance.
Summed over the signed phases, that row contributes its length
times the smaller of the block width and twice its tolerance.
If twice the tolerance reaches the width, every incidence on
the row is marked. Such a row can pay for its chosen comparisons
without the reflected-rank test. Otherwise each chosen
comparison must pass that test at its source tolerance. The
same corner charges and retention inequality give a conditional
half-six cleaner.

[Exact signed phase count with row-specific tolerances](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L99)
· [Every incidence in a saturated band](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L85)
· [Joint cover for row-specific tolerances](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L161)
· [Conditional cleaning with row-specific tolerances](OnlineReachabilityPreservers/HalfSixShiftedReflectionExceptionDebit.lean#L267).

For fixed origins and signs, first minimize each source
row’s opposition debit at a prescribed tolerance. Then minimize
over integer tolerances from zero through the first saturated
one, \(\lceil L/2\rceil\). Clamping larger tolerances to that
endpoint preserves every chosen comparison’s eligibility and
preserves the debit. Adding the unchanged corner charges gives
the minimum among all rowwise tolerances and eligible choices.
This bound is at most the optimum with a shared tolerance, and
the same sparse retention inequality gives conditional cleaning.

[Best choice of comparisons at prescribed tolerances](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalRowwiseBandDebit.lean#L51)
· [Exact minimum over all row tolerances](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalRowwiseBandDebit.lean#L146)
· [Comparison with a shared tolerance](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalRowwiseBandDebit.lean#L183)
· [Conditional cleaning at the optimal debit](OnlineReachabilityPreservers/HalfSixShiftedReflectionOptimalRowwiseBandDebit.lean#L196).

Two disjoint pairs of reversed six-vertex rows give a strict
example. At width seven, use origins (2, 0, 3, 0) and signs
(+, −, +, −) in row order. The minimum repair debit is 72
with separate tolerances and 74 with one shared tolerance,
even when the shared tolerance may use saturation. At the
same factor-fourteen retention target, the rowwise budget
meets the allowance and every shared tolerance exceeds it.
The resulting capped half-six-free witness retains at least
two of the original twenty-four incidences within the
twelve-vertex and twelve-row budgets.

[Original rows exclude all full bridges](OnlineReachabilityPreservers/HalfSixShiftedReflectionRowwiseToleranceExample.lean#L33)
· [Exact rowwise debit of 72](OnlineReachabilityPreservers/HalfSixShiftedReflectionRowwiseToleranceExample.lean#L223)
· [Exact shared-tolerance minimum of 74](OnlineReachabilityPreservers/HalfSixShiftedReflectionRowwiseToleranceExample.lean#L239)
· [Strict budget comparison](OnlineReachabilityPreservers/HalfSixShiftedReflectionRowwiseToleranceExample.lean#L258)
· [Capped output at retention factor fourteen](OnlineReachabilityPreservers/HalfSixShiftedReflectionRowwiseToleranceExample.lean#L276).

For equal clipped spans, the exact one-way crossing charge is the
minimum of the common span, its complement, and the cyclic distance
between the transformed starting residues. The charge is symmetric
between the two directions. With opposite signs and equal rank gaps,
it depends only on the gap and the common reflected rank sum. Once
the upper rank bound reaches the first boundary, band eligibility is
also a residue test on that sum. In a reversed block of length
\(m\), there are exactly \(m-g\) ordered pairs at each positive
gap \(g<m\), so a gap-dependent debit can be summed over gaps.

[Exact equal-span phase count](OnlineReachabilityPreservers/HalfSixShiftedReflectionEqualSpan.lean#L8)
· [Number of pairs at each gap](OnlineReachabilityPreservers/HalfSixShiftedReflectionEqualSpan.lean#L63)
· [Band eligibility for equal sums](OnlineReachabilityPreservers/HalfSixShiftedReflectionEqualSpan.lean#L135)
· [Exact opposite-sign count](OnlineReachabilityPreservers/HalfSixShiftedReflectionEqualSpan.lean#L179)
· [Symmetry of both directed charges](OnlineReachabilityPreservers/HalfSixShiftedReflectionEqualSpan.lean#L202).

For a consecutively reversed block, starting ranks can be absorbed
into the origins for any two signs. With opposite signs, summing
by the rank gap gives the total charge in one direction.
A padded four-cycle of shared blocks gives a concrete application.
The four rows have 133 incidences, degree at most two, and no
half-bridge of any size. The intersection cycle also excludes
three-bridge corners. At width ten the exact per-source debit
is obtained from its two incident blocks. Every comparison in
each block has the same band eligibility.

[Group the charge of a reversed block by rank gap](OnlineReachabilityPreservers/HalfSixShiftedReflectionReversedBlocks.lean#L10)
· [Absorb the starting ranks into the origins](OnlineReachabilityPreservers/HalfSixShiftedReflectionReversedBlocks.lean#L60)
· [Padded four-cycle excludes every half-bridge](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleCases.lean#L61)
· [No three-bridge corner](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleCases.lean#L210)
· [Exact reduction of the source debit](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleCases.lean#L472).

On this four-cycle, the minimum debit over all origins and signs
is 394 with rowwise tolerances and 483 with a shared tolerance.
The rowwise witness uses origins \(0,2,7,9\), alternating signs,
and tolerances \(2,2,1,1\). The shared minimum is attained at
tolerance two. With 69 vertex slots and 40 row slots, the retention
factor ten criterion is satisfied with the rowwise debit.
It gives a half-six-free output retaining at least fourteen incidences
and meeting all four caps relative to its own averages.
This example compares the two repair-debit criteria.

[Exact minimum over rowwise tolerances](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleMinima.lean#L426)
· [Exact minimum over shared tolerances](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleMinima.lean#L455)
· [Capped half-six-free output](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleMinima.lean#L339).

For equal rank gaps, a crossed comparison whose reverse survives
has its first endpoint in a tail band and its last endpoint in a
complementary head band. Either band suffices for that comparison.
The widths are determined by the cyclic displacement, with the
negative phase sign exchanging the sides. Taking independent head
and tail widths on each selected source costs its row length times
their sum, clipped at the block width, across all phases. Exceptional
comparisons and protected corners keep their previous charges.
The sparse cleaning theorem uses this combined debit.

At width ten and corner span zero on the same four-cycle, a head
width of one on every row and tail widths (2, 2, 1, 1) cover every
opposite case at the previously specified origins and signs. The
debit is at most 330. This satisfies the factor-seven criterion and
gives a half-six-free output with at least nineteen incidences,
within the 69 vertex slots and 40 row slots and with all four
output-average caps.

[One-sided coverage for equal gaps](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricBand.lean#L224)
· [Exact head and tail band charge](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricBand.lean#L84)
· [Conditional asymmetric band cleaning](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricBand.lean#L434)
· [Four-cycle debit at most 330](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleAsymmetric.lean#L65)
· [Factor-seven output with at least nineteen incidences](OnlineReachabilityPreservers/HalfSixShiftedReflectionCycleAsymmetric.lean#L86).

When the signs are opposite, the two rank errors can also be bounded
independently for comparisons with unequal gaps. The last aligned
boundary at or before the tail-expanded start is the greatest
candidate. It fits exactly when it also meets the head allowance at
the end. Equal head and tail widths admit every original two-sided
band case and give the same debit on the same chosen cases.

[Exact aligned boundary test with independent errors](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricErrors.lean#L67)
· [Asymmetric coverage for reflected ranks](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricErrors.lean#L94)
· [Preserve original two-sided eligibility](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricBand.lean#L290)
· [Same debit at equal widths](OnlineReachabilityPreservers/HalfSixShiftedReflectionAsymmetricBand.lean#L391).

For \(r\) retained rows, let \(L=\lfloor3M/p\rfloor\), let \(D\) bound
their maximum degree, and let \(E\) count the chosen per-terminal
incidences for interior returns on overlong closing rows. When
\(3r\le p\), the linked-component packing gives \(q\le p\) pieces
with \(Lq\le Lr+2M\). The combined budget
\(64E+16(Dn+Lr)\le31M\) gives the same retention and four
output-average caps with the linked-component packing.

[Indexed joint charge](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L779)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1131).

At each terminal vertex, consider interior returns with an overlong
closing row. Choose all their closing incidences at that vertex or
all their final incidences there, whichever are fewer. The union
covers every qualifying return and counts the smaller set at each vertex.
The same \(M/64\) allowance applies to this sum, with the previous
packing, budget, and output-average hypotheses.

[Original closing rows](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L67)
· [Original final rows](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L74)
· [Cover using the smaller set per vertex](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L82)
· [Indexed output caps](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L729)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1080).

Several required corner pairs on a long row can fit in separate pieces.
Form the components generated by those pairs and the whole aligned
chunks within each row. If each component fits the width, the packing
keeps its vertices together and still aligns opposite comparisons.
Combining this packing with the per-terminal cover bound gives
the same output-average caps and retention guarantees \(M/64\)
for indexed rows and \(M/1152\) for distinct nonempty rows.

[Components of aligned chunks and corner pairs](OnlineReachabilityPreservers/HalfFiveLocalPartnerCleaning.lean#L514)
· [Pack the linked components](OnlineReachabilityPreservers/HalfFiveLocalPartnerCleaning.lean#L531)
· [Required bridge corner pairs](OnlineReachabilityPreservers/HalfSixShortThreeRowsTerminalPacking.lean#L193)
· [Half-six terminal packing](OnlineReachabilityPreservers/HalfSixShortThreeRowsTerminalPacking.lean#L279)
· [Indexed output caps](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L754)
· [Distinct nonempty output](OnlineReachabilityPreservers/HalfSixOriginalEarlyReturnCharge.lean#L1106).

When two-step returns cannot switch copies, a half-six bridge from
vertex splitting a half-six-free input projects to a directed
three-cycle at the terminal of a full three-bridge. Two inequalities on
copy ranks at the terminal suffice to exclude the collision. For
contiguous row pieces in inherited arrival order, assume endpoints on a
parent stay together whenever their reverse comparison survives on another
parent. It then
suffices to exclude crossed two-step returns on parents belonging to a full
three-bridge. When every original full three-bridge has its terminal
and rows outside every directed triangle on three distinct rows, the
two width splits preserve half-six exclusion after opposite pruning
and restriction. For simple half-six-free input with positive budgets
and \(M\ge\max(n,p)\), an indexed output-average witness retains
\(M/392\) within both budgets and all four caps. With distinct nonempty
simple input, \(M\ge n\) suffices and the distinct nonempty witness
retains \(M/7056\). Unrestricted half-six output-average cleaning
remains open.
[Terminal collision](OnlineReachabilityPreservers/HalfSixTerminalRanks.lean#L14)
· [Terminal arrival order](OnlineReachabilityPreservers/HalfSixTerminalRanks.lean#L141)
· [Exact test for the vertex split](OnlineReachabilityPreservers/HalfSixTerminalBlockTest.lean#L176)
· [Sufficient test for both splits](OnlineReachabilityPreservers/HalfSixTerminalBlockTest.lean#L192)
· [Path-cut test](OnlineReachabilityPreservers/CyclicSplits.lean#L1222)
· [Projection of the condition](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L94)
· [Both width splits on unique input](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L280)
· [Indexed output averages](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L328)
· [Literal output averages](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L374).

For unique intersections, the standard vertex blocks can admit a
shared terminal. In each six-row terminal pattern whose last cycle
row precedes the river, the first cycle row must arrive no later
than the last cycle row. Rows supporting full three-bridges must
still avoid directed three-row triangles for the path split. This
condition on the opposite-pruned rows gives the same indexed and
literal output-average conclusions. The input still has simple
half-six-free rows and the same budget and mass bounds. Unrestricted
half-six cleaning remains open.
[Arrival and row conditions](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L157)
· [Standard width splits](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L269)
· [Indexed output averages](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L315)
· [Literal output averages](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L360).

The supporting-row test only needs the intervals forced by an
opposite-slot repeat. On a directed three-row cycle, the step on the
shared row must avoid strictly containing a full three-bridge arc.
It must also avoid a full three-bridge river that starts before the
step's left endpoint and ends strictly between its endpoints. With the
same terminal arrival test on opposite-pruned rows the standard splits
give the same two output-average witnesses at cutoff six. There is a
five-row all-size half-bridge-free example for which this test passes
even though the full three-bridge and the cycle share a row.
[Intervals](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L121)
· [Standard width splits](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L232)
· [Indexed output averages](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L291)
· [Literal output averages](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L342)
· [Passing example](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L472)
· [All widths](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L515).

A simple half-six-free family with positive budgets and
\(M\ge\max(n,p)\) meets the original-average caps after a supplied
unique-intersection sublist repair carrying at least \(9M/16\), provided
the repaired family's full three-bridge terminals and supporting rows
avoid every directed triangle on three distinct rows. The indexed witness keeps \(M/104\)
within both budgets. After opposite pruning, use the pruned family to
test directed triangles on three distinct rows and full three-bridges.
Delete the source incidence of each triangle step whose row supports a
full three-bridge or whose source is a terminal of one.
The number of distinct selected incidences is the exact additional
loss. With \(9M+16C\le16K\), where \(K\) is the pruned mass and \(C\) the
loss, the same caps and retention follow. For distinct nonempty simple
input, \(M\ge n\) suffices and the witness is distinct and nonempty.
[Exact overlap repair](OnlineReachabilityPreservers/HalfSixTriangleRepair.lean#L64)
· [Mass accounting](OnlineReachabilityPreservers/HalfSixTriangleRepair.lean#L94)
· [Supplied sublist repair](OnlineReachabilityPreservers/HalfSixTriangleRepair.lean#L113)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixTriangleRepair.lean#L137)
· [Literal witness](OnlineReachabilityPreservers/HalfSixTriangleRepair.lean#L165).

With the same original input, retaining \(13M/24\) in a supplied
sublist repair with the triangle condition and unique intersections
suffices. Retaining \(5M/12\) suffices if the repair uses at most half
the original row budget. Both cases give \(M/288\) and all four
original-average caps within both original budgets. For the canonical
charge, \(13M+24C\le24K\) is sufficient, or \(5M+12C\le12K\) with
the smaller support. Its deletion steps preserve the nonempty row
labels, so the smaller-support clause applies on indexed input
with enough empty rows. The literal theorem can use either mass test
with a supplied repair. When the pruned rows already satisfy the
triangle condition, a mean length of at most twelve among nonempty
original rows guarantees \(13M/24\) after pruning. The unrestricted
case remains open.
[Indexed supplied repair](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L74)
· [Indexed charge test](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L102)
· [Literal charge test](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L136)
· [Row-count preservation](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L256)
· [Literal supplied repair](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L289)
· [Indexed mean-length test](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L197)
· [Distinct nonempty mean-length test](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L214).

For a supplied repair with unique intersections and the triangle
separation condition, the \(5M/12\) test also works on at most \(n/2\)
occupied vertices. The quadratic trim keeps all split vertex labels
and crops row pieces. The final peeling can remove vertices and rows.
The original budgets, \(M/288\) retention and all four original-average
caps hold. For the canonical repair it suffices
that \(5M+12C\le12K\) with this vertex bound, including for distinct
nonempty input. The earlier total-mass and row-support tests are still
available. The input is simple and half-six-free, with positive budgets
and \(M\ge\max(n,p)\) in the indexed case or \(M\ge n\) in the
literal case. The unrestricted cleaning claim remains open.
[Dense vertex-support trim](OnlineReachabilityPreservers/FrozenVertexSupportTrimming.lean#L14)
· [Supplied repair](OnlineReachabilityPreservers/HalfSixTriangleVertexBudgets.lean#L14)
· [Canonical threshold](OnlineReachabilityPreservers/HalfSixTriangleVertexBudgets.lean#L60)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixTriangleVertexBudgets.lean#L71)
· [Literal witness](OnlineReachabilityPreservers/HalfSixTriangleVertexBudgets.lean#L103).

One may choose either comparison endpoint in either member of a mixed
triangle pair. Such an incidence cover is equivalent to triangle
separation after erasure on simple rows. A minimum cover on actual
incidences has size at most the canonical source charge. Use a cover
after opposite pruning. The charge is the number of selected incidences
present in the pruned rows. The resulting half-six witness has the four
original-average caps, original budgets and mass at least \(M/288\)
under \(13M+24C\le24K\), or under \(5M+12C\le12K\) with either occupied
support at most half its budget. The indexed theorem uses simple
half-six-free input, positive budgets and \(M\ge\max(n,p)\). For
such input with distinct nonempty rows, \(M\ge n\) suffices and the
witness is distinct and nonempty.
[Cover definition](OnlineReachabilityPreservers/HalfSixTriangleCover.lean#L25)
· [Erasure equivalence](OnlineReachabilityPreservers/HalfSixTriangleCover.lean#L34)
· [Smallest cover](OnlineReachabilityPreservers/HalfSixTriangleCover.lean#L107)
· [Indexed original caps](OnlineReachabilityPreservers/HalfSixTriangleCover.lean#L127)
· [Literal original caps](OnlineReachabilityPreservers/HalfSixTriangleCover.lean#L172).

At \((n,p,M)=(39,4,78)\), the four-row chain excludes all full
bridges and has pruned mass 42. The total-mass test fails with zero
charge. At most two occupied rows have mass at most 28, and at most
nineteen occupied vertices have mass at most 22. Thus no erasure meets
either smaller-support test. The empty set is a cover and low-mass
cleaning gives an original-average witness within both budgets.
[Original hypotheses and mass](OnlineReachabilityPreservers/HalfSixTriangleCoverLimits.lean#L49)
· [Exact budget obstruction](OnlineReachabilityPreservers/HalfSixTriangleCoverLimits.lean#L127)
· [Empty cover and cleaner](OnlineReachabilityPreservers/HalfSixTriangleCoverLimits.lean#L196).

A fixed simple ordered template can be relabeled into every support
of an incidence graph. Girth above \(2k\) lifts its full bridge
exclusion through \(k\). Girth above four makes the global opposite
pruning exactly equal to assembling the relabeled local pruned rows.
[Relabeled rows](OnlineReachabilityPreservers/HighGirthSupportTemplate.lean#L14)
· [Pairwise intersections](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1380)
· [Bridge exclusion](OnlineReachabilityPreservers/HighGirthSupportTemplate.lean#L105)
· [Local pruning](OnlineReachabilityPreservers/HighGirthSupportTemplate.lean#L135).

For every prescribed cutoff, high-girth supports give a dense
full-bridge-free family through the larger of that cutoff and six,
with positive vertex budget \(n\), path budget \(4n\), mass \(78n\) and
opposite-pruned mass \(42n\). Its pruned rows have an empty triangle
cover. Every erasure fails all three cover budget tests. The forward
blocks separately give a full-bridge-free distinct nonempty witness
with \(3n\) rows, mass \(39n\) and all four original-average caps.
[Dense limit of the tests](OnlineReachabilityPreservers/HalfSixDenseCoverLimits.lean#L43).

A supplied sublist repair with unique intersections and the half-six
terminal arrival and row conditions suffices when it retains at least
\(M/r\) for a natural factor \(r\). This gives retention \(M/(392r)\)
with indexed rows and \(M/(7056r)\) with distinct nonempty
rows, using both original budgets and all four output-average caps.
The same result follows from a cover after opposite pruning with
\(M+rC\le rK\) for the actual charge. The starting rows are simple
and half-six-free, with positive budgets and \(M\ge\max(n,p)\) for
indexed or \(M\ge n\) for distinct nonempty input.
[Indexed supplied repair](OnlineReachabilityPreservers/HalfSixRepairOutputAverage.lean#L124)
· [Distinct nonempty supplied repair](OnlineReachabilityPreservers/HalfSixRepairOutputAverage.lean#L139)
· [Indexed cover](OnlineReachabilityPreservers/HalfSixRepairOutputAverage.lean#L175)
· [Distinct nonempty cover](OnlineReachabilityPreservers/HalfSixRepairOutputAverage.lean#L198).

A further repair after opposite pruning chooses one candidate successor
per label. Each row keeps one class, including only labels with a strict
comparison to that successor. In any retained comparison both labels
share the successor. The half-three exclusion and unique
intersections make the comparison increase the lexicographic rank
given by the arrival of the successor comparison and the position
of the label on that row. Every directed triangle is thereby excluded.
A retained mass of at least \(M/r\) gives indexed output at factor
\(392r\) and distinct nonempty output at factor \(7056r\).
If all rows use a single successor, averaging can certify this retained
mass through the sum of outdegrees weighted by the pruned degrees.
A sufficient condition is that nonterminal labels have pruned degree
at least \(M/(An)\) and there are at least \(n^2/B\) pruned
comparisons, for positive \(A,B\). This yields indexed factor
\(392AB\). The constant-fraction condition is still open for general
half-six input.
[Common-successor order](OnlineReachabilityPreservers/HalfSixCommonSuccessor.lean#L18)
· [Increasing rank on retained rows](OnlineReachabilityPreservers/HalfSixCommonSuccessor.lean#L67)
· [Indexed class repair](OnlineReachabilityPreservers/HalfSixCommonSuccessor.lean#L107)
· [Distinct nonempty class repair](OnlineReachabilityPreservers/HalfSixCommonSuccessor.lean#L324)
· [Strict comparison count](OnlineReachabilityPreservers/HalfSixCommonSuccessor.lean#L178)
· [Weighted mass identity](OnlineReachabilityPreservers/HalfSixCommonSuccessor.lean#L208)
· [Weighted successor test](OnlineReachabilityPreservers/HalfSixCommonSuccessor.lean#L255)
· [Comparison density and degree floor](OnlineReachabilityPreservers/HalfSixCommonSuccessor.lean#L284).

A strict comparison rank on a supplied repair protects both vertex splitting
and contiguous row splitting at every half-bridge cutoff. The projection
is injective along the detour, and separation by rank preserves the last
arc's arrival comparison. Hence an increasing repair retaining at least
\(M/r\) gives an indexed output-average witness at factor \(392r\).
Successor classes give such a rank after opposite pruning for any cutoff
at least three. Distinct nonempty inputs yield distinct nonempty output
at factor \(7056r\). In either mode, an increasing repair retaining at
least \(17M/18\) gives a starting-average witness retaining at least
\(M/32\), with both original budgets and all four caps.
[Preservation under both splits](OnlineReachabilityPreservers/SuccessorRankCleaning.lean#L14)
· [Output-average cleaning after an increasing repair](OnlineReachabilityPreservers/SuccessorRankCleaning.lean#L51)
· [Indexed successor-class witness](OnlineReachabilityPreservers/SuccessorRankCleaning.lean#L77)
· [Distinct nonempty successor-class witness](OnlineReachabilityPreservers/SuccessorRankCleaning.lean#L107)
· [Starting-average cleaning after an increasing repair](OnlineReachabilityPreservers/SuccessorRankCleaning.lean#L154).

The one-class-per-row repair has an upper bound of \(n+p\) on any
full-three-free family with unique row intersections. For each retained
label different from its assigned successor, at most one row containing
that successor can retain the label. A row omitting its successor can
retain at most one label, since two create a full three-bridge.
Counting those rows and the incidences at the successors gives the
bound. Prime moment rows give examples with arbitrarily high density
at every fixed cutoff of at least three. They already have the four
output-average caps and yet fail the successor-class mass condition for
any prescribed constant factor. This includes allowing a label to use
itself as its successor. The examples isolate a limit of this repair.
[Incidence cap](OnlineReachabilityPreservers/SuccessorClassCapacity.lean#L15) · [Dense regular examples](OnlineReachabilityPreservers/SuccessorClassCapacity.lean#L110).

Another half-six repair removes all full three-bridges after opposite
pruning. A full three-bridge contributes a pair of terminal incidences,
on the river and the last detour arc. A maximum disjoint packing of
these pairs gives a cover of size at most \(2B\) when there are at most
\(B\) pairs in any packing. If \(M+2rB\le rK\), with original mass \(M\)
and pruned mass \(K\), the repair supplies indexed and distinct
nonempty witnesses with factors \(392r\) and \(7056r\), respectively.
The two original budgets and all four output-average caps apply.
[Exact cover test](OnlineReachabilityPreservers/HalfSixFullThreeRepair.lean#L70) · [Terminal pair packing](OnlineReachabilityPreservers/HalfSixFullThreeRepair.lean#L151) · [Indexed witness](OnlineReachabilityPreservers/HalfSixFullThreeRepair.lean#L169) · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixFullThreeRepair.lean#L211).

The terminal pairs can be restricted to three-bridges that participate
in a backward terminal pattern or a return interval on a shared row.
These pairs still suffice to cover all half-six interval obstructions.
The same charge and output-average factors apply with the packing
bound for this smaller family.
[Relevant pair packing](OnlineReachabilityPreservers/HalfSixRelevantTerminalPairs.lean#L54) · [Indexed witness](OnlineReachabilityPreservers/HalfSixRelevantTerminalPairs.lean#L80) · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixRelevantTerminalPairs.lean#L102).

The cycle side of each of these patterns also supplies a three-cell
set, one starting incidence for each triangle comparison. A maximal
disjoint packing of these sets gives a cover by taking its union.
If the indexed retention bound with factor \(392r\) fails, each side
has a pairwise disjoint packing. With pruned mass \(K\), their
unions have an intersection of size \(J\) satisfying \(rK<2M+rJ\).
The common incidences serve as both bridge terminals and cycle starts.
[Cycle-start cover](OnlineReachabilityPreservers/HalfSixRelevantCycleStarts.lean#L91) · [Common-incidence bound](OnlineReachabilityPreservers/HalfSixRelevantCycleStarts.lean#L111).

For any fixed interval witness pair in a unique-intersection family,
the terminal pair and the three cycle-start incidences are disjoint.
The backward terminal pattern uses separate rows. For the shared
return-interval pattern, a common terminal-start incidence would
exclude a shared return interval between that bridge and that cycle.
The resulting five-incidence sets give a cover of size at most
\(5B\) when every disjoint packing of them has at most \(B\) sets.
The post-pruning condition \(M+5rB\le rK\) then gives the same
indexed and distinct nonempty output-average guarantees.
[Disjoint projections](OnlineReachabilityPreservers/HalfSixCommonRoleSeparation.lean#L110) · [Five-incidence sets](OnlineReachabilityPreservers/HalfSixCommonRoleSeparation.lean#L141) · [Projected packing cover](OnlineReachabilityPreservers/HalfSixCommonRoleSeparation.lean#L181) · [Indexed witness](OnlineReachabilityPreservers/HalfSixCommonRoleSeparation.lean#L211) · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixCommonRoleSeparation.lean#L233).

A second projection assigns two occupied incidences to each interval
test. A backward terminal pattern gives two occurrences of its
terminal label. A shared return interval gives the cycle start
and the end of the bridge comparison on the shared row. Hitting
these pairs suffices for the interval cover. If their matching
number after opposite pruning is at most \(B\), an occupied mask
costs at most \(2B\) incidences. With original mass \(M\) and pruned
mass \(K\), the condition \(M+2rB\le rK\) gives indexed factor \(392r\)
and distinct nonempty factor \(7056r\) at the output averages.
[Row and column pairs](OnlineReachabilityPreservers/HalfSixRowColumnPairs.lean#L41) · [Matching cover](OnlineReachabilityPreservers/HalfSixRowColumnPairs.lean#L119) · [Indexed witness](OnlineReachabilityPreservers/HalfSixRowColumnPairs.lean#L138) · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixRowColumnPairs.lean#L160).

A product coloring supplies another cover. Choose proper cell colorings
with \(a\) colors on the row-edge graph and \(b\) on the column-edge graph.
Adjacent cells differ in at least one coordinate of the product color. Keeping
a largest class retains at least a \(1/(ab)\) fraction of the pruned
mass. The output-average factors relative to the original mass are
\(784ab\) for indexed rows and \(14112ab\) for distinct nonempty rows.
[Largest product color class](OnlineReachabilityPreservers/HalfSixRowColumnColoring.lean#L12) · [Indexed witness](OnlineReachabilityPreservers/HalfSixRowColumnColoring.lean#L67) · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixRowColumnColoring.lean#L112).

The color counts can also vary by row and by label. For local counts
\(a_i,b_x\), choose weights \(q_i,w_x\) with \(a_i q_i\le Q\) and
\(b_x w_x\le W\), where \(Q,W\) are positive. Choose a largest
weighted class in each row, then a largest remaining class in each
column. For \(S=\sum_{(i,x)}q_iw_x\) over the pruned incidences, the
surviving mass is at least \(S/(QW)\). If \(QWM\le r S\), the
indexed and distinct nonempty factors are \(392r\) and \(7056r\).
[Weighted color selection](OnlineReachabilityPreservers/HalfSixWeightedRowColumnColoring.lean#L28) · [Indexed witness](OnlineReachabilityPreservers/HalfSixWeightedRowColumnColoring.lean#L153) · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixWeightedRowColumnColoring.lean#L200).

After an initial occupied erasure on the pruned rows, form the actual
pair graph again. Even a pair with both endpoints still present can
disappear if every witnessing pattern loses a comparison. If the residual
has \(K_0\) cells and at most \(D K_0\) distinct projected pairs, an
independent set keeps at least \(K_0/(2D+1)\) cells. The two erasures
compose into a cover on the pruned rows. If \(M\le c K_0\), the
indexed and distinct nonempty output-average factors are
\(392c(2D+1)\) and \(7056c(2D+1)\), within both original budgets.
With an empty initial erasure, opposite pruning permits \(c=2\).
[Projected pair count](OnlineReachabilityPreservers/HalfSixResidualPairDensity.lean#L15) · [Residual pair cover](OnlineReachabilityPreservers/HalfSixResidualPairDensity.lean#L31) · [Indexed witness](OnlineReachabilityPreservers/HalfSixResidualPairDensity.lean#L64) · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixResidualPairDensity.lean#L104)

On simple rows, erasure cannot introduce projected pairs. Its
recomputed graph is a subgraph of the original graph induced on
surviving cells. The recomputed graph is empty exactly when the
erasure is an interval cover. The inclusion can be strict on a
half-bridge-free family. In the five-row prefix example, erasing
row 1's incidence at label 4 breaks the sole full three-bridge.
The original pair on row 2 at labels 1 and 2 survives as two occupied
cells, and the recomputed graph is empty.
[Subrows](OnlineReachabilityPreservers/HalfSixProjectedPairMonotonicity.lean#L15) · [Induced graph bound](OnlineReachabilityPreservers/HalfSixProjectedPairMonotonicity.lean#L42) · [Empty graph](OnlineReachabilityPreservers/HalfSixProjectedPairMonotonicity.lean#L56) · [Exact cover test](OnlineReachabilityPreservers/HalfSixProjectedPairMonotonicity.lean#L83) · [Strict five-row example](OnlineReachabilityPreservers/HalfSixProjectedPairMonotonicity.lean#L98)

The cover can test only the backward compatible terminal patterns
while retaining the supporting row tests. Any cover of all mixed
pairs satisfies this arrival-sensitive test. A six-row half-free
example with a shared terminal passes the new test with the empty
set. As before, an arrival-sensitive cover on the pruned rows gives
the same output-average witnesses from \(M+rC\le rK\).
[Implication from the stronger cover](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L41)
· [Exact erasure condition](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L129)
· [Strict six-row example](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L396)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L164)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L187).

A cover after opposite pruning can use the weaker interval condition
for the shared rows. The exact erasure equivalence preserves the
backward-terminal test and uses only comparisons whose endpoints
belong to the two triangles. The smallest supported interval cover
costs at most every supported arrival-sensitive cover. The same
\(M+rC\le rK\) condition and input hypotheses give both output-average
conclusions. In the five-row shared-row example the interval cover
may be empty and the arrival-sensitive cover must have positive charge.
[Weaker cover implication](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L34)
· [Exact erasure condition](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L137)
· [Minimum charge](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L212)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L235)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L258)
· [Strict example](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L421).

A half-six interval cover may also satisfy the original-average caps.
The kept mass pays the sum of the two integral quadratic trim bounds
at the actual factor-four widths, the frozen lower-cap peeling budget,
and the requested retention. Both original supports remain within
budget. The same dense obstruction to the three older tests passes
the rounded-width test at empty deletion and retention \(M/512\).
[Width charge](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L14)
· [Indexed original averages](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L52)
· [Literal original averages](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L80)
· [Dense instance](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L181).

Peeling at the original lower caps can use the largest integer
strictly below each cap as its per-label charge. The integer bound
uses the actual two rectangle supports. Combined with the integral
width loss and the interval cover, it preserves all four original
caps and both budgets. The same dense family passes at empty deletion
with mass at least \(M/19\).
[Integer peeling](OnlineReachabilityPreservers/FrozenRoundedWidthTrimming.lean#L12)
· [Generic rounded trim](OnlineReachabilityPreservers/FrozenRoundedWidthTrimming.lean#L135)
· [Indexed original averages](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L110)
· [Literal original averages](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L138)
· [Dense instance](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L234).

At half cutoff six, take simple input with positive budgets at most
\(M\). Supply reverse-partner covers on the original rows of total
size \(b\), and an interval-triangle incidence cover on the opposite-pruned
rows whose actual erasure costs \(c\). Then \(L=\max(0,M-b-c)\)
lower-bounds the remaining mass. Let \(A\)
and \(B\) be the integer trim denominators \(4n\lfloor4M/n\rfloor\)
and \(4p\lfloor4M/p\rfloor\), and let \(C\) be the lower-cap charge.
The strict test \(CAB+L^2(A+B)<LAB\) pays both rounded crop losses
and the exact lower-cap charge. Enough mass for a positive block
suffices because disjoint copies retain at least \(M/8\), with both
original budgets and all four original caps. The test also gives a
distinct nonempty witness from distinct nonempty input. The general
half-six cleaning statement remains open.
[Charge from a lower mass bound](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L15)
· [Integer charge test](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L56)
· [Indexed combined-cover witness](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L132)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L162).

The exact rounded charges can also be checked at only the lower
mass \(L\) and its successor \(L+1\), using the successor only if
\(L<M\). Passing these checks is equivalent to paying the strict
charge at every integer mass between \(L\) and \(M\). A gap of
\(d\ge2\) allows each rounded width charge to grow by at most
\(\lceil d/6\rceil\), and twice that bound is at most \(d\).
Both floor terms can jump at the first step, which is why the
successor check matters. The continuous charge test implies both
integer checks. With the same two covers at half cutoff six, the
integer checks give at least \(M/8\) within both original budgets
and all four original caps.
[Exact two-mass criterion](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L205)
· [Continuous test implies both checks](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L234)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L259)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L287).

For simple half-six-free input, a single deletion set on the original
paths can hit a corner of every four-incidence rectangle formed by
rows sharing two vertices, and cover the interval-triangle conflicts.
After erasure, any two rows share at most one vertex and the interval
split tests hold. Each erased incidence is counted once. At half cutoff six,
with positive original budgets at most \(M\), the exact positive
trim and peeling margin gives retention at least \(M/8\) with the
four original-average caps. If the joint erasure leaves at least
\(M/r\), measuring caps at the witness's own averages instead gives
retention at least \(M/(392r)\) for indexed rows and
\(M/(7056r)\) for distinct nonempty rows. Both use the original budgets.
[Joint incidence cover](OnlineReachabilityPreservers/HalfSixJointIncidenceCover.lean#L14)
· [Unique intersections and safe intervals](OnlineReachabilityPreservers/HalfSixJointIncidenceCover.lean#L21)
· [Original averages](OnlineReachabilityPreservers/HalfSixJointIncidenceCover.lean#L46)
· [Distinct nonempty original averages](OnlineReachabilityPreservers/HalfSixJointIncidenceCover.lean#L101)
· [Output averages](OnlineReachabilityPreservers/HalfSixJointIncidenceCover.lean#L79)
· [Distinct nonempty output averages](OnlineReachabilityPreservers/HalfSixJointIncidenceCover.lean#L122).

For every finite half-bridge cutoff at least six, a dense family of
distinct nonempty simple rows separates the two rounded sufficient
tests. One increasing row and four reversed blocks on each high-girth
support give \(101n\) incidences within budgets \(n,5n\). Canonical
opposite pruning leaves \(53n\) and its trim and peeling charge is
at least \(53n\). A joint mask leaves \(56n\), strictly above that
mass's charge. The supports confine any directed comparison triangle
on distinct rows to one template, which has none. The joint cover
therefore gives a distinct nonempty witness at cutoff six with mass
between \(M/8\) and \(M\) and all four original-average caps inside
both original budgets. The failed pruning test establishes a
limitation of that sufficient criterion.
[Dense separation and witness](OnlineReachabilityPreservers/HalfSixDenseJointCover.lean#L304)
· [Exact template masses](OnlineReachabilityPreservers/HalfSixDenseJointCover.lean#L250)
· [Girth confines directed triangles](OnlineReachabilityPreservers/HighGirthJointIncidenceCover.lean#L12)
· [Lift the joint mask](OnlineReachabilityPreservers/HighGirthJointIncidenceCover.lean#L163).

For a simple template of paths with a local joint cover, lift the
same mask along supports of girth greater than six. Repeated
intersections stay within a support. A three-bridge and a directed
triangle sharing a row also lie within a single support, so the local
return-interval check suffices for every shared row. The lifted mask
is a cover exactly when the following condition holds in the erased
template. If a rooted directed triangle on an earlier support shares
its root with a three-bridge terminal on a later support, the first
cycle row must be no later than the last. The two local orderings and
the embeddings determine this test. Two copies of the benign
six-row example glued at one vertex have an acyclic support graph.
They remain half-bridge-free at all cutoffs, but their empty local
masks fail to cover a backward cross-support terminal pattern.
[Shared-row transfer](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L304)
· [Exact terminal-role criterion](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L495)
· [Two-copy counterexample](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L913).

Supports may carry different numbers and shapes of rows. Each row
lies in its assigned support. Above support incidence girth four,
unique row intersections are equivalent to unique intersections within
each support. Above six, interval-triangle safety is equivalent to
local safety together with the cross-support terminal arrival condition.
For simple original rows, these are the exact tests on the rows left
by any single joint incidence mask. Local row order is inherited from
the overall arrival order, which may interleave supports. When ownership
is monotone in that order, the cross-support test can be written using
bridges and cycles from the two local families. Above twice a prescribed
cutoff, both half and full bridge exclusions are equivalent to the
corresponding exclusions on each support.
[Exact joint-mask criterion](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L215) · [Unique intersections by support](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L194) · [Interval safety by support](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L71) · [Ordered support roles](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L141) · [Half-bridge exclusion by support](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L109) · [Full-bridge exclusion by support](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L125).

If no vertex of the erased template is both a full three-bridge
terminal and a backward cycle root, one extra label per conflicting
ambient vertex suffices. Move terminal occurrences at those vertices
to the extra labels. The projection is injective on support-incidence
edges, so the original support girth is preserved as a lower bound.
The resulting embedding lifts the same local joint mask. Any
projected refinement that satisfies the terminal-role test and retains
a label over each original vertex needs at least this many total
labels, since a conflicting pair needs two labels in its fiber.
The two-copy example is repaired by increasing the vertex budget
from nine to ten and keeps all paths and every finite half-bridge cutoff.
[Refinement with one duplicate per conflict](OnlineReachabilityPreservers/HighGirthTerminalRefinement.lean#L179) · [Minimum vertex budget](OnlineReachabilityPreservers/HighGirthTerminalRefinement.lean#L147) · [One-label repair](OnlineReachabilityPreservers/HighGirthTerminalRefinement.lean#L208).

The exact budget also allows a vertex of the erased template to play
both roles. At an original vertex, draw a conflict from an earlier
owner with a backward cycle rooted there to a later owner with a full
three-bridge ending there. A vertex with no conflict keeps one label. Otherwise,
the first root owner, the last terminal owner, and the owners with
both an incoming and an outgoing conflict all need different labels.
Ranking the internal owners in arrival order and reserving the first
and last labels supplies exactly that many copies. Summing the label
counts gives the least budget among refinements that project onto
all original labels and lift the same local joint mask at support
girth greater than six. With disjoint local roles the formula reduces
to one extra label per conflicting vertex. For a simple local template
that is half-bridge-free through cutoff \(k\), support girth greater
than \(2k\) transfers that half-bridge exclusion to the refinement.
[Label count](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L172)
· [Lift the joint mask](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L275)
· [Sharp budget](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L296)
· [Disjoint roles](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L353)
· [Preserve half-bridge exclusion](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L363).

Return the ranked repair to the original vertex labels by retaining
one copy per vertex. Select the copy of greatest degree in the erased
family. This choice gives sublists of the original rows, unique
intersections and safe return intervals and terminal arrivals. If
\(d_v\) copies belonged to original vertex \(v\), its refined incidence
mass after mask erasure is at most \(d_v\) times its surviving degree.
Summing this bound controls the loss using the exact fiber counts.
With at most \(d\) copies at each vertex and local retention at least
\(1/r\), the indexed witness retains at least \(M/(392rd)\) and the
distinct nonempty witness retains at least \(M/(7056rd)\), with all
four caps measured at the output averages. The copy bound is at most
the number of owners when positive, and at most two with disjoint
terminal roles in the erased template. Both witnesses require a
simple template with a supplied local joint cover, support girth
greater than six, and half-six exclusion for the original glued input.
For original-average caps, let \(K\) be the total refined mass after
mask erasure. The inequality \(dL\le K\) guarantees at least \(L\)
incidences after projecting. A positive continuous width-and-peeling
margin at \(L\) pays the integer charges.
The same original budgets then suffice for retention at least \(M/8\).
[Exact fiber counts](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L378)
· [Two-copy bound](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L414)
· [Most frequent copy](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L146)
· [Repair inside the original budgets](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L676)
· [Indexed output averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L697)
· [Distinct nonempty output averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L789)
· [Indexed original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L756)
· [Distinct nonempty original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L820).

The projection loses exactly the incidences on the refined labels
that were not selected. The number of unselected labels is the exact
increase \(E\) in the ranked vertex budget, since the projection keeps
one refined label per original vertex. Every refined degree is at
most the degree of its image in the original input. With maximum
original degree at most \(D\), the same representative selection
therefore loses at most \(DE\) incidences from the post-mask refined
mass \(K\). In particular, \(L+DE\le K\) gives a projected mass floor
\(L\) usable in the original-average width-and-peeling test. Its
strict positive margin yields retention at least \(M/8\), both
original budgets and all four original caps, for indexed and for
distinct nonempty witnesses. The half-six exclusion hypothesis
again applies to the original glued family.
[Exact discarded mass](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L172)
· [Weighted and additive bounds](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L650)
· [Indexed original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L883)
· [Distinct nonempty original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L915).

A simple original row uses any original vertex at most once, so the
refined degrees over \(v\) together contribute at most its original
degree \(d(v)\). Keeping the largest of \(c(v)\) refined degrees loses
at most \(\lfloor(c(v)-1)d(v)/c(v)\rfloor\) at \(v\). The sum \(C\) of
these charges is at most \(\lfloor D/2\rfloor E\) when \(d(v)\le D\) for
every \(v\). When terminal roles are disjoint after erasure, exactly the
conflicting vertices get a second copy. The charge there is the sum of
their original degrees halved and rounded down. The same projection
meets the weighted and the sharper additive bounds. The condition
\(L+C\le K\) supplies a mass floor for the continuous width test in
both the indexed and distinct nonempty conclusions.
[Fiber degrees](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L264)
· [Per-vertex bound](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L621)
· [Exact disjoint-role charge](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L336)
· [Indexed original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L852)
· [Distinct nonempty original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L949).

A dense instance separates the two sufficient estimates. For every
prescribed finite input half cutoff, the construction augments the
six-row template with a disjoint degree-17, width-17 family on \(N\)
vertices and rows. The filler has enough incidence girth to exclude
directed row triangles and full bridges up to the prescribed cutoff
or six, whichever is larger. The augmented template needs no local
incidence deletions. Two copies share one conflicting ambient label,
and their support incidence graph is acyclic. The original budgets are
\(2N+9\) vertices and \(2N+12\) rows, with mass \(M=34N+24\) and
maximum degree at most 17. The exact refined vertex budget adds one
label, with largest fiber size two. With exact integer widths and
peeling charge, the continuous width-margin test passes at the
degree-bound floor \(M-17\) and fails at the uniform floor \(M/2\).
The single conflicting vertex has degree six, so its contribution to
the per-vertex charge is three. The sharper floor \(M-3\) passes the
width-margin test and yields an indexed half-six witness retaining at
least \(M/8\) under the original averages and within the original budgets.
[Regular high-girth filler](OnlineReachabilityPreservers/RegularBridgeFreePaths.lean#L134)
· [Acyclicity of two supports](OnlineReachabilityPreservers/HighGirthAdditiveDenseExample.lean#L31)
· [Width margin comparison](OnlineReachabilityPreservers/HighGirthAdditiveDenseExample.lean#L155)
· [Dense instance and exact charge](OnlineReachabilityPreservers/HighGirthAdditiveDenseExample.lean#L676).

The same maximum-degree selection also admits a charge using the
degree \(d_{\rm kept}(v)\) in the masked rows on the original labels.
These degrees equal the total refined degrees over their respective
fibers. The charge is \(\sum_v\lfloor(c(v)-1)d_{\rm kept}(v)/c(v)\rfloor\).
The copy counts \(c(v)\) still come from the masked template in both
charge formulas. The new charge is at most the original-degree charge.
With disjoint terminal roles after erasure it sums half the surviving
degree rounded down over the conflicting vertices. The original-average
criterion uses \(L+C\le K\) as its mass-floor condition. The output-average
criterion \(M+rC\le rK\) gives retention at least \(M/(392r)\) for indexed
rows and \(M/(7056r)\) for distinct nonempty rows. The latter conclusion
assumes the original glued rows are distinct and nonempty. Here \(M\) is
the starting mass, \(K\) the post-mask mass, and \(C\) the surviving-degree
charge.

An indexed two-copy example appends two singleton rows to each local
template. A two-incidence local mask erases their sole incidences in
each copy, leaving the corresponding indexed rows empty. The starting
mass is 28 and the surviving mass is 24. The only
conflicting vertex has one extra label and its degree drops from eight
to six. The charge decreases from four to three and the certified
floor increases from 20 to 21. The width test at 21 gives a half-six
witness within both original budgets with all four original-average
caps and at least one eighth of the starting mass.
[Surviving fiber degree](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L368)
· [Disjoint-role charge after erasure](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L416)
· [Same projection with the sharper charge](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L590)
· [Indexed original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L983)
· [Distinct nonempty original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1014)
· [Indexed output averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1047)
· [Distinct nonempty output averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1082)
· [Exact two-copy example](OnlineReachabilityPreservers/HighGirthRetainedChargeExample.lean#L192).

Adding incidences to a joint deletion mask preserves coverage and
weakly lowers the number of copies needed over each ambient vertex.
The surviving-degree projection charge also weakly decreases. The
surviving mass \(K\) can drop at the same time, so the certified floor
\(K-C\), with natural subtraction, can increase or decrease.
The finite optimization over supported joint covers attains the
largest certificate among all joint-cover masks. Unsupported entries
can be dropped without changing the erased rows or the cover property.
For simple templates with embedded labels contained in supports of
incidence girth greater than six, the theorem gives sublists with unique
intersections that pass the interval-triangle tests. Their mass is at
least the optimal certificate, within the original budgets.

In the six-row local template without singleton padding, the empty
mask is feasible and is the unique minimum-cardinality cover. After
gluing two copies, it has \(K=24\) and \(C=3\), for a certificate of 21.
Erasing one river-terminal incidence per copy leaves \(K=22\) and
removes the sole conflict, giving \(C=0\) and a certificate of 22.
Any mask that erases an actual incidence costs at least two incidences
across the copies, so 22 is the exact maximum certificate for this
instance. These estimates compare the guarantees from the charge
formula for the two masks.
[Copy-count monotonicity](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L449)
· [Charge monotonicity](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L69)
· [Optimal supported cover](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L176)
· [Safe projection](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L189)
· [One-incidence comparison](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L711)
· [Exact maximum certificate](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L736).

For the same high-girth construction, the sum of the largest surviving
degree in each projection fiber bounds every section of the masked
ranked rows. A safe right-inverse section attains this sum and satisfies
the previous loss estimates on the same rows. One supported joint cover
attains the exact maximum over all covers. The comparison is before the
width and peeling caps and uses only ranked sections of this construction.
[Exact section upper bound](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L462) · [Safe section attaining the bound](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L481) · [Exact optimum over joint covers](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L210).

If exactly one projection fiber has two labels and every other fiber
has one, the exact mass lost is the smaller of the two surviving
degrees. If there are no terminal conflicts, every incidence remaining
after erasure survives the projection. In the six-row template the empty mask and
the one-deletion mask both attain the exact optimum 22. In the padded
template, the two-copy input excludes half-bridges at every size and
has mass 28. Its one split fiber has degrees 3 and 5, so the empty
mask attains 25. Deleting one local incidence in each copy costs two
incidences and removes the conflict, attaining the global maximum
26. This is an indexed example with repeated singleton rows across
copies. The comparison is over ranked sections before regularization.
[Exact loss at one split vertex](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1172) · [No loss without collisions](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1208) · [One-deletion upper bound](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L244) · [Both masks attain 22](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L866) · [Deletion raises the optimum to 26](OnlineReachabilityPreservers/HighGirthRetainedChargeExample.lean#L265).

For simple rows contained in high-girth supports, the rank refinement
also applies when each support has its own local rows. It takes
rowwise sublists that pass the local unique-intersection and
interval-triangle tests. The rank uses the backward cycles and full
three-bridge terminals of each retained local family. When the owner
is monotone in arrival order, the resulting relabeling separates those
conflicts, preserves support incidence girth and lifts both local tests.
Its label count is minimal among safe total owner-wise relabelings
with an onto projection that recovers every original label. Unused
original labels still have one copy. The maximum-degree section
preserves the original row and vertex budgets and attains the exact
mass \(T\) among sections of the constructed relabeling for these
retained rows.

The cleaning results assume that the original rows exclude half bridges
through six, the budgets are positive and the original mass \(M\)
covers both budgets. For distinct nonempty input the row bound follows
from nonemptiness. If \(M\le rT\), the indexed and distinct nonempty
output-average witnesses retain at least \(M/(392r)\) and \(M/(7056r)\),
respectively. If \(L\le T\) and the strict original width and lower
peeling margin at \(L\) is positive, the original-average witnesses
retain at least \(M/8\).
[Support girth is preserved](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L502) · [Ranked repair on unequal supports](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L612) · [Exact label count](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L558) · [Minimum among safe onto relabelings](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L631) · [Section attaining the exact mass](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1303) · [Output-average half-six witness](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1328).
[Indexed original-average witness](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1352) · [Distinct original-average witness](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1405) · [Distinct output-average witness](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1379).

For the same high-girth supports with owner-ordered arrival and simple
original rows, choose one supported incidence mask whose retained rows
pass the local tests and maximize the mass of its ranked section. Each
row can have its own set of deleted incidences. The resulting section
is itself the erasure of a supported, globally valid joint mask on the
original labels. A globally valid mask already has no cross-support
terminal conflicts, so its ranked projection retains its entire mass.
The two optima are equal on the fixed indexed row family before width,
peeling and average caps. The final supported mask minimizes the number
of original incidences erased, even when competing masks list unsupported
entries.
[Optimal section over local masks](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L326) · [Supported mask for a rowwise sublist](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L375) · [Full retention for globally safe rows](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L392) · [Global joint-mask optimum](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L473) · [Minimum original incidences erased](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L509).

For interleaved owner order, a conflict at an original vertex requires
a backward directed triangle on three distinct rows of one support.
Its last arc must arrive before the river of a full three-bridge on a
different support ending at that vertex. This uses the actual global row indices. For simple rows
contained in supports of incidence girth above six and satisfying
the local interval tests, separating these conflicts is necessary
and sufficient for a projected relabeling to be interval-safe.
Properly coloring the conflict graph at each original vertex gives
the minimum label count among safe owner-wise relabelings with an
onto projection back to the original labels. The lower bound also
holds when a competitor assigns labels only on its own supports. The
minimum positive palette keeps a copy of unused original vertices.
When ownership is monotone, the minimum color count at each vertex
equals the earlier rank count.

For supplied local sublists with unique intersections and safe
intervals, a section attains the largest retained mass among sections
of that fixed coloring, within the original row and vertex budgets.
Distinct minimum colorings can have different section masses.
Nevertheless, optimizing over the local masks realizes the global
joint-deletion optimum on the fixed indexed family before width or
peeling. Already safe global masks have no color conflicts and lose
no mass in the projection.
[Exact conflict criterion](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L613) · [Minimum label count on supports](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L787) · [Agreement with ordered ranks](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L746) · [Mass-maximizing section](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1437) · [Global optimum with interleaving](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L618).


On the two sides of an opposite link, the two-step walks that continue
away from that link have distinct endpoints. All of these endpoints
lie outside the two disjoint neighborhoods of the link endpoints.
If the opposite-link graph has an edge and minimum degree at least
\(d\), this gives \(2d+2(d-1)^2\le n\). For a regular opposite-link graph
with simple input, positive budgets and mass \(M\) at least both budgets,
the inequalities \(12n\le11M\) and \(144n^3\le2(11M-12n)^2\) bound the
number of links by \(11M/24\). The resulting half-five witness retains
at least \(M/288\) with both original budgets and all four frozen caps.
[Two-step endpoint count](OnlineReachabilityPreservers/HalfFiveOppositeLinkCount.lean#L34) · [Minimum degree bound](OnlineReachabilityPreservers/HalfFiveOppositeLinkCount.lean#L140) · [Frozen cleaning with regular opposite links](OnlineReachabilityPreservers/HalfFiveOppositeLinkCount.lean#L171)

The two-step count also controls arbitrary degrees. Write \(m=2E\) for
the number of oriented links. For each oriented link \(xy\), sum the
product of its endpoint degrees. Twice that sum is at most
\(nm+2n(n-1)\). Summing the rooted bounds gives the degree-product term
along with the sum of vertex degree squares. The count of two-step
walks with distinct endpoints bounds that square term after removing
the walks that immediately return to their start.
[Degree products over oriented links](OnlineReachabilityPreservers/HalfFiveOppositeLinkCount.lean#L301).

For arbitrary degrees, Cauchy–Schwarz bounds the degree-product sum below
by \(m^3/n^2\) when \(n>0\). Each nonisolated vertex contributes exactly one
to the sum of reciprocal degrees over oriented links starting at that
vertex. Applying the arithmetic–geometric mean inequality to each link
and using Cauchy–Schwarz twice gives the lower bound. The resulting
integer inequality is \(2m^3\le n^3m+2n^3(n-1)\). For simple input with positive
budgets, mass \(M\) at least both budgets and half exclusion through five,
the conditions \(48n\le11M\) and \(108n^3\le(11M)^2\) ensure at most \(11M/24\)
opposite links. The half-five frozen witness keeps at least \(M/288\)
of the original mass with both budgets and all four original-average caps.
[Cubic bound on opposite links](OnlineReachabilityPreservers/HalfFiveOppositeLinkCount.lean#L474) · [Half-five cleaning with the mass bound](OnlineReachabilityPreservers/HalfFiveOppositeLinkCount.lean#L499).

The [link count](OnlineReachabilityPreservers/OppositeLinkForest.lean#L877)
uses triangle and four-cycle exclusion to inject ordered two-link walks
into ordered pairs of distinct vertices. Cauchy–Schwarz gives
\(4E^2\le n^2(n-1)\). For a simple half-four-free family with positive
budgets and \(M\) at least both counts, the
[incidence condition](OnlineReachabilityPreservers/ContiguousHalfCleaning.lean#L370)
\(M^2\ge16n^2(n-1)\) gives \(8E\le M\) and hence a cleaned family
with both original budgets, all four original-average caps, and
retention of \(M/32\). At the unrestricted half-four maximum, the
[path-budget condition](OnlineReachabilityPreservers/ContiguousHalfCleaning.lean#L393)
\(p^2\ge16n^2(n-1)\) gives this stronger retention bound.

For any fixed ordered disjoint split, each retained nested reversal marks
the starting incidence of its inner step. The
[post-split repair](OnlineReachabilityPreservers/ContiguousHalfCleaning.lean#L443)
deletes exactly the [distinct marked incidences](OnlineReachabilityPreservers/ContiguousHalfCleaning.lean#L473)
and restores half exclusion through size four. For the original-width
blocks, at most \(M/12\) such incidences suffice for
[both budgets and all four original-average caps](OnlineReachabilityPreservers/ContiguousHalfCleaning.lean#L559),
with retention at least \(M/64\) after restriction and peeling. Each
mark [charges a distinct incidence](OnlineReachabilityPreservers/ActiveNestedCutCounting.lean#L58)
with a successor in a non-first central block. Exclusion through size
three prevents two later rows from charging the same incidence. The
[sum over block lengths](OnlineReachabilityPreservers/ActiveNestedCutCounting.lean#L35)
counts these available incidences. If the sum is at most \(M/12\), the
[same cleaning conclusion](OnlineReachabilityPreservers/ActiveNestedCutCounting.lean#L135)
follows.

The [full-block profiles](OnlineReachabilityPreservers/WidthBlockProfiles.lean#L161)
show that each original vertex and path contributes at most one remainder.
Keeping all filled blocks and choosing the heaviest remainders bounds the
[loss across both budgets](OnlineReachabilityPreservers/BalancedRegularization.lean#L697)
by \(M/6\). This leaves enough room for an
[admissibility repair](OnlineReachabilityPreservers/FrozenBlockTrimming.lean#L74)
that removes up to \(M/4\) of the original incidences. Peeling then meets both
budgets and all four original-average caps with at least \(M/12\) mass. The
half-four criterion applies when either the
[marked count](OnlineReachabilityPreservers/FrozenBlockTrimming.lean#L153)
or the [later nonterminal count](OnlineReachabilityPreservers/FrozenBlockTrimming.lean#L177)
is at most \(M/4\).

If rows longer than \(\lfloor 4M/p\rfloor\) carry at least \(2M/3\),
the [overlong-subfamily theorem](OnlineReachabilityPreservers/FrozenOverlongPaths.lean#L191)
prunes opposing intersections only in that subfamily before splitting.
Its path pieces already fit in the original path budget, and
[vertex trimming](OnlineReachabilityPreservers/BalancedRegularization.lean#L684)
loses at most the squared retained mass divided by four times the vertex
block width times the vertex budget. Peeling uses the actual piece count.
The witness retains at least \(M/216\) and has all four original-average
caps and both original budgets through half cutoff four or full cutoff six.
When those overlong rows carry at most \(7M/15\), the
[length-capped subfamily](OnlineReachabilityPreservers/FrozenLengthCappedPaths.lean#L154)
retains at least \(8M/15\) before trimming. It requires only vertex splits,
so the construction preserves full exclusion at every cutoff and half
exclusion through size four. It meets both original budgets and all four
frozen caps and retains at least \(M/104\). The
[underlying theorem](OnlineReachabilityPreservers/FrozenLengthCappedPaths.lean#L88)
applies to any length-capped subfamily carrying that much mass.
The [clipped subfamily](OnlineReachabilityPreservers/FrozenLengthCappedPaths.lean#L193)
keeps the first \(\lfloor4M/p\rfloor\) entries of every row. It therefore
works when the excess \(T\) above that width is at most \(7M/15\).
If the overlong rows carry mass \(S\) and there are \(q\) such rows, the
[excess identity](OnlineReachabilityPreservers/FrozenOverlongPaths.lean#L20)
gives \(S=T+q\lfloor4M/p\rfloor\). For large \(T\), it sharpens the
bound on how many path pieces peeling can delete. Combining the cases
[covers \(S\ge7M/12\)](OnlineReachabilityPreservers/FrozenLengthCappedPaths.lean#L232)
with retention at least \(M/2000\) through half cutoff four or full cutoff
six. With these two arguments, inputs having \(T>7M/15\) and \(S<7M/12\)
still require a separate criterion.

The [ordered comparison count](OnlineReachabilityPreservers/FrozenSmallBudgets.lean)
charges each ordered pair of distinct vertices at most once under half-bridge
exclusion through size two. Cauchy–Schwarz then gives
\(M^2\le p(2n(n-1)+M)\). For either positive budget at most 29 this forces
\(M\le8\max(n,p)\), so the low-mass witness gives both budgets and all four
frozen caps, retains at least \(M/8\), and excludes full bridges through
the input cutoff. The result applies to unrestricted maxima in either mode.
At \(n=p=30\), the numerical comparison inequality permits \(M=241\).
Extending beyond 29 uniformly therefore requires another estimate.

The [path-triple count](OnlineReachabilityPreservers/FrozenPathTriples.lean)
uses the fact that any three paths meet together at at most one vertex.
If they shared two distinct vertices, two of the paths would order those
vertices the same way. Thus the sum of \(\binom{d_v}3\) is at most
\(\binom p3\). Supporting affine bounds for this binomial coefficient
give \(M\le2n+\binom p3\) and \(21M\le112n+\binom p3\).
When \(\binom p3\le56n\), the second inequality forces \(M\le8n\)
and gives a witness with at least \(M/8\), both original budgets and all
four frozen caps, excluding full bridges through any input cutoff of at
least two. For the actual subfamily of \(q\) overlong paths, counting
triples gives \(3S\le8n+\binom q3\). If \(5\binom q3\le16n\)
and \(T>7M/15\), the inequality \(T\le S\) again forces \(M\le8n\).
Combining with the clipping theorem gives at least \(M/104\), with both
frozen budgets and all four caps, at full cutoffs of at least two and
half cutoffs two through four.

When the length-capped subfamily uses at most half the available paths,
the path peeling charge is at most \(M/8\). The
[half-budget lemma](OnlineReachabilityPreservers/FrozenLengthCappedPaths.lean#L124)
then needs initial mass at least \(2M/5\) and retains \(M/90\) within
both original budgets and all four frozen caps. In the
[common partition application](OnlineReachabilityPreservers/FrozenOverlongPartitions.lean#L48),
let \(r\) be the positive number of vertex parts and \(q\) the number of
rows longer than \(L=\lfloor4M/p\rfloor\). Require \(2qr\le p\) and
an ordered-pair count on those rows at most
\(r(4L-2)\lfloor M/15\rfloor\). Partitioning and clipping then lose at
most \(\lfloor M/15\rfloor\) of their mass. When \(T>7M/15\), enough
mass remains for the half-budget lemma. Combining with ordinary clipping
gives \(M/104\) at every full cutoff and at half cutoffs through four.
The construction uses a common partition to preserve bridge exclusion
when splitting paths.

An [incidence coloring](OnlineReachabilityPreservers/IncidenceColorCleaning.lean#L45)
assigns a color to each pair of a path and a vertex on it. Tag the row
pieces and vertex copies with that color. Every bridge stays in one
color. Projecting therefore preserves distinct vertices, distinct rows,
and the original arrival order. The transformation preserves the mass
and both bridge exclusions at every cutoff. The occupied support counts
sum the number of incident colors at each
[original vertex](OnlineReachabilityPreservers/IncidenceColorCleaning.lean#L142)
and on each [original path](OnlineReachabilityPreservers/IncidenceColorCleaning.lean#L175).
If the upper caps hold in each colored piece and the occupied supports
are at most four thirds of the original budgets,
[restriction and peeling](OnlineReachabilityPreservers/IncidenceColorCleaning.lean#L213)
retain at least \(M/16\) with both original budgets and all four frozen
caps. A [full-cutoff-two family](OnlineReachabilityPreservers/IncidenceColorBudgetAudit.lean#L80)
on 64 vertices has one increasing row through all vertices and every
descending two-vertex row. It has \(p=2017\), \(M=4096\), and original
upper length cap 8. A coloring meeting the vertex support bound uses at
most 85 occupied copies. Its increasing row forces 64 base copies and
at most eight of those in a color. At most 21 additional copies leave at
most 29 vertices in any color. Each color supports at most 14 times its
number of vertices in unsplit two-vertex rows. Their total is at most
1190, while the path support bound of 2689 requires at least 1343.
This gives an [obstruction to coloring all the incidences](OnlineReachabilityPreservers/IncidenceColorBudgetAudit.lean#L249)
under the two support bounds and the original length cap. The
[independent frozen witness](OnlineReachabilityPreservers/IncidenceColorBudgetAudit.lean#L261)
retains at least \(M/8\) for these original counts and mass.

The [two-layer example](OnlineReachabilityPreservers/LayeredIncidenceColorAudit.lean#L91)
uses two length-64 rows on disjoint vertex layers and all 4096 cross
rows from the first layer to the second. The cross rows arrive in
lexicographic order by source and then target, before the two long rows.
It respects one vertex order and excludes half-bridges at every cutoff.
The original upper length cap is 8. With at most 170 occupied vertex
copies, the two long rows force 128 base copies and at most 16 per
color. The 42 remaining copies allow at most 58 vertices per color. A
color with \(a,b\) vertices from the two levels supports at most
\(ab\le15(a+b)\) monochromatic cross rows, so at most 2550 cross rows
are monochromatic. The path support bound of 5464 requires at least
2728. This [obstruction](OnlineReachabilityPreservers/LayeredIncidenceColorAudit.lean#L274)
therefore applies even to common-order half-bridge-free input. The
[separate frozen witness](OnlineReachabilityPreservers/LayeredIncidenceColorAudit.lean#L287)
for \(n=128,p=4098,M=8320\) retains at least \(M/8\) and excludes full
bridges through any requested cutoff. General cyclic frozen-average
statements at the remaining cutoffs stay open.

Under half exclusion through size three, a pair of paths that share two
vertices must compare them in opposite directions. At a shared vertex
\(v\), put an edge from an earlier path to a later one if some \(u\)
precedes \(v\) in the earlier path and follows \(v\) in the later path.
Each path has [at most one such outgoing partner](OnlineReachabilityPreservers/ReverseIntersectionCopies.lean#L23)
at \(v\). Assigning opposite colors along these edges is possible by
recursing from later to earlier paths. The
[vertex-only split](OnlineReachabilityPreservers/ReverseIntersectionCopies.lean#L123)
keeps all incidences and makes intersections unique. It preserves
[full exclusion at any cutoff](OnlineReachabilityPreservers/ReverseIntersectionCopies.lean#L91)
and [half exclusion through four](OnlineReachabilityPreservers/ReverseIntersectionCopies.lean#L96).
Choosing one color separately at each vertex, and taking the complementary
choices, instead partitions the original incidences into two subfamilies
with unique intersections and no extra paths or vertices.
[Rowwise mass identity](OnlineReachabilityPreservers/ReverseIntersectionCopies.lean#L142)
· [Unique intersections](OnlineReachabilityPreservers/ReverseIntersectionCopies.lean#L162).
For simple inputs with positive budgets and mass \(M\) at least both
budgets, [frozen cleaning](OnlineReachabilityPreservers/ReverseIntersectionCopies.lean#L233)
retains \(M/16\) with both original budgets and all four original caps.
It preserves the selected input exclusion at cutoff four in either mode
or at full cutoff six. The occupied vertex copies plus the bound on
additional width blocks must fit within four thirds of the original
vertex budget. This includes
[inputs with at most \(n/16\) vertices having an outgoing partner](OnlineReachabilityPreservers/ReverseIntersectionCopies.lean#L299).

[Quadratic trimming of both supports](OnlineReachabilityPreservers/FrozenQuadraticTrimming.lean#L225)
starts with a subsystem within the original budgets, with mass \(K\)
between \(9M/16\) and \(M\). Its splits at the original factor-four
widths must preserve the chosen bridge exclusion. All nonfinal blocks
have full width and are kept. Trimming among the final blocks costs at
most \(K^2/(6M)\) because the width times its budget is at least \(3M\)
in each dimension. At least \(261M/512\)
remains before peeling, so the cleaned mass is at least \(M/104\) with
both original budgets and all four caps. If the vertex-only split uses
at most \(16n/9\) copies, the [heaviest original-budget set](OnlineReachabilityPreservers/FrozenQuadraticTrimming.lean#L280)
retains the needed nine sixteenths. The unique intersections justify
the width splits at cutoff four in either mode or at full cutoff six,
with the corresponding input exclusion. A sufficient condition is that
[at most seven ninths of the original vertices have outgoing reverse partners](OnlineReachabilityPreservers/FrozenQuadraticTrimming.lean#L353).

[Half-budget width splits](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L98)
use a subsystem of simple paths within the original vertex budget and at
most half the original path budget. When it carries \(K\) between
\(7M/16\) and \(M\)
and its splits at the original widths preserve the required exclusion,
the path pieces already fit the original budget. The path peeling charge
is at most \(M/8+K/12\). Trimming the vertex dimension and peeling at the
original averages retain at least \(M/104\) within both budgets and all
four caps.

If all reversed comparisons between simple paths occur within disjoint
pairs, keeping the heavier row in each pair makes intersections unique.
When the paired rows hold at most \(7M/8\), keeping the unpaired rows as well gives at
least \(9M/16\) for quadratic trimming of both supports. When the paired
rows hold more than \(7M/8\), their selected rows alone give at least
\(7M/16\) in at most half the original path budget. This proves
[frozen cleaning for matched reverse partners](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L207)
with at least \(M/104\), both original budgets, and all four original caps.
It preserves the input exclusion at cutoff four in either mode or at full
cutoff six, for positive budgets and mass at least both counts.

The [two-class theorem](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L323)
gives the same original budgets, caps, retention and cutoff guarantees
when simple paths can be partitioned into two classes with every reversed
comparison crossing classes. Each class has unique intersections under
the matching input bridge exclusion. A class with mass at least
\(9M/16\) permits trimming both supports. If both are below that mass,
each carries at least \(7M/16\) and one uses at most half the original
path budget.

A repair may delete at most \(M/24\) incidences as sublists of the original
rows before assigning every remaining reversed comparison across two classes.
Beyond the low-mass cases, each rounded width times its budget is at least
\(31M/8\). A single class of mass at least \(13M/24\) pays for quadratic
trimming on both sides, or each class has mass at least \(5M/12\) and the one
with fewer rows can keep all its path pieces. Either proof gives at least
\(M/288\), with both budgets and all four caps at the original averages.
The same thresholds apply at cutoff four in either mode and at full cutoff
six. A filter can perform the repair by dropping the later vertex of a
reversed comparison in its earlier row whenever the rows share a class.
The hypothesis counts removed incidences. Also, a unique sublist family
of mass at least \(13M/24\) suffices by itself. Opposite-intersection
pruning supplies such a family whenever the opposite-link count is at most
\(11M/24\).
[Repaired classes](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L529)
· [Unique sublists](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L566)
· [Opposite-link bound](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L582).

At half cutoff five, two row classes after repair suffice when all
remaining reversed comparisons cross between classes and the combined
mass is at least \(6M/7\). Width splitting within one class preserves
half exclusion through size five. Keeping all path pieces in budget before
peeling, or using a single large class with quadratic trimming on both
sides, gives mass at least \(M/288\) with both original budgets and all four
starting-average caps. The criterion also applies when the same-class
reverse-end filter removes at most \(M/7\) incidences.
[Two repaired classes at half cutoff five](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L770)
· [Same-class deletion budget](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L903).

The same conditional half-five conclusion holds in the literal convention
with distinct nonempty input and output rows. A bipartite graph on row
labels in which adjacency means a reversed comparison supplies the classes
without any repair. A forest on these row labels is a sufficient case.
[Literal two-class witness](OnlineReachabilityPreservers/LiteralFrozenHalfFive.lean#L14)
· [Row reversal graph](OnlineReachabilityPreservers/LiteralFrozenHalfFive.lean#L44)
· [Bipartite sufficient condition](OnlineReachabilityPreservers/LiteralFrozenHalfFive.lean#L53).

The preceding criterion tests the graph on rows. For any finite simple
graph on those rows, take a block of at least two vertices for each edge.
Both endpoint rows contain the block, in opposite orders. Every row
lists its blocks in lexicographic order of the ordered endpoint pairs.
These simple rows exclude half-bridges at every size and realize exactly
the given graph of row reversals. Each original vertex belongs to two
rows, and isolated row labels have empty rows. A full bridge with at
least three rows gives a simple cycle of the same length on row labels.
The sorted endpoint pairs occur in nondecreasing lexicographic order
along the arc chain, ending at the closing pair. The five-cycle gives
five distinct nonempty rows that exclude full bridges at every size.
Size-two bridges are excluded separately. Bridges on three or four rows
would give shorter row cycles. A five-row bridge
would have to visit all five pairs in sorted order, with two disjoint
pairs consecutive. Every assignment of two classes leaves a reversed
comparison inside one class. Deleting one incidence from one reversed
pair in this example makes the graph a path. The existential cleaning
statement at higher cutoffs remains open.
[Ordered blocks](OnlineReachabilityPreservers/HalfBridgePairGroups.lean#L49)
· [Exact reversal adjacency](OnlineReachabilityPreservers/HalfBridgeReversalGraphs.lean#L190)
· [Cycle from a full bridge](OnlineReachabilityPreservers/HalfBridgeReversalGraphs.lean#L234)
· [Pair order on the row cycle](OnlineReachabilityPreservers/HalfBridgeReversalGraphs.lean#L335)
· [All-size full exclusion](OnlineReachabilityPreservers/HalfBridgeRowPentagon.lean#L68)
· [Same-class reversal](OnlineReachabilityPreservers/HalfBridgeRowPentagon.lean#L37)
· [Literal row conditions](OnlineReachabilityPreservers/HalfBridgeRowPentagon.lean#L47).

For every prescribed finite half cutoff and density, the
[dense obstruction](OnlineReachabilityPreservers/HalfBridgeDenseRepairObstruction.lean#L50)
gives distinct simple rows of length at least two on \(n>0\) vertices,
with \(3n\) rows and both incidence averages above the prescribed
density. It uses a finite permutation group with designated involutions
acting on bounded reduced words. The resulting support incidence graph has girth
greater than twice the chosen cutoff. Any short bridge in the assembled
rows therefore stays within one triangle of rows. In each triangle
of \(6c\) incidences, breaking all same-class reversals costs at least
\(c-1\). For \(c\ge8\) the combined retained mass is strictly below
\(6M/7\) for every choice of deletion-only repair and classes.
This rules out a universal guarantee for the proposed two-class
repair. The existential cleaning statement remains open.
[Finite involutions](OnlineReachabilityPreservers/FiniteReducedWordPermutations.lean#L104)
· [Large-girth supports](OnlineReachabilityPreservers/ReducedWordIncidenceGirth.lean#L151)
· [Confinement of short bridges](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1365)
· [Mass lost in triangle supports](OnlineReachabilityPreservers/HalfBridgeTriangleGluing.lean#L156).

Complete row graphs strengthen this obstruction at any prescribed finite
half cutoff and any prescribed density in both budgets. A gadget with
\(2m\) rows has \(m(2m-1)\) pair blocks of \(w\) vertices. A two-coloring
has at most \(m^2\) cross-class pairs, so at least \(m(m-1)\) blocks
are monochromatic. Each such block can keep at most one of its \(w\)
vertices on both rows. The blocks have disjoint incidence positions,
so each monochromatic block forces at least \(w-1\) deletions.
Girth confines short bridges to one relabeled gadget and keeps the
local arrival order. The necessary deletion counts add across the
gadgets. Taking \(w\ge2m\) permits at most \((3m+1)M/(4m)\) retained
incidences for every choice of sublists and classes that separates
all surviving reversals, even at arbitrarily high starting density. This constrains the two-class
deletion method. The unrestricted frozen cleaning existence claim
remains open.
[Sum over same-class blocks](OnlineReachabilityPreservers/HalfBridgeReversalGraphs.lean#L578)
· [Half-bridge exclusion under gluing](OnlineReachabilityPreservers/HighGirthSupportTemplate.lean#L120)
· [Dense complete-block obstruction](OnlineReachabilityPreservers/HalfBridgeCompleteGluing.lean#L131)
· [Retention near three quarters](OnlineReachabilityPreservers/HalfBridgeCompleteGluing.lean#L243).


If an eligible family has \(s\) nonempty paths, opposite-intersection
pruning keeps at least \((M+s)/2\) incidences. It meets the \(13M/24\)
threshold whenever \(M\le12s\). For the unrestricted extremum at positive
budgets, replacing an empty row with a singleton would increase the mass
and leave all bridge steps unchanged, so every row is nonempty. The
ordered-pair bound gives \(M^2\le p(2n(n-1)+M)\). When
\(n(n-1)\le66p\) it implies \(M\le12p\), giving both original budgets,
all four original-average caps, and at least \(M/288\) at half cutoff
four and full cutoffs four and six.
[Cleaning at a large path budget](OnlineReachabilityPreservers/FrozenManyRows.lean#L39).

Counting all ordered comparisons also controls the loss from clipping
paths at the original width \(L=\lfloor4M/p\rfloor\). With half exclusion
through size two, the sum of \(\ell_i(\ell_i-1)\) is at most
\(2n(n-1)\). If \(T=\sum_i(\ell_i-L)_+\), the clipping inequality gives
\((4L-2)T\le2n(n-1)\). When \(M>8\max(n,p)\), \(p\le227\) or
\(n(n-1)\le235p\) suffices for \(15T\le7M\). The low-mass construction
covers the other density branch. Clipping keeps a sublist of every row,
and splitting vertices preserves full exclusion at any input cutoff.
With positive budgets this yields all four original-average caps, both
original budgets, and \(M/104\) of the unrestricted maximum at every full cutoff of at
least two and half cutoffs two through four.
[Squared lengths and frozen clipping](OnlineReachabilityPreservers/FrozenClippingBudgets.lean).

For half exclusion through size three, the degree-side count satisfies
\(\sum_v d_v(d_v-1)\le p(p-1)+2M\). For each pair of rows, every common
vertex after the first in the earlier row charges that row's incidence
at the vertex. It has at most one later reverse partner. The ordered
pair count uses both orientations. Capping each vertex's occurrences
keeps the earliest rows at that vertex and removes exactly the excess
degree. When \(M>8\max(n,p)\), the original length and degree excesses
\(T,Y\) obey \(488T\le Mp\) and \(1008Y\le M(p+16)\). In terms
of the vertex budget they also satisfy \(504T\le Mn\) and
\(976Y\le M(n+16)\). Either \(n\le157\) or \(p\le156\) gives
the combined bound \(104(T+Y)\le51M\).
Clipping both sides and peeling retain at least \(M/104\)
with both original budgets and all four original-average caps. The
low-mass witness and size-two case give the rest of the stated range.
With positive budgets the conclusion holds for the unrestricted maximum
at every full or half cutoff of at least two.
[Degree counting and two-sided clipping](OnlineReachabilityPreservers/FrozenDegreeClipping.lean).

Applying Cauchy--Schwarz to the degree count gives
\(M^2\le n(p(p-1)+3M)\) at half cutoffs of at least three. Together with
the row bound \(M^2\le p(2n(n-1)+M)\), this gives an \(M/8\) witness
relative to the unrestricted maximum with both original budgets and
all four original-average caps. The positive budgets must satisfy
\(n(n-1)\le28p\) at an input cutoff of at least two or
\(p(p-1)\le40n\) at an input cutoff of at least three. The input may
use either mode. The low-mass proof chooses full exclusion through the
original vertex count, which covers every bridge size because a bridge
has distinct vertices.
[Unbalanced budget bounds](OnlineReachabilityPreservers/FrozenUnbalancedBudgets.lean).

The [extremal rectangle bound](OnlineReachabilityPreservers/ExtremalCopyBounds.lean)
uses the same indexed path convention. If a restriction to \(A,B\) has
mass \(m\) and \(t|A|\le n,\ t|B|\le p\), then \(tm\le M\) at the
unrestricted maximum. Disjoint copying and empty padding preserve both
bridge exclusions at every cutoff. The rectangle of rows and vertices
above their original upper caps fits four copies, so its mass is at
most \(M/4\). The two separate clipping losses still require bounds.

In half mode with positive budgets, \(p\le n\) and \(p(p-1)\le108n\)
suffice at every input cutoff of at least three. The squared-degree
inequality gives \(M\le12n\). In the range \(M>8n\) it also gives
\(16n\le p^2\), which lets a square grid of width
\(\lceil M/(4p)\rceil\) fit both budgets. The grid has degree three and
a fixed arrival order with all horizontal paths before vertical paths.
Disjoint copies meet all four frozen caps and retain at least \(M/8\)
of the unrestricted maximum. Both this construction and the low-mass
branch give one witness excluding half-bridges at every size.
[Half-bridge grid cleaning](OnlineReachabilityPreservers/HalfGridCleaning.lean).

The [grid in arbitrary dimension](OnlineReachabilityPreservers/AxisGridCleaning.lean)
gives an \(M/8\) witness with the original caps and all-size half
exclusion under the following explicit budget conditions. For positive
\(n,p\), \(2n\le M\), and \(p\le M\), write
\(D=\max(2,\lceil M/(4n)\rceil)\) and \(w=\lceil M/(4p)\rceil\).
A block fits if \(w^{D-1}\le n\) and \(D w^{D-2}\le p\).
The proof checks the degree \(D\), length \(w\), the arrival order of
the two directions along the last coordinate, and the two exact
rounded block counts. The same witness covers every requested half
cutoff. The constraints allow the degree and path length to grow
together.

The [finite-budget cases](OnlineReachabilityPreservers/FrozenBoundaryCases.lean)
give an exact \(np\) maximizer meeting all four caps with either
empty budget or a cutoff below two, in the indexed convention. At a
cutoff below two with feasible positive literal budgets, \(\min(p,n!)\)
distinct spanning rows retain at least \(M/3\) with both original budgets
and the four caps at the starting and witness averages in either mode.
[Literal short-cutoff construction](OnlineReachabilityPreservers/LiteralShortCutoff.lean#L121).
With positive budgets and cutoff at most three, the previously checked
split-and-peel witness is relabeled on finite ordinals with both
budgets, the four original caps, and \(M/16\) in either mode.
When \(k\ge\min(n,p)\), both injective labels in a bridge certificate
show that full exclusion through \(k\) is all-size exclusion. The
all-size construction gives \(M/40\) of that unrestricted maximum,
using both original budgets and all four original caps.

For cutoffs below the smaller support, keeping the heaviest \(k\)
vertices or rows of that support rules out every full bridge. If
\(a\min(n,p)\le bk\) with \(a\le b\), its retained mass \(K\) satisfies
\(aM\le bK\). At \(28k\ge27\min(n,p)\) and \(k\ge2\), this gives
\(M/128\) with the original-average caps and the original finite cutoff.
If \(Ck\ge\min(n,p)\) for a positive integer \(C\), output-average
cleaning gives \(M/(523C)\) and all-size full exclusion under the indexed
convention. The feasible literal transfer at \(k\ge2\) gives
\(M/(9414C)\) with distinct nonempty rows and all-size full exclusion.
Both caps conventions respect the original budgets and apply at the
corresponding full maxima for positive budgets.
[All-size restriction](OnlineReachabilityPreservers/FrozenFullNearCutoff.lean#L32)
· [Mass ratio](OnlineReachabilityPreservers/FrozenFullNearCutoff.lean#L86)
· [Indexed original-average maximum](OnlineReachabilityPreservers/FrozenFullNearCutoff.lean#L145)
· [Literal original-average maximum](OnlineReachabilityPreservers/FrozenFullNearCutoff.lean#L159)
· [Indexed output-average maximum](OnlineReachabilityPreservers/FrozenFullNearCutoff.lean#L239)
· [Literal all-size output-average maximum](OnlineReachabilityPreservers/FrozenFullNearCutoff.lean#L306).

A logarithmic output-average bound holds at arbitrary full cutoffs, with
both original budgets and full exclusion through the original cutoff.
Use the largest of at most \(2(1+\lfloor\log_2 n\rfloor)\) groups of
comparable lengths. Each group's upper length bound is at most three
halves of each of its row lengths. In a dense group, only degree splitting is needed.
A quadratic trimming bound and the two peeling charges leave one
sixteenth of the group mass. A spanning row handles the other case.
The retained fractions at the indexed and the feasible literal full
maxima have denominators \(32(1+\lfloor\log_2 n\rfloor)\) and
\(576(1+\lfloor\log_2 n\rfloor)\), respectively, with \(k\ge2\) for
the literal transfer. The uniform constant-factor claim remains open.
[Degree splitting in a length group](OnlineReachabilityPreservers/FullLengthBucketCleaning.lean#L15)
· [Indexed logarithmic bound](OnlineReachabilityPreservers/FullLengthBucketCleaning.lean#L237)
· [Literal logarithmic bound](OnlineReachabilityPreservers/FullLengthBucketCleaning.lean#L270).

For simple input excluding full bridges through \(k\) with positive
budgets and \(M\ge\max(n,p)\), use a restriction of mass \(K\) on \(b\) row
labels with length at most the original upper cap. Splitting vertices at the
original width, trimming and peeling give the original-average caps
whenever \(M/r\le K-K^2/(12M)-M/4-Mb/(4p)\) for a positive integer \(r\).
With every row truncated
at the upper cap, retaining \(3M/5\) gives a witness of mass at least
\(M/16\), and retaining \(8M/15\) gives at least \(M/128\). Both original
budgets and the original cutoff hold. In the literal case \(k\ge2\),
feasible distinct nonempty input gives distinct nonempty output.
[Charge inequality](OnlineReachabilityPreservers/FrozenFullLengthCapped.lean#L14)
· [Indexed full truncation](OnlineReachabilityPreservers/FrozenFullLengthCapped.lean#L84)
· [Literal full truncation](OnlineReachabilityPreservers/FrozenFullLengthCapped.lean#L135).

For the indexed maxima at the same positive budgets, put
\(q=\min(n,p)\). The finite and all-size full masses satisfy
\(\min(k,q)\beta_k\le q\beta_\infty\le q\beta_k\). It follows by selecting
the heaviest \(\min(k,q)\) labels of the smaller support and then using
maximality in each direction. The result concerns mass without cleaning
caps.
[Comparison of the indexed full extrema](OnlineReachabilityPreservers/FrozenFullNearCutoff.lean#L327).

With \(6k\ge5\min(n,p)\) and \(k\ge2\), the original-average
witness keeps at least \(M/256\) within both original budgets. In the
high-mass case with larger budgets, select at most
\(\lceil5\min(n,p)/6\rceil\) labels on the smaller side, then
use its reduced support count after making the rows increasing. The
original widths and peeling thresholds still use the starting mass and
counts. The indexed and feasible literal maximum have the same bound
and full exclusion through the input cutoff. For the narrower range
\(28k\ge27\min(n,p)\), the earlier \(M/128\) bound still applies.
[Original-average construction](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L241)
· [Indexed maximum](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L289)
· [Literal maximum](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L303).

The stronger range \(4k\ge3\min(n,p)\) gives the same \(M/256\) bound
for positive budgets and \(k\ge2\). In the larger high-mass case, the
shorter support starts at most \(19/25\) of its original size, and the
increasing rows retain mass \(K\ge M/2\). At \(K\ge7M/12\) use the
support ratios above. At the lower masses, the smaller support fits after
the width split and the other support loses at most \(7K/186\) in a
quadratic trim. The actual support sizes charge at most
\(11M/25+2K/31\) for peeling. Both original budgets and all four frozen
caps hold at the input cutoff for indexed and feasible literal maxima.
[Original-average construction](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L483)
· [Indexed maximum](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L561)
· [Literal maximum](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L575).

Start with simple input excluding full bridges through \(k\) and positive
budgets. Let \(q=\min(n,p)\), \(s\le k\) be the retained size on the
smaller side, and \(t=s/q\). Charge the common-order deletion against \(v=s\) when
\(n\le p\), and against \(v=n\) otherwise. The original-cap criterion
uses \(t\le19/25\), \(M\ge8\max(n,p)\), \(r\ge256\), and
\(M/r+(1+t)M/4\le(167/186)(tM-2v)\). The resulting indexed and distinct
nonempty witnesses retain \(M/r\) within both budgets and exclude every
full bridge. For \(k\ge2\) and \(M\ge\max(n,p)\), the indexed and feasible
literal witnesses at the input cutoff retain \(M/512\) with the same four original caps when
\(n\le p\) and \(5k\ge3n\), or when \(5k\ge2\min(n,p)\) and \(M\ge256n\).
[All-size indexed margin](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L597)
· [All-size literal margin](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L680)
· [Indexed cutoff and density guarantee](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L702)
· [Literal cutoff and density guarantee](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L773).

The [quarter-count example](OnlineReachabilityPreservers/AverageSplitAudit.lean#L430)
has \(n=40\), \(p=14\), and \(M=73\), with full exclusion at every size
and nonempty simple rows. At the prescribed widths \(7\) and \(20\) it
marks at least 19 starts. The [same input has a clean witness](OnlineReachabilityPreservers/AverageSplitAudit.lean#L447)
at the original averages from the low-mass construction.

The [clipped partition theorem](OnlineReachabilityPreservers/ClippedVertexPartitions.lean#L127)
averages over common vertex assignments to \(q\) parts. An ordered pair
of distinct vertices shares a part in one \(q\)-th of the assignments.
A piece of length \(x\) supplies \(x(x-1)\) such ordered pairs, enough
to pay \((4L-2)(x-L)\) when it is clipped at \(L\). With room for
one piece per selected path and part, retaining three quarters of the
original mass after this loss is sufficient for the
[frozen cleaning conclusion](OnlineReachabilityPreservers/ClippedVertexPartitions.lean#L199).
It preserves full exclusion at any cutoff. For half exclusion it uses
the safe degree split through size four or already capped degrees.

For any simple graph, take the two orientations of each edge as paths
of two vertices. The [dart family](OnlineReachabilityPreservers/OppositeLinkForest.lean#L1041)
excludes full bridges through a cutoff exactly when the graph's girth
exceeds that cutoff. Its [opposite-link graph](OnlineReachabilityPreservers/OppositeLinkForest.lean#L1022)
is the original graph, and its [incidence mass](OnlineReachabilityPreservers/OppositeLinkForest.lean#L1059)
is four times the number of edges in the finite case. Thus every graph
of girth greater than four occurs as an opposite-link graph for half
exclusion through four. With positive budgets and mass at least both
counts, these two-vertex paths already fall in the low-mass cleaning regime.

The [finite field construction](OnlineReachabilityPreservers/OppositeLinkDensity.lean#L120)
uses points and nonvertical lines over a prime field of order \(q\).
This graph has \(2q^2\) vertices and at least \(q^3\) edges. Two
distinct points lie on at most one common line, which excludes
four-cycles, and bipartiteness excludes triangles. For every constant
\(C\), a sufficiently large prime gives a simple indexed half-four
family with two vertices per path and \(E>Cn\) opposite links. Its
mass is \(2p\), and it falls in the low-mass cleaning regime.

The [nested link set](OnlineReachabilityPreservers/NestedOppositeCleaning.lean#L23)
contains only links reversed by a later path inside a larger interval
reversed by a distinct partner of the central path. It is a subset of
the opposite-link graph's edges and is empty when every path has at
most three vertices. The [pruning proof](OnlineReachabilityPreservers/NestedOppositeCleaning.lean#L70)
deletes the later start of each marked link. If a nested reversal
would survive across multiple original links, its first link still
marks that start. The [incidence bound](OnlineReachabilityPreservers/NestedOppositeCleaning.lean#L92)
charges each deleted incidence to a distinct marked link. For simple
half-four-free input with positive budgets and mass \(M\) at least both
counts, [frozen cleaning](OnlineReachabilityPreservers/NestedOppositeCleaning.lean#L147)
now suffices when this subset has at most \(M/8\) links. It retains at
least \(M/32\), keeps both budgets, and meets the four caps at the
original averages.

For cutoff-six output-average cleaning, the first erasure only needs
to hit backward terminals and return-interval overlaps. Opposite
pruning handles repeated intersections afterward. If the interval
patterns have at most \(9M/10\) distinct incidence sets, or if every
pairwise disjoint packing contains at most \(M/24\) such sets, a
cover removes at most half of \(M\). The packing construction uses
at most twelve cells per pattern in a maximum packing. For simple half-six-free
input with positive budgets at most \(M\), the indexed witness
keeps at least \(M/1568\). For distinct nonempty simple half-six-free
input with positive budgets and mass at least the vertex budget, the
distinct nonempty witness keeps at least \(M/28224\). Both witnesses
meet the two original budgets and all four caps at their own averages
and preserve half-six exclusion. The star examples have no
interval patterns despite an unbounded joint pattern count per incidence.
[Exact interval cover test](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L437)
· [Count or packing bound](OnlineReachabilityPreservers/HalfSixIntervalPacking.lean#L112)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixIntervalPacking.lean#L136)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixIntervalPacking.lean#L157)
· [Obstructions when the indexed guarantee fails](OnlineReachabilityPreservers/HalfSixIntervalPacking.lean#L181)
· [Star families with no interval patterns](OnlineReachabilityPreservers/HalfSixJointPatternStars.lean#L259).

An interval obstruction pairs the six occupied cells of a three-bridge
with the six occupied cells of a directed triangle. The two support
sets are the endpoints of an edge in a bipartite graph. In that graph,
a minimum vertex cover has the same size \(P\) as a maximum matching.
Turning the chosen supports into an incidence deletion of size \(C\)
gives \(C\le P\) and \(11C\le5P+M\) on simple rows. With the input
conditions above on simplicity, positivity, budgets, and half-six
exclusion, \(10P\le9M\) gives the same indexed \(M/1568\) and
distinct nonempty \(M/28224\) output-average guarantees.
[Exact paired supports](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L504)
· [Cover and matching equality](OnlineReachabilityPreservers/HalfSixIntervalPairMatching.lean#L55)
· [Incidence deletion bound](OnlineReachabilityPreservers/HalfSixIntervalPairMatching.lean#L209)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixIntervalPairMatching.lean#L267)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixIntervalPairMatching.lean#L294).

More generally, suppose the number of distinct interval obstructions or
the maximum matching of their paired supports is at most \(KM\) for a
fixed nonnegative integer \(K\). Choose a pair of distinct cells from
each obstruction in the count case, or from each support in a minimum
bipartite vertex cover in the matching case. The resulting graph has at
most \(KM\) edges on \(M\) occupied cells. Turán's theorem applied to its
complement gives an independent set in the original graph with at least \(M/(2K+1)\) cells.
Deleting the other cells hits every interval obstruction. Under the
same input conditions, the pre-pruning repair gives all four caps at
the output averages and retains at least \(M/(392r)\) for indexed rows
and \(M/(7056r)\) for distinct nonempty rows, where \(r=2(2K+1)\).
[Finite hitting set](OnlineReachabilityPreservers/HalfSixLinearIntervalObstructions.lean#L122)
· [Interval erasure](OnlineReachabilityPreservers/HalfSixLinearIntervalObstructions.lean#L147)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixLinearIntervalObstructions.lean#L238)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixLinearIntervalObstructions.lean#L258).

A linear set of occupied cell pairs also suffices whenever every
interval obstruction contains both cells of some pair from the set.
The same pair can serve many distinct obstructions, so this condition
can hold for a fixed \(K\) even when both earlier counts grow faster
than \(KM\). The independent set in the graph of chosen pairs yields
the same indexed and distinct nonempty output-average guarantees.
[Cell-pair condition](OnlineReachabilityPreservers/HalfSixLinearIntervalObstructions.lean#L190)
· [Interval erasure](OnlineReachabilityPreservers/HalfSixLinearIntervalObstructions.lean#L197)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixLinearIntervalObstructions.lean#L279)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixLinearIntervalObstructions.lean#L298).

Include every pair of distinct occupied cells at most \(R\) positions
apart in one row or \(C\) places apart in the occurrence order of one
vertex. The occurrence order counts only rows containing that vertex.
Counting the two kinds separately by their earlier cell and positive
rank difference gives at most \((R+C)M\) pairs. If every interval
obstruction contains one such pair, the same output-average bounds
hold with \(K=R+C\).
[Pair count](OnlineReachabilityPreservers/HalfSixNearbyIntervalPairs.lean#L133)
· [Exact pair membership](OnlineReachabilityPreservers/HalfSixNearbyIntervalPairs.lean#L143)
· [Interval condition](OnlineReachabilityPreservers/HalfSixNearbyIntervalPairs.lean#L157)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixNearbyIntervalPairs.lean#L171)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixNearbyIntervalPairs.lean#L188).

When some obstructions have no nearby pair, restrict the bipartite
support graph to those obstructions. A matching bound of \(KM\) in
this remaining graph gives a vertex cover of at most \(KM\) supports.
Add one occupied pair per chosen support to the nearby pairs, for a
total of at most \((R+C+K)M\). The resulting output-average witness
uses \(r=2(2(R+C+K)+1)\) in the earlier retention factors. This test
only needs a linear bound on the remaining matching.
[Remaining support pairs](OnlineReachabilityPreservers/HalfSixResidualIntervalMatching.lean#L13)
· [Empty remaining graph](OnlineReachabilityPreservers/HalfSixResidualIntervalMatching.lean#L21)
· [Pair cover](OnlineReachabilityPreservers/HalfSixResidualIntervalMatching.lean#L129)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixResidualIntervalMatching.lean#L146)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixResidualIntervalMatching.lean#L166).

Row and occurrence ranks can also be measured in selected subsequences.
The interval obstructions and the mass \(M\) still come from the original
input. If the selection has \(F\) occupied cells and every original
obstruction contains a nearby pair in the selection, at most
\((R+C)F\) cell pairs suffice. Under the same regularization hypotheses,
\((R+C)F\le KM\) gives the indexed and distinct nonempty bounds above
with \(r=2(2K+1)\). For simple input, if any selection retaining every
corner satisfies the nearby-pair condition, then the selection of
exactly those corners also satisfies it. A smaller selection may keep
only a pair from each obstruction.
[Pair bound for selected cells](OnlineReachabilityPreservers/HalfSixFocusedIntervalRanks.lean#L37)
· [Exact corner support](OnlineReachabilityPreservers/HalfSixFocusedIntervalRanks.lean#L96)
· [Equivalence for all-corner selections](OnlineReachabilityPreservers/HalfSixFocusedIntervalRanks.lean#L215)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixFocusedIntervalRanks.lean#L232)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixFocusedIntervalRanks.lean#L251).

The selected ranks can also cover part of the original obstruction
family. Restrict the support graph to the obstructions containing no
nearby pair measured in the selected subrows. If every matching in
that graph has size at most \(P\), a minimum bipartite cover supplies
at most \(P\) additional cell pairs. The pair budget is then \((R+C)F+P\). If this is at most \(KM\),
the same witnesses use \(r=2(2K+1)\).
[Remaining support graph](OnlineReachabilityPreservers/HalfSixResidualIntervalMatching.lean#L44)
· [Extend a supplied pair family](OnlineReachabilityPreservers/HalfSixResidualIntervalMatching.lean#L72)
· [Combined pair count](OnlineReachabilityPreservers/HalfSixFocusedIntervalRanks.lean#L54)
· [Indexed witness](OnlineReachabilityPreservers/HalfSixFocusedIntervalRanks.lean#L270)
· [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixFocusedIntervalRanks.lean#L290).

For simple input rows and ordered sublists, an interval support pair
survives exactly when all its corners are retained. The same rule holds
for distinct obstruction unions. Keeping just the original interval
corners therefore preserves the exact support pairs and patterns.
Every corner vertex appears on at least one other row, so erasing cells
at vertices that occur on a single row also preserves the support pairs.
[Exact sublist rule](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L650)
· [Exact support pairs after erasure](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L668)
· [Exact patterns after erasure](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L687)
· [Exact condition for preserving the census](OnlineReachabilityPreservers/HalfSixFocusedIntervalRanks.lean#L312)
· [Pattern preservation on corner rows](OnlineReachabilityPreservers/HalfSixFocusedIntervalRanks.lean#L344)
· [Erasure at vertices occurring on one row](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L717).

Within each actual interval obstruction, a corner has another corner
on its row and another at its vertex. The incidence 2-core therefore
contains all obstruction corners. It is obtained by repeatedly removing
an occupied cell whose row or vertex has no other cell, without
enumerating the obstructions. Charge each removed cell to an endpoint
that becomes empty. Keeping the core as ordered subrows preserves the
exact interval support pairs and loses at most \(n+p\) incidences for
simple input with \(n\) available labels and \(p\) rows.
[Other corners in the same obstruction](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L786)
· [Finite 2-core and loss bound](OnlineReachabilityPreservers/HalfSixIncidenceCore.lean#L16)
· [Ordered incidence core preserves interval pairs](OnlineReachabilityPreservers/HalfSixIncidenceCore.lean#L75).

For half-six output-average cleaning of simple input with positive
budgets at most the input mass, it suffices to handle incidence cores
whose mass exceeds \(390\max(n,p)\). The existing low-mass construction
handles original mass at most \(392\max(n,p)\). Above that threshold,
the incidence core retains at least \(195/196\) of the original mass.
A core bound with factor \(K\) gives the indexed bound with factor
\(\max(392,\lceil196K/195\rceil)\). For distinct nonempty input, the distinct nonempty bound follows
with the existing additional factor of 18.
[Dense incidence core bound](OnlineReachabilityPreservers/HalfSixCoreOutputAverage.lean#L14)
· [Indexed reduction](OnlineReachabilityPreservers/HalfSixCoreOutputAverage.lean#L25)
· [Distinct nonempty reduction](OnlineReachabilityPreservers/HalfSixCoreOutputAverage.lean#L74).

The dense core can be reduced further to a connected component of its
incidence graph. The components partition both budgets and the mass.
One component has both means at least one quarter of the corresponding
mass per ambient row and per ambient vertex of the whole core. If the core mass exceeds \(390\max(n,p)\),
this component has mass greater than \(97\) times its larger budget.
Cleaning the component with factor \(K\) and taking disjoint copies
gives the dense-core bound with factor \(8K\). The copy count respects
the vertex, row, and incidence bounds, and the output averages are
preserved by identical copies.
[Component connectedness](OnlineReachabilityPreservers/HalfSixIncidenceComponents.lean#L72)
· [Exact budget and mass sums](OnlineReachabilityPreservers/HalfSixIncidenceComponents.lean#L88)
· [Component with both compatible means](OnlineReachabilityPreservers/HalfSixIncidenceComponents.lean#L210)
· [Connected dense core bound](OnlineReachabilityPreservers/HalfSixIncidenceComponents.lean#L261)
· [Reduction from the full core](OnlineReachabilityPreservers/HalfSixIncidenceComponents.lean#L293).

A cut at one row or vertex gives a finer partition of the occupied
cells. After omitting the endpoint and finding the remaining incidence
components, put the omitted endpoint back in each component containing
a neighbor. A row cut assigns each cell to the component of its vertex,
and a vertex cut assigns it to the component of its row. The original
row order is retained, and simple rows give an exact partition of the
incidence mass. The side opposite the cut keeps its total budget. On
the cut side, deduct one from each positive branch size. The sum of
the resulting sizes is at most the original size minus one. Each branch is
connected, except that the isolated component of the omitted endpoint
supplies no branch.
[Exact cells after a row cut](OnlineReachabilityPreservers/HalfSixIncidenceCuts.lean#L86)
· [Exact cells after a vertex cut](OnlineReachabilityPreservers/HalfSixIncidenceCuts.lean#L158)
· [Row-cut accounting](OnlineReachabilityPreservers/HalfSixIncidenceCuts.lean#L112)
· [Vertex-cut accounting](OnlineReachabilityPreservers/HalfSixIncidenceCuts.lean#L184)
· [Row-cut branch connectivity](OnlineReachabilityPreservers/HalfSixIncidenceCuts.lean#L243)
· [Vertex-cut branch connectivity](OnlineReachabilityPreservers/HalfSixIncidenceCuts.lean#L294).

When the original incidence graph is connected, every residual
component other than the omitted endpoint's isolated component has a
positive-mass branch. A cut with at least two components besides the
isolated endpoint gives strictly smaller branches. Both debited budgets
are nonincreasing across the split.
For the positive branches, the sum of mass minus the two budgets plus
one is at least that quantity in the original system. A single-edge
branch contributes zero to this sum.
[Positive row-cut branches](OnlineReachabilityPreservers/HalfSixIncidenceCuts.lean#L424)
· [Positive vertex-cut branches](OnlineReachabilityPreservers/HalfSixIncidenceCuts.lean#L437)
· [Strict row-cut descent](OnlineReachabilityPreservers/HalfSixIncidenceCuts.lean#L458)
· [Strict vertex-cut descent](OnlineReachabilityPreservers/HalfSixIncidenceCuts.lean#L469)
· [Both debits after a row cut](OnlineReachabilityPreservers/HalfSixIncidenceCuts.lean#L489)
· [Both debits after a vertex cut](OnlineReachabilityPreservers/HalfSixIncidenceCuts.lean#L499)
· [Mass excess after a row cut](OnlineReachabilityPreservers/HalfSixIncidenceCuts.lean#L545)
· [Mass excess after a vertex cut](OnlineReachabilityPreservers/HalfSixIncidenceCuts.lean#L556).

Repeat proper cuts until each retained component has no further proper
cut and has at least two rows and two vertices. Ordered restriction
and relabeling preserve half-bridge exclusion at the given cutoff. The
two debited budgets and signed excess telescope, so the dropped
single-edge pieces leave retained mass at least \(M-n-p+1\).
For a connected simple input of mass greater than \(97\max(n,p)\), there is
a terminal piece within both original budgets with both means at least
one ninth of the corresponding original means. Its mass exceeds
\(10\) times its larger budget. A uniform output-average factor
\(K\) for such dense terminal pieces gives a factor \(18K\) for
connected dense cores by taking disjoint copies of the cleaned piece.
The dense terminal bound remains open.
[Proper-cut condition](OnlineReachabilityPreservers/HalfSixTerminalIncidenceBlocks.lean#L18)
· [Terminal decomposition](OnlineReachabilityPreservers/HalfSixTerminalIncidenceBlocks.lean#L216)
· [Block with both compatible means](OnlineReachabilityPreservers/HalfSixTerminalIncidenceBlocks.lean#L335)
· [Dense terminal bound](OnlineReachabilityPreservers/HalfSixTerminalIncidenceBlocks.lean#L408)
· [Reduction from connected cores](OnlineReachabilityPreservers/HalfSixTerminalIncidenceBlocks.lean#L417).

In a terminal block, omitting any row or vertex leaves all other
endpoints in one connected component of the incidence graph. Each
occupied cell therefore has another cell in its row and at its vertex.
Every occupied cell lies on an undirected incidence cycle.
[Connectivity after omitting a row](OnlineReachabilityPreservers/HalfSixTerminalIncidenceBlocks.lean#L486)
· [Connectivity after omitting a vertex](OnlineReachabilityPreservers/HalfSixTerminalIncidenceBlocks.lean#L495)
· [No incidence leaves](OnlineReachabilityPreservers/HalfSixTerminalIncidenceBlocks.lean#L504)
· [Incidence cycle through each occupied cell](OnlineReachabilityPreservers/HalfSixTerminalIncidenceBlocks.lean#L545).

For the half-six output-average problem, the finite-separator reduction
selects one connected ordered block. The block keeps both original budgets and at
least two fifths of each original mean. At the connected-core threshold
of \(97\max(n,p)\), the selected block has no separator of at most four
endpoints, has minimum degree and minimum row length at least 47, and
satisfies the joint lower bound at its own averages. A factor-\(K\)
cleaner for this class gives factor \(5K\) on connected dense cores.
The cleaner on this class is still an open proof obligation.
[Finite-separator selection](OnlineReachabilityPreservers/HalfSixFiniteCutTerminalBlocks.lean#L628)
· [Restricted cleaning statement](OnlineReachabilityPreservers/HalfSixFiniteCutTerminalBlocks.lean#L726)
· [Connected-core reduction](OnlineReachabilityPreservers/HalfSixFiniteCutTerminalBlocks.lean#L736)
· [Indexed transfer](OnlineReachabilityPreservers/HalfSixFiniteCutTerminalBlocks.lean#L751)
· [Distinct nonempty transfer](OnlineReachabilityPreservers/HalfSixFiniteCutTerminalBlocks.lean#L768).

The sharper score uses \(C\ge\lfloor(t+1)^2/4\rfloor\). For inputs at or below
the new density threshold, a single spanning row or singleton rows
retain the larger original budget in mass. Thus any fixed \(t\ge2\)
and admissible \(C\) give a reduction to blocks with no separator of
size at most \(t\), the joint degree bound, and minimum degree and row
length at least \(C+39\). A factor-\(K\) cleaner on those blocks gives
factor \(\max(10C,5K)\) on connected dense cores. At \(t=5,C=9\), the
original density threshold alone suffices, with minimum 48 and factor
\(5K\). The cleaner on the restricted class remains open.
[Sharper block selection](OnlineReachabilityPreservers/HalfSixFiniteCutTerminalBlocks.lean#L475)
· [Arbitrary fixed separator limit](OnlineReachabilityPreservers/HalfSixFiniteCutTerminalBlocks.lean#L699)
· [Five-endpoint reduction](OnlineReachabilityPreservers/HalfSixFiniteCutTerminalBlocks.lean#L743).

| Source | Mathematical obligation |
| --- | --- |
| Definition 2 | Half-\(k\)-bridge-free means no bridge of size at most \(k\) whose last arc precedes the river. |
| Lemmas 23 and 39 | [Acyclic cleaning](OnlineReachabilityPreservers/BalancedRegularization.lean) checks both original budgets, all four degree and length caps, and retention of at least one sixteenth of the original mass when the mass is at least both original counts. It preserves the bridge exclusions at every size. [Local cleaning](OnlineReachabilityPreservers/LocalBalancedRegularization.lean) gives the same budgets and caps through size four under unique intersections and through size three for arbitrary simple paths with mass at least both counts. For simple paths excluding half-bridges through size four whose mass is at least twice both counts, [opposite-intersection pruning](OnlineReachabilityPreservers/OppositeIntersectionPruning.lean) followed by local cleaning gives both original budgets, at least one thirty-second of the mass, lower caps at one eighth of the original averages and upper caps at four times those averages. It preserves the half exclusion and preserves full exclusion when the input has it. The [pruning bound with first incidences](OnlineReachabilityPreservers/OppositeIntersectionPruning.lean) retains at least \((M+s)/2\) incidences, where \(s\) is the number of original nonempty paths. At a maximum with positive vertex budget, \(s=p\). [Two opposite rows](OnlineReachabilityPreservers/OppositePruningGain.lean) attain equality for every positive vertex count. If every original path is nonempty, the pruned paths satisfy both upper caps, and the original mean path length is at most \(C\), the [frozen peeling argument](OnlineReachabilityPreservers/LocalFrozenCleaning.lean) yields both budgets, all four original-average caps, and retention at least \(M/(2C)\). [Output-average cleaning](OnlineReachabilityPreservers/LocalAverageCleaning.lean) gives a witness at the unrestricted size-four maximum in either bridge mode. It meets both budgets, retains at least one 392nd of the maximizing mass, and keeps all four factor-four caps relative to the witness's averages. [Full-bridge cleaning with frozen averages](OnlineReachabilityPreservers/LocalFrozenCleaning.lean) retains at least one 119th of the maximum without unique intersections, within both original budgets and all four original-average caps at full bridge cutoffs three through five. When the mass lies between the larger budget and eight times it, the [low-mass witnesses](OnlineReachabilityPreservers/LocalFrozenLowMass.lean) retain at least one eighth of the mass and meet both budgets and all four original-average caps. They exclude every full bridge, and apply to both modes for simple families excluding half-bridges at a cutoff of at least two. This includes every unrestricted maximum when either positive budget is at most eight. [Length truncation](OnlineReachabilityPreservers/LocalFrozenCleaning.lean) and [a common vertex partition](OnlineReachabilityPreservers/VertexPartitionCleaning.lean) give both budgets, all four frozen caps and mass at least \(M/16\) when the length-capped subsystem fits both original budgets and still has at least \(3M/4\) incidences. Keeping the pieces of a common partition preserves both bridge exclusions at every cutoff. The subsequent vertex split is justified for full bridges at every cutoff and for half-bridges through size four. Already capped degrees also suffice at any cutoff. Both shared partitions can also be applied together. The [occupied-support cleaning theorem](OnlineReachabilityPreservers/CommonPartitionCleaning.lean) preserves mass and both exclusions at every cutoff while splitting every incidence by its path and vertex parts. It counts only occupied copies and pieces, using the number of incident parts of each original vertex and each original path. If the full mass meets the two upper caps after partitioning and each occupied support fits within four thirds of its original budget, a restriction to both budgets has all four frozen caps and at least \(M/16\) mass. The common-partition proof also gives an explicit grouping criterion in terms of occupied input supports, upper-cap capacities, and the numbers of opposite groups. [Ordered-path cleaning](OnlineReachabilityPreservers/ContiguousHalfCleaning.lean) retains \(M/16\) and all four frozen caps through size four by splitting, restriction, and peeling for simple paths with positive budgets and mass at least both counts, when there are no two distinct partners reversing strictly nested intervals with the inner partner later than the split parent. For any fixed ordered disjoint split, half-4 exclusion is equivalent to the absence of a nested reversal whose required four steps all survive in the pieces. [Synchronized cleaning](OnlineReachabilityPreservers/LocalFrozenCleaning.lean) keeps both budgets, all four original caps and at least \(M/119\) for simple systems with a half cutoff from three through five that also exclude full bridges through size three. A collision under the degree-split projection would erase at least two steps and leave a forbidden full bridge. Mirrored path cuts then preserve the half exclusion up to size five. The [average-width examples](OnlineReachabilityPreservers/AverageSplitAudit.lean) exhibit the failure after the printed mean-width midpoint procedure terminates and after the exact factor-four-width block split. The same audit proves that every arrival permutation of one fully bridge-free family still has the nested obstruction. The [unrestricted half-four witness](OnlineReachabilityPreservers/FrozenHalfFourCleaning.lean) retains at least \(M/5000\) under the frozen caps and both original budgets. The unrestricted full-six witness retains at least \(M/5000\) under the same caps and budgets. When every opposite comparison in a simple half-five-free input comes from complete reverse rows, the [paired cleaning theorem](OnlineReachabilityPreservers/HalfFiveReverseClassCleaning.lean#L231) retains at least \(M/8\), keeps both budgets and all four original-average caps, and has a [distinct nonempty form](OnlineReachabilityPreservers/HalfFiveReverseClassCleaning.lean#L282). The [same guarantee](OnlineReachabilityPreservers/HalfFiveMatchedPartnerCleaning.lean#L168) holds if each row has at most one opposite partner, even when the common vertices do not exhaust either row. The [bounded local-partner theorem](OnlineReachabilityPreservers/HalfFiveBoundedLocalPartners.lean#L300) allows several opposite partners for a row at different vertices, provided each opposite pair's common vertices fit the original upper length cap. The [local-partner theorem](OnlineReachabilityPreservers/HalfFiveLocalPartnerCleaning.lean#L287) removes the bound on the number of common vertices while retaining the per-vertex uniqueness hypothesis. The [small-branching theorem](OnlineReachabilityPreservers/HalfFiveBranchingCleaning.lean#L212) permits overlapping opposite partners and retains \(M/250\) if at most one tenth of the original incidences have several later partners. The [long-intersection condition](OnlineReachabilityPreservers/HalfFiveBranchingCleaning.lean#L258) guarantees this when each opposite pair shares at least eleven vertices. A [dense full-five-free example](OnlineReachabilityPreservers/HalfFiveLinkBranchingAudit.lean#L500) exceeds both the few-link and sparse-branching thresholds and already satisfies the four original-average caps. An [uneven-length example](OnlineReachabilityPreservers/HalfFiveLinkBranchingAudit.lean#L780) exceeds both thresholds and loses over half the mass in every rowwise sublist at the original upper width, yet its long-row prefixes meet both original budgets and all four original-average caps with two fifths of the input mass. The corresponding [exact simultaneous clipping optimum](OnlineReachabilityPreservers/HalfFiveLinkBranchingAudit.lean#L1189) is \(105N+9D\), below the full-support peeling charge, where \(N\) is the number of long rows and \(D\) the original upper degree cap. Its minimizing cut certifies \(96N\) selected incidences against a \(63N\) charge on the long-row rectangle. Unrestricted half cleaning at the starting averages stays open at cutoffs of at least five. At the witness's own averages it stays open at cutoffs of at least six. At larger full cutoffs, [support restriction](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L561) gives the original caps when \(4k\ge3\min(n,p)\). At a fixed positive fraction of the smaller budget, it also gives [output-average caps](OnlineReachabilityPreservers/FrozenFullNearCutoff.lean#L239). At arbitrary full cutoffs, a [logarithmic loss](OnlineReachabilityPreservers/FullLengthBucketCleaning.lean#L237) suffices for the four output-average caps. The general constant-factor claims at the remaining finite cutoffs of at least seven stay open. The printed path split can create a [half-7-bridge with unique intersections](OnlineReachabilityPreservers/UniqueSplitAudit.lean). The degree split can create a [half-5-bridge without unique intersections and a half-6-bridge with unique intersections](OnlineReachabilityPreservers/VertexSplitAudit.lean). The same split preserves full exclusion at all sizes. |
| Definition 3 and Lemma 24 | In a triple of distinct path indices, the middle path meets \(\pi_1\) before meeting \(\pi_3\), with \(\pi_3\) earlier in arrival order than the middle path. [CyclicIntersections](OnlineReachabilityPreservers/CyclicIntersections.lean) proves the fiber bound for arbitrary simple paths and the left and right order properties when a witness is chosen for each middle path. The right order becomes strict under full bridge-freeness. Multiple witnesses for one middle path can occur. [IntersectionOrder](OnlineReachabilityPreservers/IntersectionOrder.lean) proves uniqueness under a common vertex order for the incidence counts downstream. |
| Lemmas 25–27 | The corrected tail inequality is checked in [SourceAudit](OnlineReachabilityPreservers/SourceAudit.lean). [GeneralInitial](OnlineReachabilityPreservers/GeneralInitial.lean) proves the chain lower count for distinct path triples and the initial \(O(n+(np)^{2/3}+p)\) incidence bound for arbitrary ordered simple paths. Opposite-intersection pruning provides unique witnesses before counting, and every retained triple is a triple in the original paths. [PairwiseInitial](OnlineReachabilityPreservers/PairwiseInitial.lean) uses the same threshold argument in the common-order case. |
| Lemma 28 | Close pairs in the ordered \(R\)-fibers charge into sampled branching subsystems. For \(\ell\ge h\ge Cp/(\ell d^2)\), the mean \(Q\)-count is \(\Omega(h\sum_R\lvert R\rvert^2/(\ell p))\). [LocalBranching](OnlineReachabilityPreservers/LocalBranching.lean) proves the finite lower comparison and its dense normalization for local path orders with unique intersections. Every online charge with its right endpoint on the base has its left start before that endpoint on the base. The full-bridge-free charges have both endpoints off the base. [BranchWindow](OnlineReachabilityPreservers/BranchWindow.lean) supplies the common scaling arithmetic. The right-side distance uses the two distinct middle paths. |
| Lemmas 29–31 | [Weak majorization](OnlineReachabilityPreservers/Majorization.lean) and its [integral version](OnlineReachabilityPreservers/IntegralMajorization.lean) are checked. [SecondMoment](OnlineReachabilityPreservers/SecondMoment.lean) proves the acyclic second-moment estimate with explicit constants from the inductive size bound on subfamilies. The proof sorts the path indices and bounds clipped powers. [LocalOffBaseMoment](OnlineReachabilityPreservers/LocalOffBaseMoment.lean) proves the same three-term estimate for actual induced vertex samples of simple lists under the subfamily bound, allowing different local orders. |
| Lemmas 32–33 | [LocalBranchingDegrees](OnlineReachabilityPreservers/LocalBranchingDegrees.lean) checks the count for all long paths in the actual predecessor subsystem and for the subset of base paths avoiding the fixed vertex. It gives the expected high-degree count for thresholds above the envelope constant and the deterministic incidence bound. Each path has its own order. The branching identity uses unique intersections. |
| Lemmas 34–36 | [LocalBranchingDegrees](OnlineReachabilityPreservers/LocalBranchingDegrees.lean) bounds \(Q_1\) by weighted middle-path squares in local orders. [LocalOffBaseMoment](OnlineReachabilityPreservers/LocalOffBaseMoment.lean) checks the dyadic triangle inequality and each sampled moment in the actual subsystems. [LocalOffBaseAverage](OnlineReachabilityPreservers/LocalOffBaseAverage.lean) proves the full off-base expectation. The cyclic source-membership inference in Lemma 35 has a [checked counterexample](OnlineReachabilityPreservers/SplitAudit.lean). [LocalOnBaseCounting](OnlineReachabilityPreservers/LocalOnBaseCounting.lean) handles on-base targets after a near predecessor via source-restricted suffixes. [LocalFullOnBaseCounting](OnlineReachabilityPreservers/LocalFullOnBaseCounting.lean) counts targets before a near predecessor via half-3 and half-4-bridge exclusions and combines both directions. With unique intersections, the uniform caps and the inductive envelope, [LocalOnlineAverage](OnlineReachabilityPreservers/LocalOnlineAverage.lean) proves both terms for all \(Q_2\) tuples and the full \(Q\) expectation with the paper's exponents and without logarithmic loss. |
| Lemma 37 and Theorem 38 | [OnlineBound](OnlineReachabilityPreservers/OnlineBound.lean) compares the lower and upper \(Q\)-bounds with \(h\asymp p/(\ell d^2)\), including \(h>\ell\) and \(h>d\). [OnlineArithmetic](OnlineReachabilityPreservers/OnlineArithmetic.lean) absorbs the two lower-order terms. [LocalOnlineBound](OnlineReachabilityPreservers/LocalOnlineBound.lean) proves the corrected update with unique intersections and all finite iterates for arbitrary simple paths with the half-bridge exclusion through four. [LocalOnlineLimit](OnlineReachabilityPreservers/LocalOnlineLimit.lean) proves the unrestricted limiting bound with a single slack function tending to zero in \(n\) and one constant uniform in both \(n\) and \(p\). [OnlineSharp](OnlineReachabilityPreservers/OnlineSharp.lean) gives the unrounded graph rate. |
| Lemmas 40–42 and Theorem 43 | [LocalOfflineCounting](OnlineReachabilityPreservers/LocalOfflineCounting.lean) proves Lemma 41's off-base branching uniqueness and injection into the sampled path pairs in local orders. [OfflineMoment](OnlineReachabilityPreservers/OfflineMoment.lean) checks the logarithmic moment from subfamily incidence bounds. [LocalOfflineMoment](OnlineReachabilityPreservers/LocalOfflineMoment.lean) applies it to the actual local-order samples. [OfflineArithmetic](OnlineReachabilityPreservers/OfflineArithmetic.lean) checks the three-term comparison with third term \(n^{1/(b+1)}p^{(2b+1)/(2b+2)}\). [LocalOfflineBound](OnlineReachabilityPreservers/LocalOfflineBound.lean) gives the unrestricted update and a constant uniform over all iterations. At the limit Theorem 43 holds for arbitrary simple paths with the exact exponent \(1/\sqrt2\) and zero exponent slack. |

For Lemma 23, a [distinct three-row maximizer on four vertices](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L86)
attains mass nine for every half cutoff of at least two. The initial
deletion step removes nothing. An allowed [balanced degree split](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L108)
keeps half-four exclusion, then the [printed midpoint split](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L132)
creates a [half-four bridge](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L146).
The cutoff-four replacement proves the cleaning existence claim.

The same budgets have [full maximum nine](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L169).
A permitted degree split followed by balanced splits of both spanning
rows creates a [full four-bridge](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L247)
when the reverse row is divided into interleaved disjoint subsequences.
The cited Appendix B requires pieces that concatenate to the original row.

For Lemmas 23 and 39, the [component-cut theorems](OnlineReachabilityPreservers/ComponentSplitCleaning.lean)
cover possibly cyclic simple paths whose visits to each strongly connected
component of the precedence graph have length at most \(\lfloor M/p\rfloor\).
For \(M\) at least both positive budgets, they retain \(M/16\) within both
original budgets and all four frozen caps. The full exclusion remains at
the input cutoff and can hold at every size. The half exclusion uses
the original parent order and also needs capped input degrees, cutoff at most
four, or full exclusion through two less than its cutoff.
The same bridge conclusions hold if each visit fits the larger limit
\(\lfloor4M/p\rfloor\). Counting adjacent pieces permits the larger
limit with \(M/54\) retention, both original budgets, and all four
frozen caps. If visits longer than that cap hold at most \(M/56\) of the
mass, [deleting the long visits](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1072)
preserves the bridge exclusions and leaves all remaining visits within it.
The original caps and both budgets still hold in a witness with at least
\(M/108\) mass, with the same degree condition in half mode.
An additional [ordered-cut criterion](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1333)
excludes returns across each cut within \(\max(0,k-3)\) precedence edges.
For fixed cutoff \(k\),
[no precedence cycle of length at most \(k-2\)](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1596)
implies this criterion. Half exclusion in the degree split itself only
needs the absence of cycles through \(k-3\). In either bridge mode the
resulting factor-four block cleaning
retains \(M/16\) for simple paths with mass at least both positive budgets,
with both budgets and all four original-average caps. The
[deletion variant](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1644)
retains \(M/32\) under the same original budgets and caps when rowwise
deletions of at most \(M/18\) incidences remove the short cycles. Longer
cycles may remain in both variants. The [width-cut condition](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1581)
requires the bounded-return exclusion only for pairs across the actual
factor-four cuts. The earlier half-bridge degree-split result uses one of the
[four sufficient conditions](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1550).
[A separate degree-split condition](OnlineReachabilityPreservers/BridgeVertexProjection.lean)
excludes walks of length at most \(\max(0,k-3)\) between distinct copies
of one vertex in the copied rows. This suffices because erasing closed
sections preserves the last arc whenever the terminal projected corner
is unique in the chain. With the width-cut condition it gives the
same [\(M/16\) guarantee](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1885).
The [actual-piece criterion](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2142)
tests for returns across the same width cuts using only strict comparisons
on copied pieces. It retains at least \(M/16\) within both original budgets
and all four frozen caps in both modes.
Half mode still requires a sufficient degree-split condition. The
[checked example](OnlineReachabilityPreservers/ActualPieceReturnAudit.lean)
passes the copied test at cutoff seven and fails the original test.
[The earlier-block degree test](OnlineReachabilityPreservers/BackwardCopyReturns.lean)
rules out only copied returns from later to earlier blocks of one
vertex within \(\max(0,k-3)\) steps. With the actual-piece width test
it gives the same \(M/16\) guarantee in half mode. The example has a
short forward return and passes the earlier-block test.
[Safe boundaries on the copied rows](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2236)
give \(M/54\) with both original budgets and all four frozen caps
when every run fits the factor-four width and the degree split
preserves the requested exclusion. If each run fits the original
mean path length rounded down, the bound is
[\(M/16\)](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2251).
The [same twelve-vertex example](OnlineReachabilityPreservers/ActualPieceReturnAudit.lean)
has an original run of length six and copied runs of length at most one.
[Removing long copied runs](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2352)
keeps the original degree labels and safe boundaries fixed.
When the removed runs hold at most \(M/56\), it gives \(M/108\)
with both budgets and all four frozen caps, under the same
degree-split premise in either mode.
[Clipping each run to the original width](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2530)
charges only its excess. The exact excess sum can replace the deleted
mass in the \(M/56\) condition and yields the same \(M/108\) retention guarantee,
both original budgets, and all four frozen caps.
[Targeted deletions from the fixed degree copies](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2620)
test the width cuts on the surviving paths. If those cuts pass and
at most \(M/18\) incidences were deleted, the result gives
\(M/32\) with both original budgets and all four frozen caps under
the same degree-split premise in either mode.
The [same two tests on retained degree copies](OnlineReachabilityPreservers/BackwardCopyReturns.lean#L249)
also work for half exclusion when the unmodified copies fail it.
Passing the earlier-block test certifies half exclusion on the retained
copied rows. Passing the width test preserves it on the resulting
pieces. The frozen guarantee stays \(M/32\) at loss at most \(M/18\).
Arbitrary monotone ranks at terminal incidences suffice for the
earlier-block proof. Require the copied rows to project to the original
vertex lists in order. With at most \(4n/3\) copy labels and original
degree caps, passing the two
return tests gives the same frozen \(M/16\) guarantee and both budgets.
[Ranked degree rows](OnlineReachabilityPreservers/BackwardCopyReturns.lean#L269).
Selected safe arrival gaps give one way to produce these ranks. The
first and last rows of a possible backward return must straddle a
chosen gap. Counting occupied labels and checking the copy loads and
actual path pieces gives the same frozen guarantee.
[Safe degree gaps](OnlineReachabilityPreservers/BackwardCopyReturns.lean#L447).
When each safe degree run fits the original mean degree rounded down,
packing by its start count ensures the degree and support bounds without
additional load or label-count hypotheses. The width-piece test still
applies to the resulting rows. [Packed degree runs](OnlineReachabilityPreservers/PackedDegreeGaps.lean#L236).

The path-side result starts with admissible simple copied rows of mass
\(M\) at least both positive budgets. The rows have at most \(4n/3\)
labels and meet the original degree cap. Choose path gaps with no
backward return of at most
\(\max(0,k-3)\) edges in the precedence graph of those rows. If every
run fits the original mean length rounded down, greedy packing keeps
both original budgets, all four frozen caps and at least \(M/16\) of
original mass in either bridge mode.
[Chosen path gaps](OnlineReachabilityPreservers/PackedDegreeGaps.lean#L274).

The two packings compose. The original simple rows exclude the chosen
bridges through \(k\) and their mass \(M\) is at least both positive budgets.
Choose degree runs of size at most \(\lfloor M/n\rfloor\) and then path runs of
size at most \(\lfloor M/p\rfloor\) on the resulting rows. Half mode requires
each chosen degree gap to pass the earlier-copy return test on the
original graph. In both modes the path test uses the full precedence
graph of the resulting copied rows.
Packing preserves the full original mass. Restricting the supports and
peeling give at least \(M/16\) with both budgets and all four frozen caps.
[Compose the two packings](OnlineReachabilityPreservers/PackedDegreeGaps.lean#L295).

The mean-run and factor-four run bounds can both fail. On \(2m-1\)
vertices, take one row of increasing even labels and the \(2m-2\) rows
\([i,i-1]\) for \(i>0\). The simple paths have unique intersections, mass
\(5m-4\), degree at most three, and full bridge exclusion at every cutoff.
At cutoff \(k\ge 5\), a two-edge return through an odd vertex crosses
each interior gap of the even row. Every safe choice leaves a run of
length \(m\). The prescribed degree stride keeps each vertex in copy block
zero, so the obstruction persists for every choice of degree gaps. For
\(m\ge 10\) the original upper width is at most nine. A separate low-mass
construction achieves the frozen caps, both budgets, and at least
\(M/8\) for \(m>0\) and \(k\ge 2\).
[Forced run after degree packing](OnlineReachabilityPreservers/ForcedPathReturnRuns.lean#L303) · [Separate frozen witness](OnlineReachabilityPreservers/ForcedPathReturnRuns.lean#L353).

A rank test on the actual pieces can handle those returns. The parent
rows exclude the selected bridges through \(k\). Every strict comparison
in a piece occurs in its parent. Require rank to increase weakly along
every surviving comparison and distinct pieces of one parent to have
disjoint sets of ranks. For a river
comparison that strictly increases rank, rule out a detour of at most
\(k-1\) edges in the precedence graph which omits that piece. Any bridge
through \(k\) would then stay at one rank. Its arc and river labels project
to distinct parent rows, preserving the cutoff in both modes when the
pieces retain parent arrival order. The forced-run family preserves both
exclusions in the standard contiguous blocks at each fixed width of at
least two. For
\(m\ge 10\) and \(k\ge 5\), the original-width split passes the rank test
and still contains the two-edge return across its first width cut.
[Rank test](OnlineReachabilityPreservers/BridgeRiverRanks.lean#L43) · [The original-width split](OnlineReachabilityPreservers/ForcedPathReturnRuns.lean#L560).

The rank condition has a finite component test. Start with the actual
piece comparisons. Add the reverse of each possible river comparison
whose endpoints have a detour of at most \(k-1\) edges in the graph
omitting that piece. A suitable rank exists exactly when different
pieces of one parent meet disjoint strongly connected components of
this graph. Start with simple paths of mass \(M\) at least both positive
budgets. If degree copying preserves the chosen exclusion and its
original-width pieces pass the component test, the cleaned witness meets
both budgets and all four frozen caps and keeps at least \(M/16\) in either
mode.
[Rank existence](OnlineReachabilityPreservers/RiverDetourComponents.lean#L99) · [Frozen cleaning from the component test](OnlineReachabilityPreservers/RiverDetourComponents.lean#L148).

Each bridge through \(k\) lies in one component of the constraint graph.
If different pieces of the same parent meet that component, test short
returns using only the vertices and comparisons in the component.
The return radius is \(\max(0,k-3)\) and the comparisons between pieces
use the copied parent rows. Start with simple paths, positive budgets and
mass \(M\) at least both budgets. With admissible degree copies, passing
this test at the two original widths preserves either bridge exclusion
and gives a frozen witness with mass at least \(M/16\), both budgets and
all four caps.
[Restriction proof](OnlineReachabilityPreservers/BridgeRiverRanks.lean#L103) · [Component return test](OnlineReachabilityPreservers/RiverDetourComponents.lean#L171) · [Frozen witness](OnlineReachabilityPreservers/RiverDetourComponents.lean#L192).

A projection that identifies no occupied incidences sends a bridge to
a closed trail of length at most \(2k\). If the trail revisits a label
before closure, cut it at the two visits and shorten both circuits
while keeping their first edges. The marked test keeps these edges
with the same copy, so a bridge projects with distinct arc and river
rows and distinct corners. Check the degree test on the original
graph and the row test on the degree-copied graph.
For simple admissible indexed input with positive budgets and
\(M\ge\max(n,p)\), tests at the original widths give both budgets,
all four starting caps and \(M/16\). For output-average caps the
marked tests are at widths \(\lfloor 2m/n\rfloor\) and
\(\lfloor 2m/p\rfloor\) in rectangles of mass \(m\) when
\(M\le49m\) and \(M>392\max(n,p)\). This gives both budgets,
all four output-average caps and \(M/392\).
[Marked edges after a revisit](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L59)
· [Short-cycle projection](OnlineReachabilityPreservers/MarkedCyclePairCleaning.lean#L20)
· [Bridge projection](OnlineReachabilityPreservers/MarkedCyclePairCleaning.lean#L137)
· [Degree and row splits](OnlineReachabilityPreservers/MarkedCyclePairCleaning.lean#L265)
· [Starting-average caps](OnlineReachabilityPreservers/MarkedCyclePairCleaning.lean#L278)
· [Output-average caps](OnlineReachabilityPreservers/MarkedCyclePairCleaning.lean#L298).

For the row test after degree copying, it suffices to impose the
marked pair condition in the original graph. Mapping a cycle may identify vertices.
Orient each short cycle with its root-incident marked edge first, so
shortening the resulting circuit retains that edge. Edge injectivity
keeps the two cycles disjoint, and their total length does not increase.
The test still uses the incidences of the actual copied row pieces.
[Marks under injective projection](OnlineReachabilityPreservers/MarkedCyclePairTransport.lean#L10)
· [Marks under edge-injective projection](OnlineReachabilityPreservers/MarkedCyclePairTransport.lean#L90)
· [Original graph test after degree copying](OnlineReachabilityPreservers/MarkedCyclePairTransport.lean#L110).

The marked incidences may be packed into the first block at each
vertex and row. Projecting a copied row back to its original row
injects its marked vertices into the original marked vertices, so
both size hypotheses can be checked on the original system. For
simple admissible indexed input of mass \(M\ge\max(n,p)\) and positive
budgets, the marked sets must fit the original widths
\(\lfloor4M/n\rfloor\) and \(\lfloor4M/p\rfloor\). This gives both
budgets, all four starting-average caps and at least \(M/16\).
For supplied simple admissible rows of mass \(K\le M\) on the same
budgets, the fixed-width form gives \(M/R\) under \(8(R+2)M\le9RK\)
when their marked supports fit at the widths determined by \(M\).
[Marked rows at a vertex](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L700)
· [Marked vertices in a row](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L622)
· [Protected degree packing](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L720)
· [Protected row packing](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L650)
· [Bounding marks after degree packing](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L774)
· [Original widths and caps](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L843)
· [Retained mass at fixed widths](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L805).

There is a joint deletion when some marked support exceeds its
width. Select enough incidences to remove the excess on each side
and take their union. Each remaining marked pair was present before
deletion, so both surviving marked supports fit. If the sum of
the original overflows is at most \(M/18\), the protected packing
and trimming keep at least \(M/32\) with both original budgets and
all four starting-average caps. This works at any finite cutoff
in either bridge mode for simple admissible indexed input with
positive budgets and \(M\ge\max(n,p)\). For distinct nonempty input,
cutoff at least two suffices for a distinct nonempty witness.
[Total marked overflow](OnlineReachabilityPreservers/MarkedCycleSupportErasure.lean#L13)
· [One deletion mask fits both widths](OnlineReachabilityPreservers/MarkedCycleSupportErasure.lean#L35)
· [Frozen caps with an explicit overflow charge](OnlineReachabilityPreservers/MarkedCycleSupportErasure.lean#L92)
· [Indexed witness](OnlineReachabilityPreservers/MarkedCycleSupportErasure.lean#L124)
· [Distinct nonempty witness](OnlineReachabilityPreservers/MarkedCycleSupportErasure.lean#L140).

Whole connected components of a finite incidence constraint graph
can be packed consecutively, keeping all labels of each component
in one bin. At capacity \(W\) and maximum component size \(b\le W\),
each bin after the first has at least \(W-b+1\) labels. For original
width \(W=\lfloor4M/n\rfloor\) with \(n>0\) and \(4b\le W\), the bound
on the number of extra bins sums within the one-third budget allowance.
[Width and number of component bins](OnlineReachabilityPreservers/IncidenceComponentPacking.lean#L208)
· [A component stays in one bin](OnlineReachabilityPreservers/IncidenceComponentPacking.lean#L256)
· [Quarter-width budget allowance](OnlineReachabilityPreservers/IncidenceComponentPacking.lean#L126).

Apply component packing to the graph of marked pairs on the
incidences at each original row and vertex. If each component
has at most a quarter of the applicable original width, both
splits preserve the cutoff and all incidences. Each degree-copied row
component injects into an original row component, so the size bounds
can both be checked before splitting. Comparisons inside each piece
keep their original direction, and the pieces follow the parent arrival order.
For positive budgets, simple admissible indexed input and
\(M\ge\max(n,p)\), the one-third allowances give both original
budgets, all four starting-average caps and at least \(M/16\) in either
bridge mode. The distinct nonempty version uses cutoff at least two.
[Degree component graph](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L15)
· [Row component graph](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L24)
· [Vertex copy budget](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L372)
· [Row piece budget](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L413)
· [Component size after degree copying](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L540)
· [Indexed component cleaning](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L618)
· [Distinct nonempty component cleaning](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L637).

If supplied simple admissible rows retain mass \(K\le M\), the
same component tests can use the widths determined by \(M\). Both
original budgets and all four caps at the reference averages hold
with retained mass at least \(M/R\) when \(8(R+2)M\le9RK\).
[Vertex copy budget at the reference width](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L365)
· [Retained-mass component cleaning](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L602).

For a simple admissible input of mass \(M\), let \(E\) sum the excess
sizes of the marked components on both axes above their respective
quarter-width limits. One shared deletion mask removes at most \(E\)
occupied incidences and makes every surviving component fit.
With positive budgets at most \(M\), the indexed cleaning retains
at least \(M/32\) when \(18E\le M\), preserving both budgets, the
cutoff and all four original-average caps. The distinct nonempty
version uses cutoff \(k\ge2\).
[Component overflow](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L246)
· [Shared deletion mask](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L252)
· [Indexed cleaning](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L298)
· [Distinct nonempty cleaning](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L314).

A row or vertex that already fits its width can stay in one bin.
The refined charge counts component excess only at endpoints that
exceed their width. It is at most the original charge \(E\), and
the same bound \(M/32\) holds under the corresponding loss test.
[Single-bin case](OnlineReachabilityPreservers/IncidenceComponentPacking.lean#L296)
· [Charge comparison](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L346)
· [Shared deletion mask at overlong endpoints](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L367)
· [Indexed cleaning at the starting averages](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L460)
· [Distinct nonempty cleaning](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L476).

Local separator deletions can split marked components before packing.
Each induced component must fit the original full width if the endpoint already fits,
or one quarter of that width rounded down otherwise.
The union of the local deletions is an occupied mask with size at most their total.
If eighteen times that total is at most \(M\), the same \(M/32\) guarantee holds
within both budgets, at the starting averages and the original cutoff.
[Shared mask from local separators](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L147)
· [Cleaning from a supplied occupied mask](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L405)
· [Indexed separator cleaning](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L560)
· [Distinct nonempty separator cleaning](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L579).

An occupied mask can also break a marked pair by deleting an incidence
anywhere on either of its two cycles. At each root still over its
original width after erasure, hit every edge-disjoint pair of total length at most \(2k\).
At cutoff five it suffices to hit the squares at those roots. For
simple admissible input and positive budgets at most its mass \(M\),
if eighteen times the mask size is at most \(M\), the cleaned system retains
at least \(M/32\) with both budgets, the original cutoff, and all four starting-average caps.
[Cycle-pair survival](OnlineReachabilityPreservers/MarkedCycleTransversal.lean#L53)
· [Cutoff-five square test](OnlineReachabilityPreservers/MarkedCycleTransversal.lean#L103)
· [Indexed cleaning from a cycle-pair mask](OnlineReachabilityPreservers/MarkedCycleTransversal.lean#L162)
· [Distinct nonempty cleaning from a cycle-pair mask](OnlineReachabilityPreservers/MarkedCycleTransversal.lean#L180).

For caps measured at the output averages, let \(K\) be the mass
after an occupied mask of size at most \(M/2\) is erased.
The mask must hit every original short cycle pair rooted at a retained
row longer than \(\lfloor2K/(49p)\rfloor\) and, in half mode, at a
retained vertex of degree above \(\lfloor2K/(49n)\rfloor\).
These thresholds are bounded by the splitting widths of every
rectangle used by the output-average proof. For simple admissible
input and positive budgets at most \(M\), the indexed output retains
at least \(M/392\). The distinct nonempty version starts with distinct
nonempty paths at cutoff \(k\ge2\) and retains at least \(M/7056\).
Both keep the budgets, the cutoff and all four output-average caps.
[Exact cycle-pair survival test](OnlineReachabilityPreservers/MarkedCycleTransversal.lean#L231)
· [Indexed output-average cleaning](OnlineReachabilityPreservers/MarkedCycleTransversalOutputAverage.lean#L21)
· [Distinct nonempty output-average cleaning](OnlineReachabilityPreservers/MarkedCycleTransversalOutputAverage.lean#L95).

On a quarter-sized rectangle of mass \(m\), use widths
\(\lfloor2m/n\rfloor\) and \(\lfloor2m/p\rfloor\). An endpoint can fit
in one bin or have marked components of size at most one quarter
of its width rounded down. Packing and peeling keep both budgets,
all four output-average caps, the original cutoff and at least \(m/12\).
For positive budgets at most \(M\) and supplied simple admissible rows
with retained mass \(M/2\le K\le M\), test every supported quarter-sized
rectangle of mass at least \(K/49\) in the dense case \(M>392\max(n,p)\).
The output keeps at least
\(M/1176\) indexed or \(M/21168\) for distinct nonempty inputs and
outputs at cutoffs \(k\ge2\), using sublists as the supplied rows
in the distinct nonempty version.
[Packing budget and peeling charge](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L13)
· [Quarter-rectangle cleaning](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L259)
· [Indexed retained-rectangle cleaning](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L347)
· [Distinct nonempty retained-rectangle cleaning](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L406).

The rectangle test follows from a test on the retained system of mass \(K\).
Use reference widths \(\lfloor2K/(49n)\rfloor\) and \(\lfloor2K/(49p)\rfloor\).
Each retained endpoint must fit its reference width or have marked
components no larger than its rounded-down quarter width. Restriction
and relabeling preserve these bounds, and eligible rectangles have
splitting widths at least the reference widths. This supplies the
same indexed and distinct nonempty output-average guarantees.
[Original retained component test](OnlineReachabilityPreservers/MarkedComponentRetainedOutput.lean#L48)
· [Transport to the rectangle](OnlineReachabilityPreservers/MarkedComponentRetainedOutput.lean#L127)
· [Indexed original-label cleaning](OnlineReachabilityPreservers/MarkedComponentRetainedOutput.lean#L138)
· [Distinct nonempty original-label cleaning](OnlineReachabilityPreservers/MarkedComponentRetainedOutput.lean#L154).

Exact rounded quarter budgets give a rectangle of mass at least
\(t=\lceil K\lfloor n/4\rfloor\lfloor p/4\rfloor/(np)\rceil\).
When \(M>392\max(n,p)\), test the retained endpoints at widths
\(\lfloor2t/n\rfloor\) and \(\lfloor2t/p\rfloor\), using the same
one-bin or quarter-component condition. For positive budgets at most
\(M\), simple admissible rows and retained mass between \(M/2\) and
\(M\), the indexed output retains at least \(M/396\). The distinct
nonempty version retains \(M/7128\) from distinct nonempty input
after a repair by same-index sublists, at cutoff \(k\ge2\).
Both budgets, the cutoff and all four output-average caps are retained.
[Exact rectangle mass](OnlineReachabilityPreservers/MarkedComponentExactQuarterOutput.lean#L11)
· [Original-label test at exact fractions](OnlineReachabilityPreservers/MarkedComponentExactQuarterOutput.lean#L107)
· [Indexed exact-quarter cleaning](OnlineReachabilityPreservers/MarkedComponentExactQuarterOutput.lean#L180)
· [Distinct nonempty exact-quarter cleaning](OnlineReachabilityPreservers/MarkedComponentExactQuarterOutput.lean#L215).

For full bridges, ordinary degree copying preserves the cutoff, and
the component test is needed only on retained rows. The degree charge
is at most \(3m/8\) and the packed row charge at most \(11m/24\).
The quarter rectangle keeps at least \(m/6\) when \(2n\le m\),
which holds in the dense case \(M>392\max(n,p)\). There the
retained rows are tested at \(\lfloor2t/p\rfloor\).
With simple full-free rows of mass between \(M/2\) and \(M\), the
dense indexed witness retains at least \(M/198\). For positive
budgets at most \(M\), including the low-mass branch gives \(M/392\)
indexed and \(M/7056\) for distinct nonempty original input and output
with a same-index sublist repair at cutoff \(k\ge2\). The cutoff,
both budgets and all four output-average caps are preserved.
[Full row-component rectangle](OnlineReachabilityPreservers/FullMarkedExactQuarterOutput.lean#L165)
· [Dense full exact-quarter cleaning](OnlineReachabilityPreservers/FullMarkedExactQuarterOutput.lean#L195)
· [Indexed full retained-row cleaning](OnlineReachabilityPreservers/FullMarkedExactQuarterOutput.lean#L235)
· [Distinct nonempty full retained-row cleaning](OnlineReachabilityPreservers/FullMarkedExactQuarterOutput.lean#L254).

Take a quarter rectangle of simple full-free paths with mass
\(m\ge2n\) and positive budgets \(n,p\). After ordinary degree copying,
a same-index sublist repair leaves mass \(K\ge m-E\). Each repaired
row must fit the width \(L=\lfloor2m/p\rfloor\) or have marked
components of size at most \(\lfloor L/4\rfloor\).
The degree peel costs at most \(3m/8\) and the row peel at most
\(m/8+K/3\). The result has mass \(X\) with \(m\le6X+4E\), obeys both
original budgets and all four caps at its own averages, and preserves
full exclusion at the supplied cutoff. If one fitting rectangle also
satisfies \(M\le33m\), a copied-row component charge at most \(m/8\)
gives \(X\ge M/396\). In the dense branch, exact quarter selection
supplies the mass condition when the retained input carries at least
\(M/2\). Bounding the charge on every fitting rectangle meeting this
mass condition suffices. The indexed theorem uses the existing
low-mass witness for \(M\le392\max(n,p)\). The distinct nonempty version
gives \(M/7128\) with a same-index sublist of the original input and
\(k\ge2\).
[Peeling charge](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L175)
· [Additive quarter bound](OnlineReachabilityPreservers/FullMarkedExactQuarterOutput.lean#L121)
· [Copied row-component charge](OnlineReachabilityPreservers/FullMarkedQuarterCharge.lean#L19)
· [Exact quarter selection](OnlineReachabilityPreservers/FullMarkedQuarterCharge.lean#L87)
· [Indexed output-average cleaning](OnlineReachabilityPreservers/FullMarkedQuarterCharge.lean#L105)
· [Distinct nonempty output-average cleaning](OnlineReachabilityPreservers/FullMarkedQuarterCharge.lean#L124).

The copied-row charge can be large even for a dense, regular
quarter rectangle that already satisfies all four output-average caps.
Take reverse-order pairs on regular high-girth supports with even
width \(w\ge8\). At cutoff \(k\ge4\) the family is full-free, each
row has length \(w\), and each vertex has degree \(2w\). With budgets
\(4n,8n\), copying at degree width \(w\) preserves the equal supports
of the two rows in each pair. Two edge-disjoint squares then link every
pair of occupied vertices in each copied row. At row width
\(\lfloor w/2\rfloor\), the summed charge is at least \(7m/8\) for
rectangle mass \(m\). The example concerns the charge of this fixed
rectangle.
[Complete marked graph for overlapping rows](OnlineReachabilityPreservers/FullMarkedQuarterChargeAudit.lean#L62)
· [Adjacent pairs after copying](OnlineReachabilityPreservers/FullMarkedQuarterChargeAudit.lean#L200)
· [Regular full-free example](OnlineReachabilityPreservers/FullMarkedQuarterChargeAudit.lean#L394).

Full exclusion is preserved under injective reindexing of the rows.
A permutation can therefore be chosen before degree copying, with
the original mass, budgets, and cutoff unchanged. For a simple full-free
quarter with positive budgets and \(m\ge2n\), the additive bound
\(m\le6X+4E\) holds with the charge \(E\) measured in the chosen order.
A charge of at most \(M/18\) at the original widths after reordering
gives a frozen witness of mass at least \(M/32\) for simple full-free
input with \(M\) at least both positive budgets. For output-average
cleaning, a dense family only needs one permutation with a fitting
quarter of small charge. The indexed bound is \(M/396\) and the
distinct nonempty bound at \(k\ge2\) is \(M/7128\) with a supplied
same-index sublist. The low-mass witness remains part of both
output-average theorems.
[Full exclusion under reindexing](OnlineReachabilityPreservers/FullMarkedRowOrder.lean#L14)
· [Quarter bound in a prescribed order](OnlineReachabilityPreservers/FullMarkedRowOrder.lean#L23)
· [Frozen caps in a prescribed order](OnlineReachabilityPreservers/FullMarkedRowOrder.lean#L42)
· [Indexed cleaning with a chosen order](OnlineReachabilityPreservers/FullMarkedRowOrder.lean#L66)
· [Distinct nonempty cleaning with a chosen order](OnlineReachabilityPreservers/FullMarkedRowOrder.lean#L89).

For the regular reverse-pair example, one order has copied-row
charge at least \(7m/8\) and another has zero. Place all first rows of
the pairs before all second rows. Each vertex has \(w\) occurrences in
each group, so copying at degree width \(w\) gives the groups separate
copies. Each group's occupied incidences then project injectively
to the original high-girth supports, which exclude short cycle pairs.
The grouped order has no marked row edges and hence zero charge at
row width \(\lfloor w/2\rfloor\). This is a change of order on the same
rectangle with the same rows, lengths, and budgets. The quarter bound
then gives a witness of mass at least \(m/6\) with output-average caps.
[Degree-copy tags of grouped rows](OnlineReachabilityPreservers/FullMarkedGroupedRowOrder.lean#L97)
· [No short pairs after grouping](OnlineReachabilityPreservers/FullMarkedGroupedRowOrder.lean#L172)
· [Both charges on the same family](OnlineReachabilityPreservers/FullMarkedGroupedRowOrder.lean#L225).

Other fitting quarter rectangles have large copied-row charge in
every order. If the vertices of one row already fit the degree width,
copying leaves each of them in block zero. A containing partner row
then still shares the whole copied support. Put reverse pairs of
width \(w\) on regular high-girth supports and add a disjoint regular
component of width \(6w\). The rectangle has \(2N\) labels, \(3N\)
rows and mass \(m=8Nw\). At budgets \(8N,24N\), the degree width is
\(2w\) and row width \(\lfloor2w/3\rfloor\). For \(w,k\ge4\), the
family is full-free through \(k\) and already satisfies all four
output-average caps. Its copied-row charge is at least \(5m/24\)
after every row permutation. This controls the charge of the
specified rectangle.
[Containment after degree copying](OnlineReachabilityPreservers/FullMarkedLowDegreePairAudit.lean#L14)
· [Lower bound in every order](OnlineReachabilityPreservers/FullMarkedLowDegreePairAudit.lean#L82)
· [Full-free rectangle with large charge in every order](OnlineReachabilityPreservers/FullMarkedLowDegreePairAudit.lean#L128).

A simple family excluding half bridges of size two has at most two
rows on any support of size at least two. Choose one row on each
such support and keep every short row. All original supports remain
represented and the retained mass is at least half. If unequal
original supports meet in at most one label, the retained rows have
unique intersections. Their incidence graph has no square, so its
cycles have length at least six and there is no short cycle pair
through cutoff five. The sublists preserve the original half-bridge
cutoff, which may be larger.
[Multiplicity of long supports](OnlineReachabilityPreservers/SameSupportRowSelection.lean#L13)
· [Retention with one long row per support](OnlineReachabilityPreservers/SameSupportRowSelection.lean#L48)
· [No square from unique intersections](OnlineReachabilityPreservers/SameSupportRowSelection.lean#L165)
· [Half-mass selection with no short pairs through five](OnlineReachabilityPreservers/SameSupportRowSelection.lean#L244).

First give each quarter vertex up to two colors without erasing
incidences. This separates reverse intersections when the full cutoff
is at least three. For positive budgets \(n,p\) and positive mass \(m\),
degree blocks of width \(\lceil 2m/n\rceil\) still fit the original
vertex budget. The additive quarter bound at input mass \(m\) and
output mass \(X\) is \(m\le24X+16E+3n\), where \(E\) is the marked-row
charge after both vertex splits at length width \(\lfloor2m/p\rfloor\).
The output preserves the full cutoff and satisfies both original
count budgets and all four output-average caps. The copied graph has
no short cycle pairs through five for input cutoff at least three.
The charge is therefore zero at cutoffs three through five when the
length width is at least four. At any cutoff, \(12n\le m\) and
\(128E\le3m\) suffice to retain \(m/64\). For the whole input,
when \(M>396\max(n,p)\), a quarter of mass at least \(M/33\) with
the same charge bound gives a witness of mass at least \(M/2112\).
At lower reference mass an elementary witness gives that bound.
[Copied vertex budget](OnlineReachabilityPreservers/FullSeparatedQuarterOutput.lean#L14)
· [Additive loss after both splits](OnlineReachabilityPreservers/FullSeparatedQuarterOutput.lean#L63)
· [No short pairs through five](OnlineReachabilityPreservers/FullSeparatedQuarterOutput.lean#L125)
· [Zero charge at short cutoffs](OnlineReachabilityPreservers/FullSeparatedQuarterOutput.lean#L137)
· [Small-charge quarter cleaner](OnlineReachabilityPreservers/FullSeparatedQuarterOutput.lean#L147)
· [Indexed whole-input cleaner](OnlineReachabilityPreservers/FullSeparatedQuarterOutput.lean#L165).

For full bridges, a separate ranking of the vertices for each row
can justify both ordinary width splits at every cutoff. That ranking
strictly increases along its own row and never increases along another
row. Such rankings exist exactly when no forward comparison of a row
has a matching walk using only other rows, including walks that revisit
a row. After consecutive splitting, a comparison within another piece
of the river's parent cannot cross the threshold set by the river's
starting vertex. Under this hypothesis the indexed cleaners keep
at least one thirty-second of the mass at the original averages
for cutoffs of at least two, and one 392nd at the output averages
at any cutoff. Both require simple input rows, positive budgets,
and mass at least both budgets. The family with independently chosen private returns
has these ranks even when the graph of protected pairs on its
distinguished row is arbitrary. The existing splitting counterexample
has a forward walk that uses one other row twice, so full-bridge
exclusion alone does not supply this certificate.
[Ranking characterization](OnlineReachabilityPreservers/FullRowRankSplitting.lean#L23)
· [Both width splits](OnlineReachabilityPreservers/FullRowRankSplitting.lean#L165)
· [Original averages](OnlineReachabilityPreservers/FullRowRankSplitting.lean#L188)
· [Output averages](OnlineReachabilityPreservers/FullRowRankSplitting.lean#L202)
· [Ranks for private returns](OnlineReachabilityPreservers/FullSevenArbitraryReturns.lean#L87)
· [Limit of the rank condition](OnlineReachabilityPreservers/FullRowRankSplitting.lean#L223).

For simple inputs there is an exact finite-cutoff test for preserving
full exclusion under every consecutive partition of the rows. A
forward comparison on one row must have no comparison walk of at
most \(k-1\) steps that avoids that row. Other rows may be reused.
A bridge after a split gives such a walk between consecutive visits
to the river's original row that cross its starting position.
Conversely, on a shortest competing walk a repeated row is used in
strictly descending disjoint intervals. Keep those intervals as
pieces and keep the compared endpoints on their common river.
Any remaining incidences can be kept in singleton pieces.
The ordinary width split is among the covered partitions, and
ordinary vertex copying preserves the walk test by projection.
This criterion concerns safety of all consecutive partitions.
A bridge uses at most the cutoff number of pieces. A covering partition
can require additional singletons. The criterion allows arbitrary
widths and no prescribed total piece budget.
[Walk recovered from a bridge](OnlineReachabilityPreservers/FullContiguousSplitWalks.lean#L267)
· [Bridge recovered from a shortest walk](OnlineReachabilityPreservers/FullContiguousSplitWalks.lean#L278)
· [All partitions preserving the incidences](OnlineReachabilityPreservers/FullContiguousSplitWalks.lean#L394)
· [Both ordinary width splits](OnlineReachabilityPreservers/FullContiguousSplitWalks.lean#L505).

When distinct rows meet at most once, a repeated row in a shortest
competing walk needs at least two intervening comparisons and a
total of at least two comparisons before its first or after its
second selected appearance. With fewer extensions the input would
already contain a full bridge of size three or violate unique
intersections. For input already full-free at cutoff \(k\), the walk
test is automatic when \(k\le6\). For input already full-seven-free,
the test excludes exactly six-step walks with a repeat at positions \((0,3),(1,4),(2,5)\).
Two such repeats in a shortest walk can only use the two outer pairs.
The finite two-repeat example excludes full bridges at every size
and has unique intersections. Its common length-two split creates
a full bridge of size seven.
[Minimum gaps and extensions](OnlineReachabilityPreservers/FullContiguousWalkNormalForms.lean#L46)
· [Automatic test through six](OnlineReachabilityPreservers/FullContiguousWalkNormalForms.lean#L146)
· [Exact test at seven](OnlineReachabilityPreservers/FullContiguousWalkNormalForms.lean#L171)
· [Two repeated rows](OnlineReachabilityPreservers/FullContiguousWalkNormalForms.lean#L204)
· [Failure of the common length-two split](OnlineReachabilityPreservers/FullContiguousWalkNormalForms.lean#L272).

For a prescribed consecutive partition of simple full-seven-free
rows with unique intersections, any new bridge through cutoff seven
has size seven. Its whole chain avoids the original river row. The
partition is safe exactly when no six-step competing walk with a
repeat at one of the three positions keeps its six comparisons on
distinct pieces and its river comparison on a single piece.
The same criterion applies after arbitrary incidence deletions within
the pieces. A deletion mask works exactly when each candidate before
erasure loses an endpoint incidence of the river or one of its six arcs.
[The whole chain avoids its original river](OnlineReachabilityPreservers/FullSevenRetainedWalk.lean#L14)
· [Exact test after deleting from the pieces](OnlineReachabilityPreservers/FullSevenRetainedWalk.lean#L64)
· [Exact incidence-mask test](OnlineReachabilityPreservers/FullSevenRetainedWalk.lean#L180).

The exact six-step mask test also gives cleaning at the original
averages under a cut and deletion budget. For simple full-seven-free
rows with unique intersections, choose consecutive cuts in the
original row orders. If the cut count is at most \(16p/31\), each
piece has length at most \(4M/p\), and a mask hitting the retained
repeats costs at most \(M/5\) actual incidences, the cleaner
retains at least \(M/104\) with both original count budgets and
all four original-average caps. Positive budgets and \(M\ge n,p\)
suffice in the indexed version. The distinct nonempty version takes
distinct nonempty input, which supplies \(M\ge p\).
[Consecutive cut certificate](OnlineReachabilityPreservers/FullSevenContiguousRepair.lean#L67)
· [Indexed cleaning with a supplied mask](OnlineReachabilityPreservers/FullSevenContiguousRepair.lean#L85)
· [Distinct nonempty cleaning](OnlineReachabilityPreservers/FullSevenContiguousRepair.lean#L122).

A sufficient test records only the four endpoint incidences
of each repeated row in an actual six-step obstruction. The four
incidences are on two distinct pieces of one original row. Hitting
every such set breaks every obstruction. The union of a maximum
pairwise disjoint packing of the sets hits them all and costs four
incidences per packed set. Packing bounds for individual original
rows add. Under the same indexed input, cut, and width assumptions,
if every disjoint packing has size at most \(M/20\), this gives the required mask of
cost at most \(M/5\) and the indexed frozen \(M/104\) witness.
[One original row per set](OnlineReachabilityPreservers/FullSevenRepeatPacking.lean#L54)
· [Four distinct endpoint incidences](OnlineReachabilityPreservers/FullSevenRepeatPacking.lean#L71)
· [Mask from a packing bound](OnlineReachabilityPreservers/FullSevenRepeatPacking.lean#L117)
· [Adding bounds by original row](OnlineReachabilityPreservers/FullSevenRepeatPacking.lean#L136)
· [Frozen cleaning under the packing bound](OnlineReachabilityPreservers/FullSevenRepeatPacking.lean#L174).

A count on the original rows can supply the cutoff-seven repair
budget before the cuts are chosen. Let \(Q\) count distinct ordered
pairs of original rows supporting comparisons on the same directed
triangle of three distinct rows. The two intervening comparisons in
a realized repeat give two distinct such pairs and two endpoint
incidences of the repeated row. In a disjoint packing of these
two-incidence sets, a pair of rows cannot be charged twice. The union
of a maximum packing therefore gives a successful mask of cost at most
\(Q\). When \(5Q\le M\), ordinary consecutive cuts at width
\(\lfloor4M/p\rfloor\) supply the path-count and length budgets.
This gives the frozen \(M/104\) result for simple inputs that already
exclude full bridges through seven, have unique intersections, and
have mass at least both positive budgets. The literal version takes
distinct nonempty input paths.
[Both contacts on a cyclic triangle](OnlineReachabilityPreservers/FullSevenRepeatContacts.lean#L162)
· [Mask cost at most the row-pair count](OnlineReachabilityPreservers/FullSevenRepeatContacts.lean#L334)
· [Indexed cleaning with ordinary cuts](OnlineReachabilityPreservers/FullSevenRepeatContacts.lean#L403)
· [Distinct nonempty cleaning](OnlineReachabilityPreservers/FullSevenRepeatContacts.lean#L430).

Consecutive cuts can also be shifted independently on each long
row. Rows of length at most \(L\) stay together, and pieces on longer
rows still have length at most \(L\). For \(p>0\), \(8p\le M\), and
\(L=\lfloor4M/p\rfloor\), every choice of offsets uses at most \(16p/31\)
cuts. On a long row, an interval of rank span \(b-a\) crosses a block
boundary for at most \(\min(L,b-a)\) offsets. For a fixed finite
family of labelled intervals, there are offsets with total crossing
count at most the sum of these truncated spans divided by \(L\).
[Piece widths with shifted cuts](OnlineReachabilityPreservers/FullSevenShiftedRankCuts.lean#L146)
· [Cut count under frozen widths](OnlineReachabilityPreservers/FullSevenShiftedRankCuts.lean#L188)
· [Crossings of one interval](OnlineReachabilityPreservers/FullSevenShiftedRankCuts.lean#L210)
· [Independent offsets by row](OnlineReachabilityPreservers/FullSevenShiftedRankCuts.lean#L423).

For specified pieces the mask only needs to count ordered cyclic row
pairs that admit a closing comparison with endpoints in different
pieces of the first row. Each realized repeat has two such contacts. For each pair
whose first row is longer than \(L\), take the rank span containing all
its possible closing comparisons and charge its length truncated at
\(L\). Let \(C\) be the sum of these charges. With
\(L=\lfloor4M/p\rfloor\), there are choices of row offsets for which
\(L\) times the number of exposed pairs is at most \(C\).
Take simple, unique-intersection inputs excluding full bridges through
seven, with positive budgets \(n,p\) and \(M\ge n,p\). If \(5C\le LM\)
whenever \(M>8\max(n,p)\), there is a frozen \(M/104\) witness. The
result includes the elementary low-mass case and a distinct nonempty
version for literal input paths.
[Contacts exposed by the pieces](OnlineReachabilityPreservers/FullSevenRepeatContacts.lean#L79)
· [Deletion bound using exposed pairs](OnlineReachabilityPreservers/FullSevenRepeatContacts.lean#L353)
· [Shift selection by span](OnlineReachabilityPreservers/FullSevenExposedTriangleSpans.lean#L147)
· [Indexed frozen regularization](OnlineReachabilityPreservers/FullSevenExposedTriangleSpans.lean#L207)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenExposedTriangleSpans.lean#L234).

For an ordered cyclic pair, unique intersections give one shared
label, which is an endpoint of every closing comparison for that
pair. Thus on long rows the containing span crosses a shifted cut
exactly when some closing comparison crosses one. One short rank
interval per row can also protect every span it contains. Let
\(L=\lfloor4M/p\rfloor\) and suppose each chosen interval has span
less than \(L\). In the dense range \(M>8\max(n,p)\), all spans on
long rows must fit their intervals except for at most \(M/5\) ordered
pairs. Offsets can expose only those exceptional pairs. For simple,
unique-intersection inputs excluding full bridges through seven, this
gives the same frozen \(M/104\) guarantee with positive budgets
\(n,p\) and \(M\ge n,p\), including an elementary low-mass case
and a distinct nonempty version for literal inputs.
[The shared label is a closing endpoint](OnlineReachabilityPreservers/FullSevenExactExposedSpans.lean#L14)
· [Exact exposure test](OnlineReachabilityPreservers/FullSevenExactExposedSpans.lean#L110)
· [Offsets protecting short intervals](OnlineReachabilityPreservers/FullSevenExactExposedSpans.lean#L136)
· [Indexed frozen regularization](OnlineReachabilityPreservers/FullSevenExactExposedSpans.lean#L177)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenExactExposedSpans.lean#L202).

The preceding cutoff-seven budgets are sufficient conditions. A dense
family of two-hub templates embedded into regular high-girth supports
has \(n=N\), \(p=502N\), \(M=4502N\), and \(L=35\). Its paths are
distinct, simple, and nonempty, have unique intersections, and exclude
full bridges through seven. The local template excludes full bridges
at all cutoffs. Each support contributes at least 932 distinct ordered
hub-satellite pairs whose closing span is at least 35. Consequently
the total span charge is at least \(32620N\), and every choice of
shifted cuts at width 35 exposes at least \(932N\) pairs. Both lower
bounds exceed the respective sufficient budgets. This example concerns
the two numerical tests for repair. The general regularization
conclusion remains open.
[Local template](OnlineReachabilityPreservers/FullSevenTriangleFanSpanAudit.lean#L33)
· [Local full bridge exclusion](OnlineReachabilityPreservers/FullSevenTriangleFanSpanAudit.lean#L193)
· [Local cyclic comparisons](OnlineReachabilityPreservers/FullSevenTriangleFanSpanAudit.lean#L326)
· [Dense counterexample to both budgets](OnlineReachabilityPreservers/FullSevenTriangleFanSpanAudit.lean#L897).

A different repair counts original incidences shared by several
triangles. A split cyclic triangle uses three distinct original
rows. Its closing comparison spans two pieces, and the other two
comparisons each stay in one piece. Deleting one of its six original
endpoint incidences destroys that triangle. A cover of all such
triangles hits every retained six-step repeat through cutoff seven.
The lifted mask charges an original incidence at most once because
pieces of a row are disjoint. Assume simple, unique-intersection
inputs excluding full bridges through seven, positive budgets
\(n,p\), \(M\ge n,p\), at most \(16p/31\) cuts, and piece lengths
at most \(\lfloor4M/p\rfloor\). A cover of at most \(M/5\) incidences
gives the indexed frozen \(M/104\) bound. Distinct nonempty inputs
also give a distinct nonempty output at the same bound.
[Split cyclic triangle](OnlineReachabilityPreservers/FullSevenSplitTriangleCover.lean#L16)
· [Incidence charge after splitting](OnlineReachabilityPreservers/FullSevenSplitTriangleCover.lean#L108)
· [Cover hits each six-step obstruction](OnlineReachabilityPreservers/FullSevenSplitTriangleCover.lean#L232)
· [Indexed frozen regularization](OnlineReachabilityPreservers/FullSevenSplitTriangleCover.lean#L247)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenSplitTriangleCover.lean#L282).

On the dense family with \(N\) supports above, the same mask of
\(N\) original incidences works for every width-35 shift, even though
both numerical pair budgets fail. Each local directed triangle uses
both hubs and their shared label. Erasing that label's incidence on
the first hub removes every local triangle. The high-girth supports
keep triangles within a single support, so the global mask removes
every directed triangle from the original rows. In any consecutive
partition, a surviving split triangle would project to a surviving
original triangle. Consequently the lifted mask hits every retained
six-step obstruction at every shift.
[Local erasure](OnlineReachabilityPreservers/FullSevenTriangleFanSpanAudit.lean#L742)
· [From original erasure to a split-triangle cover](OnlineReachabilityPreservers/FullSevenSplitTriangleCover.lean#L68)
· [The same budget-sized mask works at every shift](OnlineReachabilityPreservers/FullSevenTriangleFanSpanAudit.lean#L842).

An initial original-incidence mask can also leave some split
triangles for a second repair. Count only ordered pairs formed by the
parent of a surviving split comparison and the parent of either of its
two surviving legs. Each surviving split triangle supplies a two-cell
set from the endpoints of its split comparison. A maximum disjoint
packing of these sets uses two distinct ordered pairs per packed
set. Its union therefore covers the remaining split triangles with
at most one additional original-incidence deletion per counted pair.
Take simple input rows with unique intersections and full-bridge
exclusion through seven, with mass \(M\) at least both positive
starting budgets and consecutive cuts meeting the width and cut-count
bounds. If five times the initial mask size plus five times the
residual pair count is at most \(M\), this gives the frozen \(M/104\)
result. The literal version takes and returns distinct nonempty paths.
[Surviving ordered row pairs](OnlineReachabilityPreservers/FullSevenResidualTrianglePairs.lean#L28)
· [Monotonicity under deleting incidences](OnlineReachabilityPreservers/FullSevenResidualTrianglePairs.lean#L38)
· [Combined incidence and pair cover](OnlineReachabilityPreservers/FullSevenResidualTrianglePairs.lean#L127)
· [Indexed frozen regularization](OnlineReachabilityPreservers/FullSevenResidualTrianglePairs.lean#L178)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenResidualTrianglePairs.lean#L205).

The cuts can also be chosen after fixing the initial mask. A split
triangle surviving the mask projects to a directed triangle in the
erased original rows. For each ordered row pair in those triangles
whose first row was longer than \(L\), take the rank span over all
its original closing comparisons, truncated at \(L\). A closing
comparison can contribute to this span even if the mask removes it.
Write \(C\) for the sum. There is a choice of shifts with at most
\(C/L\) residual split-triangle
pairs. The charge is zero if the mask eliminates all original
directed triangles. For simple, unique-intersection input excluding
full bridges through seven, take positive original budgets \(n,p\)
with \(M\ge n,p\) and \(L=\lfloor4M/p\rfloor\). If
\(5(L|D|+C)\le LM\) when \(M>8\max(n,p)\), where \(D\) is the
initial mask, the chosen widths and cut budget give a frozen
\(M/104\) witness. The low-mass branch needs no span test, and the
literal version takes and returns distinct nonempty paths.
[Project surviving split triangles](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L62)
· [Zero charge after triangle erasure](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L93)
· [Choose shifts by the surviving spans](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L175)
· [Indexed frozen regularization](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L190)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L232).

The final trim can use the actual cut count. If \(C\) cuts give
\(p+C\) pieces, and deletion leaves mass \(K\), keeping the heaviest
\(p\) pieces pays the row-trimming charge with at least
\(pK/(p+C)\) mass. For simple original rows with positive budgets
\(n,p\), \(8n\le M\), and \(p\le M\), assume \(31C\le8p\) and
pieces of length at most \(\lfloor4M/p\rfloor\). If the repaired
pieces are full-bridge-free at the requested cutoff, deleting up to a
third of the original mass still gives the frozen \(M/104\) witness.
For ordinary original-width cuts at cutoff seven, the exact
six-step mask supplies this repair for simple inputs with unique
intersections and full-bridge exclusion through seven, positive
original budgets \(n,p\), and \(M\ge n,p\). In the dense case
\(M>8\max(n,p)\), the mask must cost at most \(M/3\) occupied
incidences. In the low-mass case the elementary witness applies.
The literal version takes and returns distinct nonempty paths.
[Exact tradeoff between cut count and surviving mass](OnlineReachabilityPreservers/SynchronizedFullReturnErasure.lean#L24)
· [One-third deletion budget](OnlineReachabilityPreservers/SynchronizedFullReturnErasure.lean#L80)
· [Exact ordinary-cut mask](OnlineReachabilityPreservers/FullSevenContiguousRepair.lean#L149)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenContiguousRepair.lean#L195).

Each eligible internal boundary is cut at exactly one of the
\(L\) offsets. Averaging therefore controls cuts and crossings
together. After an initial mask \(D\), give cuts weight \(62M\)
and the ordered pairs in surviving split triangles weight \(117p\).
The chosen original-rank shifts pay for both the extra pieces and
the repair. Let \(S\) be the truncated span sum over surviving
triangle pairs, still using their original envelopes. At positive
budgets \(n,p\) and mass \(M\ge n,p\), take simple rows with unique
intersections and full-bridge exclusion through seven. If
\(3(L|D|+S)\le LM\) in the dense case \(M>8\max(n,p)\), with
\(L=\lfloor4M/p\rfloor\), the weighted selection gives a frozen
\(M/104\) witness. The one-third test uses the averaged span charge.
The actual deletion cost and chosen cut count satisfy a joint
budget. The low-mass case uses the elementary witness, and the
literal version takes and returns distinct nonempty paths.
[One phase per eligible boundary](OnlineReachabilityPreservers/FullSevenShiftedRankCuts.lean#L243)
· [Average cuts and crossings together](OnlineReachabilityPreservers/FullSevenShiftedRankCuts.lean#L358)
· [Weighted shifted repair budget](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L139)
· [Use the actual cut and pair counts](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L351)
· [Indexed one-third span budget](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L408)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L451).

The surviving pairs can also use only the closing endpoints of
triangles that remain after the initial mask. Positions are still
measured in the original rows, where the shifted cuts are placed.
For simple original rows, each surviving endpoint span is at most
the previous span of that pair. The same one-third test and joint
budget therefore also give the frozen \(M/104\) guarantee with this
smaller charge, under the same input and count assumptions.
[Project the surviving closing comparisons](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L45)
· [Charge surviving endpoints in original ranks](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L541)
· [Compare with the original envelopes](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L580)
· [Choose shifts with the tighter charge](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L670)
· [Indexed one-third endpoint span budget](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L742)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L765).

At shifted width \(L\), each of a split triangle’s two comparisons
outside its closing row lies within a single piece. Its endpoints therefore
differ by less than the width \(L\) in the original row, even after
incidence erasure. Restricting the surviving endpoint envelopes to
triangles meeting both width bounds can only lower their charge.
With this narrower charge, the same one-third span test gives a
frozen \(M/104\) witness under the same input and count assumptions.
[Original rank gap in a single piece](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L788)
· [Project both comparisons with their width bounds](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L846)
· [Charge only triangles with two feasible legs](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L881)
· [Compare with the surviving endpoint charge](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L887)
· [Select cuts with the smaller charge](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L916)
· [Indexed one-third width-feasible span budget](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L934)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenResidualTriangleSpans.lean#L956).

For each surviving directed triangle, distinguish its closing row
and count phases that cut its closing comparison while keeping each
of the other two comparisons whole in its own row. The rows are
distinct, so the count is the product of three phase-set sizes.
An overlong row has exactly \(\min(L,b-a)\) crossing phases for
original ranks \(a\le b\), and a short row is uncut. Each surviving
split triangle contributes at most two ordered row pairs. Let \(W\)
be the sum of these products over surviving directed triangles with
a distinguished closing row, and let \(D\) be the initial mask of
original incidences. In the dense case \(M>8\max(n,p)\), the test
\(3(L^3|D|+2W)\le L^3M\) pays for a frozen \(M/104\) witness under
the same input and count assumptions.
[Exact crossing phase count](OnlineReachabilityPreservers/FullSevenJointTrianglePhases.lean#L36)
· [Exact same-piece phase count](OnlineReachabilityPreservers/FullSevenJointTrianglePhases.lean#L71)
· [Count joint phase assignments](OnlineReachabilityPreservers/FullSevenJointTrianglePhases.lean#L80)
· [Weighted cut and triangle phase average](OnlineReachabilityPreservers/FullSevenJointTrianglePhases.lean#L361)
· [Indexed one-third joint phase budget](OnlineReachabilityPreservers/FullSevenJointTrianglePhases.lean#L485)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenJointTrianglePhases.lean#L506).

For an ordered row pair, consider surviving triangles whose closing
row is the first and whose other rows include the second. Both
non-closing comparisons must be able to fit in a piece at some
phase. The pair receives the smaller of two charges. One counts
the union of its closing phases and multiplies by \(L^2\). The
other sums the products of phase-set sizes over its triangles.
The sum \(P\) of these pair charges is at most each of the two
previous charges on the same \(L^3\) scale. In the dense case
\(M>8\max(n,p)\), the test \(3(L^3|D|+P)\le L^3M\) gives a frozen
\(M/104\) witness under the same input and count assumptions,
where \(D\) is the initial original-incidence mask.
[Closing phases for one ordered pair](OnlineReachabilityPreservers/FullSevenJointPairPhases.lean#L131)
· [Sum the caps over ordered pairs](OnlineReachabilityPreservers/FullSevenJointPairPhases.lean#L144)
· [Compare with the joint triangle sum](OnlineReachabilityPreservers/FullSevenJointPairPhases.lean#L150)
· [Compare with the width-feasible spans](OnlineReachabilityPreservers/FullSevenJointPairPhases.lean#L193)
· [Weighted cut and pair phase average](OnlineReachabilityPreservers/FullSevenJointPairPhases.lean#L229)
· [Indexed one-third pair phase budget](OnlineReachabilityPreservers/FullSevenJointPairPhases.lean#L277)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenJointPairPhases.lean#L297).

With unique intersections, each ordered pair with a surviving
triangle has one shared label. Group the pair charges by the
incidence of that label on the closing row. A group can pay its
remaining pair charges, or erase that occupied incidence for a
charge of \(L^3\). Erase the incidence when the group costs more.
The smaller charges sum to \(B\), and the added mask and its
remaining pair charge together cost at most \(B\) on top of the
initial mask \(D\). For \(M>8\max(n,p)\), the test
\(3(L^3|D|+B)\le L^3M\) therefore gives a frozen \(M/104\)
witness at the same cutoff, under the same input and count assumptions.
[Shared original closing-row contact](OnlineReachabilityPreservers/FullSevenContactPhaseRepair.lean#L54)
· [Charge at most one deletion per contact](OnlineReachabilityPreservers/FullSevenContactPhaseRepair.lean#L104)
· [Choose the extra occupied incidences](OnlineReachabilityPreservers/FullSevenContactPhaseRepair.lean#L131)
· [Compare with the per-pair phase charge](OnlineReachabilityPreservers/FullSevenContactPhaseRepair.lean#L193)
· [Indexed one-third contact budget](OnlineReachabilityPreservers/FullSevenContactPhaseRepair.lean#L200)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenContactPhaseRepair.lean#L219).

The repair can also wait until the shifted cuts are chosen. After
the initial original-incidence mask \(D\), collect the closing
contacts of the remaining split triangles. Erasing the collected
cells and \(D\) covers every split triangle. A contact is counted
once if any of its ordered pairs is active. Before choosing shifts,
cap its charge by the smaller of the sum of its eligible pair caps
and \(L^2\) times the number of phases in the union of those pairs’
closing-phase sets. The latter charge is at most \(L^3\), so the
sum \(A\) of the caps is at most the previous charge for deciding deletions in
advance. In the dense case \(M>8\max(n,p)\), the test
\(3(L^3|D|+A)\le L^3M\) gives the frozen \(M/104\) witness under
the same input and count assumptions.
[Actual closing contact cells](OnlineReachabilityPreservers/FullSevenRealizedContactPhases.lean#L59)
· [Cap the phase count for each contact](OnlineReachabilityPreservers/FullSevenRealizedContactPhases.lean#L145)
· [Compare with the advance deletion charge](OnlineReachabilityPreservers/FullSevenRealizedContactPhases.lean#L152)
· [Cover every split triangle](OnlineReachabilityPreservers/FullSevenRealizedContactPhases.lean#L225)
· [Choose shifted cuts and a contact cover](OnlineReachabilityPreservers/FullSevenRealizedContactPhases.lean#L316)
· [Indexed one-third realized-contact budget](OnlineReachabilityPreservers/FullSevenRealizedContactPhases.lean#L491)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenRealizedContactPhases.lean#L511).

For each surviving split triangle, erasing either endpoint of its
split closing comparison suffices. Before choosing shifts, fix the
earlier or later side separately for each closing row. The pair events use
only the other row meeting that endpoint. The charge of a closing
contact depends on the choice for its own row, so the earlier and
later charges can be minimized separately on each row. Let \(A\)
be the sum of those minima. It is at most the charge for collecting
contacts at both endpoints. With the initial original-incidence mask
\(D\), the dense case \(M>8\max(n,p)\) uses the sufficient condition
\(3(L^3|D|+A)\le L^3M\) for a frozen \(M/104\) witness at the same
cutoff and under the same input and count assumptions.
[Cover via either closing endpoint](OnlineReachabilityPreservers/FullSevenOrientedContactPhases.lean#L131)
· [Charge the cheaper side on each row](OnlineReachabilityPreservers/FullSevenOrientedContactPhases.lean#L194)
· [Realize the individual row choices](OnlineReachabilityPreservers/FullSevenOrientedContactPhases.lean#L214)
· [Compare with both-endpoint charges](OnlineReachabilityPreservers/FullSevenOrientedContactPhases.lean#L232)
· [Choose cuts and the resulting contact cover](OnlineReachabilityPreservers/FullSevenOrientedContactPhases.lean#L246)
· [Indexed one-third oriented contact budget](OnlineReachabilityPreservers/FullSevenOrientedContactPhases.lean#L281)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenOrientedContactPhases.lean#L301).

The earlier or later side of a closing row can depend on that row’s
shift. Fix one possible closing phase and charge the two other phases
only for surviving events that can occur at it. Group their charges
by closing contact, then choose the cheaper side for that row and
phase. Summing these minima over all rows and phases gives \(A\),
which is at most the charge obtained by fixing one side per row
before the shifts. For the initial original-incidence mask \(D\)
and the dense case \(M>8\max(n,p)\), the condition
\(3(L^3|D|+A)\le L^3M\) pays for a frozen \(M/104\) witness under
the same input and count assumptions.
[Fix one phase of an ordered pair](OnlineReachabilityPreservers/FullSevenPhaseDependentOrientation.lean#L52)
· [Bound a realized contact at a fixed phase](OnlineReachabilityPreservers/FullSevenPhaseDependentOrientation.lean#L226)
· [Charge the cheaper side at each phase](OnlineReachabilityPreservers/FullSevenPhaseDependentOrientation.lean#L286)
· [Compare with a side fixed before shifting](OnlineReachabilityPreservers/FullSevenPhaseDependentOrientation.lean#L291)
· [Choose shifts and the phase-dependent cover](OnlineReachabilityPreservers/FullSevenPhaseDependentOrientation.lean#L309)
· [Indexed one-third phase-dependent budget](OnlineReachabilityPreservers/FullSevenPhaseDependentOrientation.lean#L370)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenPhaseDependentOrientation.lean#L390).

After fixing a possible closing phase, choose a side separately
for each surviving directed triangle with a distinguished closing
row. The choices may differ between triangles on the same row.
Minimize the sum of the conditional contact charges over these
assignments and sum the minima over all rows and closing phases.
This sum \(A\) is at most the charge for assigning a common side
to all triangles on a row at a given phase. The selected endpoints
cover the surviving split triangles. Their union with the initial
original-incidence mask \(D\) covers every original split triangle.
The dense test
\(3(L^3|D|+A)\le L^3M\) for \(M>8\max(n,p)\) gives a frozen
\(M/104\) witness under the same input and count assumptions.
[Cover each triangle by its selected endpoint](OnlineReachabilityPreservers/FullSevenOrientedContactPhases.lean#L27)
· [Minimize each row and phase over endpoint assignments](OnlineReachabilityPreservers/FullSevenComparisonOrientation.lean#L21)
· [Compare with one side per row and phase](OnlineReachabilityPreservers/FullSevenComparisonOrientation.lean#L47)
· [Choose shifts and the endpoint cover](OnlineReachabilityPreservers/FullSevenComparisonOrientation.lean#L60)
· [Indexed one-third triangle endpoint budget](OnlineReachabilityPreservers/FullSevenComparisonOrientation.lean#L118)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenComparisonOrientation.lean#L138).

For each possible closing row and phase, take a set of labels meeting
one endpoint of each surviving triangle whose closing comparison crosses
that phase and whose two legs can fit at some phases. The conditional
charge is at most \(L^2\) times the size of this set. For \(M>8\max(n,p)\) and \(L=\lfloor4M/p\rfloor\),
the sum of the sizes across rows and phases can supply the orientation budget.
If that sum plus \(L|D|\) is at most \(LM/3\), the same
indexed frozen \(M/104\) guarantee follows. Partial sets can also
be charged at \(L^2\) per label plus the residual orientation charge.
For each row and phase, the residual uses the original ranks and width
and adds only the labels selected for that row and phase to its mask.
[Full endpoint cover](OnlineReachabilityPreservers/FullSevenPhaseEndpointCover.lean#L37)
· [Sum the phase bounds](OnlineReachabilityPreservers/FullSevenPhaseEndpointCover.lean#L85)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenPhaseEndpointCover.lean#L104)
· [Partial endpoint cover](OnlineReachabilityPreservers/FullSevenPhaseEndpointCover.lean#L178)
· [Sum the partial phase bounds](OnlineReachabilityPreservers/FullSevenPhaseEndpointCover.lean#L247).

A split triangle used by a six-step repeat must extend forward from
the earlier closing endpoint and backward from the later one, each in
its own piece. The shifted cut must leave the neighboring ranks on those
sides in the same pieces as their endpoints. For closing rank gap \(g\),
there are at most \(\min(L,g-2)\) eligible phases, with no eligible phase
for gaps one and two. Endpoint sets need only cover these eligible
triangles when both other comparisons can fit. In the dense range
\(M>8\max(n,p)\) at width \(L=\lfloor4M/p\rfloor\), if their total size
over rows and phases plus \(L|D|\) is at most \(LM/3\), the indexed
witness retains \(M/104\) with the same original budgets and caps.
[Both extensions are necessary for a repeat](OnlineReachabilityPreservers/FullSevenSplitTriangleCover.lean#L212)
· [Rank conditions for shifted pieces](OnlineReachabilityPreservers/FullSevenExtensionPhaseCovers.lean#L25)
· [Bound the eligible phases](OnlineReachabilityPreservers/FullSevenExtensionPhaseCovers.lean#L64)
· [Cover the extended split triangles](OnlineReachabilityPreservers/FullSevenExtensionPhaseCovers.lean#L195)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenExtensionPhaseCovers.lean#L211).

The initial mask can erase the extension vertices while leaving all six
incidences of the triangle itself. For each possible closing phase,
check that a surviving successor of the earlier endpoint and a
surviving predecessor of the later endpoint still fit in their pieces.
The test uses original rank positions and the same width. The cover
can omit phases lacking either extension. The same bound on the
total cover size plus \(L|D|\) yields the indexed frozen \(M/104\) theorem.
[An erased extension can already hit the repeat](OnlineReachabilityPreservers/FullSevenSplitTriangleCover.lean#L137)
· [Phases with both surviving extensions](OnlineReachabilityPreservers/FullSevenMaskedExtensionPhases.lean#L13)
· [Hit every six-step repeat](OnlineReachabilityPreservers/FullSevenMaskedExtensionPhases.lean#L64)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenMaskedExtensionPhases.lean#L87).

The closest surviving forward and backward extensions suffice to test
all masked closing phases. There must be a cut between their ranks
\(a\) and \(b\), with both extensions still in their respective endpoint
pieces. If either side has no surviving extension, the phase set is empty.
For ordered endpoints it is also empty when \(b\le a\). When the original comparison
spans at most one block width and \(a\le b\), the phase count on a row
that needs cutting is exactly \(b-a\).
[Exact phase set from the closest surviving ranks](OnlineReachabilityPreservers/FullSevenClosestExtensions.lean#L53)
· [No surviving extension on one side](OnlineReachabilityPreservers/FullSevenClosestExtensions.lean#L132)
· [Exact count for a short comparison](OnlineReachabilityPreservers/FullSevenClosestExtensions.lean#L147)
· [Overlapping extension spans](OnlineReachabilityPreservers/FullSevenClosestExtensions.lean#L207).

At each closing phase, choose an endpoint separately for each triangle
with both remaining extensions. Count the two other rows' phase choices
and charge each selected contact at most once when it is realized.
The minimized total \(A\) is bounded by the earlier orientation
charge and by \(L^2\) times the sum of cover sizes for the eligible closing
edges that survive the mask. In the dense range \(M>8\max(n,p)\) at
\(L=\lfloor4M/p\rfloor\), the test \(3(L^3|D|+A)\le L^3M\) gives an indexed
witness retaining at least \(M/104\) within the original budgets and
average caps. The distinct nonempty version also takes distinct
nonempty input rows.
[Average cuts and weighted endpoint contacts](OnlineReachabilityPreservers/FullSevenMaskedContactOrientation.lean#L171)
· [Compare with the unfiltered orientation charge](OnlineReachabilityPreservers/FullSevenMaskedContactOrientation.lean#L245)
· [Compare with complete endpoint covers](OnlineReachabilityPreservers/FullSevenMaskedContactOrientation.lean#L285)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenMaskedContactOrientation.lean#L318)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenMaskedContactOrientation.lean#L341).

For a chosen row pair \((i,j)\), each assigned triangle has a comparison
on row \(j\) that must fit in a shifted piece. At a fixed phase of the
closing row \(i\), take the union of the phases that fit those comparisons.
Its size times \(L\) is a second
upper bound for the pair charge. This can be smaller than the sum
of the individual triangle charges when they use overlapping phases.
Minimizing with this bound gives a charge \(A\) no larger than the
previous masked orientation charge. For \(M>8\max(n,p)\) at the
original width \(L=\lfloor4M/p\rfloor\), the same test
\(3(L^3|D|+A)\le L^3M\) yields an indexed witness retaining at least
\(M/104\) within the original budgets and caps. The distinct nonempty
version takes distinct nonempty input rows.
[Bound each pair by its shared leg](OnlineReachabilityPreservers/FullSevenMaskedSharedLegPhases.lean#L44)
· [Combine pairs meeting the same contact](OnlineReachabilityPreservers/FullSevenMaskedSharedLegPhases.lean#L91)
· [Compare with the earlier masked charge](OnlineReachabilityPreservers/FullSevenMaskedSharedLegPhases.lean#L180)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenMaskedSharedLegPhases.lean#L253)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenMaskedSharedLegPhases.lean#L276).

Fix phases on a closing row and a supporting row shared by the
candidate triangles. Group the remaining triangle events by their
third row. For each such row, avoiding all events requires its phase
to lie outside the union of the allowed phases in the group.
The number of avoiding assignments is the product of those complement
sizes. Subtract from the size of the fixed phase set and sum over the
shared supporting row's phases to count all activations at the closing
phase. Rounding up on the earlier charge scale gives a safe cap no
larger than the shared-leg bound for the same pair and patterns.
[Exact number of avoiding assignments](OnlineReachabilityPreservers/FullSevenExactSharedLegUnion.lean#L76)
· [Exact count at a fixed closing phase](OnlineReachabilityPreservers/FullSevenExactSharedLegUnion.lean#L174)
· [Round the count to a safe charge](OnlineReachabilityPreservers/FullSevenExactSharedLegUnion.lean#L218)
· [Compare with the earlier shared-leg bound](OnlineReachabilityPreservers/FullSevenExactSharedLegUnion.lean#L226).

Use the rounded exact activation count for each pair in the
mask-aware repair. The sum across pairs is still an upper bound on
their combined contact charge. Minimizing over endpoint choices at each
closing phase gives a total \(A\) no larger than the shared-leg bound.
The input rows are simple, have unique pairwise intersections, and
are full-seven-free, with positive vertex and row budgets \(n,p\).
For \(M>8\max(n,p)\) and width \(L=\lfloor4M/p\rfloor\), a supplied
original-incidence mask \(D\) satisfying \(3(L^3|D|+A)\le L^3M\)
gives a full-seven witness retaining at least
\(M/104\) within the original budgets and caps. The distinct nonempty
version takes distinct nonempty input rows.
[Use exact pair counts to bound a contact](OnlineReachabilityPreservers/FullSevenExactSharedLegContacts.lean#L36)
· [Compare the minimized charges](OnlineReachabilityPreservers/FullSevenExactSharedLegContacts.lean#L101)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenExactSharedLegContacts.lean#L107)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenExactSharedLegContacts.lean#L134).

Count the union of all eligible triangle events assigned to a contact
at a fixed closing-row phase. Put both supporting rows of each pattern
in the same group. The count is the size of the fixed-phase fiber
minus the product of the individual group avoidance counts.
Rounding up bounds the contact charge on its existing scale.
The new minimized charge is no larger than the sum-based charge.
For simple full-seven-free rows with unique pairwise intersections,
positive budgets \(n,p\), \(M>8\max(n,p)\), and \(L=\lfloor4M/p\rfloor\),
the supplied original-incidence mask \(D\) and new charge \(A\) give
a frozen \(M/104\) witness under \(3(L^3|D|+A)\le L^3M\).
[Exact group product](OnlineReachabilityPreservers/FullSevenExactContactUnion.lean#L152)
· [Bound the realized contact](OnlineReachabilityPreservers/FullSevenExactContactUnion.lean#L177)
· [Compare minimized charges](OnlineReachabilityPreservers/FullSevenExactContactUnion.lean#L219)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenExactContactUnion.lean#L224)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenExactContactUnion.lean#L251).

Fix one original-rank cut on a closing row and take any family of
surviving triangles crossing it. Assume simple original rows, unique
pairwise intersections, and full exclusion through five. Connect the
two supporting rows of each triangle. Every nonempty subset of these
edges has a supporting row
incident to just one edge. Within a supporting row, the corners
follow the order of the opposite contacts on the closing row. If
a corner has both an earlier and a later neighbor on its row, its
opposite supporting row is a leaf.
[Order on the first supporting row](OnlineReachabilityPreservers/FullSevenCutTriangleSupport.lean#L64)
· [Order on the second supporting row](OnlineReachabilityPreservers/FullSevenCutTriangleSupport.lean#L81)
· [Interior corner on the first row](OnlineReachabilityPreservers/FullSevenCutTriangleSupport.lean#L292)
· [Interior corner on the second row](OnlineReachabilityPreservers/FullSevenCutTriangleSupport.lean#L303)
· [Leaf in every nonempty subset](OnlineReachabilityPreservers/FullSevenCutTriangleSupport.lean#L487).

At a single original closing contact, assume simple original rows,
unique pairwise intersections, and full exclusion through three.
The supporting row at the contact is the center of a star, and the
supporting rows of distinct centers are disjoint. This remains true
when one center participates in both closing orientations.
Consequently the exact masked contact count factors by the supporting
centers, with one avoidance count for each independent group.
[Disjoint supports](OnlineReachabilityPreservers/FullSevenContactStars.lean#L61)
· [Project a masked pair](OnlineReachabilityPreservers/FullSevenContactStars.lean#L108)
· [Group by center](OnlineReachabilityPreservers/FullSevenContactStars.lean#L143)
· [Exact count by centers](OnlineReachabilityPreservers/FullSevenContactStars.lean#L179).

The fraction of phase assignments that activate a masked contact
is one minus the product of the individual pairs' avoidance fractions.
Each factor uses the exact count for its shared supporting row,
divided by the number of assignments at the fixed closing phase.
Inactive pairs contribute a factor of one. This formula uses
simplicity, unique pairwise intersections, and full exclusion through
three to separate the supports of different pairs.
[Grouped fractions](OnlineReachabilityPreservers/FullSevenContactProduct.lean#L39)
· [Exact pair product](OnlineReachabilityPreservers/FullSevenContactProduct.lean#L215)
· [Apply to masked patterns](OnlineReachabilityPreservers/FullSevenContactProduct.lean#L259).

For simple original rows with unique pairwise intersections and full
exclusion through five, every nonempty family of triangles on a fixed
closing row has fewer triangles than occupied supporting roles. Each
supporting row counts separately in the two roles. The bound applies
to families whose closing comparisons span different cuts.
At width \(L=\lfloor4M/p\rfloor\), count the occupied supporting roles
of triangles that survive the supplied original-incidence mask \(D\)
and close on a row of original length greater than \(L\). Charge
the role count minus one per such row, with zero charge if there
are no surviving triangles.
For full-seven-free input in the dense range \(M>8\max(n,p)\), if
the total charge plus \(|D|\) is at most \(M/3\), cleaning retains
at least \(M/104\) within both original budgets and all four
original-average caps. The literal version takes distinct nonempty rows.
[Role with one incident edge](OnlineReachabilityPreservers/FullSevenCutTriangleSupport.lean#L243)
· [Count occupied supporting roles](OnlineReachabilityPreservers/FullSevenCutTriangleSupport.lean#L507)
· [Support-role budget](OnlineReachabilityPreservers/FullSevenLongSupportBudget.lean#L20)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenLongSupportBudget.lean#L74)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenLongSupportBudget.lean#L116).

At each closing-row phase, keep only surviving triangles with both
closing extensions available. Each supporting comparison must fit
at some phase of its own row. The tagged support graph admits a
vertex cover of the same size as a matching. Mapping the selected
roles to closing labels gives a cover costing at most that matching size.
For a supplied original-incidence mask \(D\), let \(B\) be the sum
of these matching numbers across closing rows and phases at
\(L=\lfloor4M/p\rfloor\). Assume simple full-seven-free input with
unique pairwise intersections and positive budgets \(n,p\) at most \(M\).
In the dense range \(M>8\max(n,p)\), the test \(3(L|D|+B)\le LM\)
retains at least \(M/104\) within both original budgets and all four
original-average caps.
The distinct nonempty version takes distinct nonempty input rows.
[Tagged cover and matching](OnlineReachabilityPreservers/FullSevenRoleMatchingBudget.lean#L119)
· [Project the cover to labels](OnlineReachabilityPreservers/FullSevenRoleMatchingBudget.lean#L171)
· [Compare to the raw role count](OnlineReachabilityPreservers/FullSevenRoleMatchingBudget.lean#L260)
· [Indexed regularization](OnlineReachabilityPreservers/FullSevenRoleMatchingBudget.lean#L325)
· [Distinct nonempty regularization](OnlineReachabilityPreservers/FullSevenRoleMatchingBudget.lean#L353).

At cutoff \(k\), join two vertex labels when a simple incidence
cycle of length at most \(2k\) contains both. Group each simple row by
the resulting components, retaining the relative order inside
each component. Every candidate bridge through the cutoff lies
inside one component, so both modes of bridge exclusion are
preserved at their selected cutoff. Each regrouped row is a
permutation of the original, preserving all incidence counts.
[Preserve bridge exclusion](OnlineReachabilityPreservers/IncidenceCycleStableReorder.lean#L31)
· [Preserve every row's incidence list up to permutation](OnlineReachabilityPreservers/IncidenceCycleStableReorder.lean#L114)
· [Canonical short-cycle grouping](OnlineReachabilityPreservers/IncidenceCycleStableReorder.lean#L174).

Assign each vertex to an owner and record which rows meet each owner.
If this incidence support has girth greater than \(2k\), all corners
of a bridge through cutoff \(k\) belong to one owner. This gives a
packing rule that preserves either bridge exclusion. Keep the visits
to each owner from a given parent row on one piece and retain their
relative order. Order the pieces by their parents so that the half
mode retains the arrival order of distinct parents.
If the rows are simple and full-free through \(k\), both positive
budgets are at most the original mass \(M\), and every row's visits
to a single owner fit the width \(\lfloor4M/p\rfloor\), standard
degree copying and packing retain at least \(M/4\) within both
original budgets and all four original-average caps. For distinct
nonempty input at cutoff at least two, the literal witness keeps at least \(M/8\).
[Localize the bridge corners](OnlineReachabilityPreservers/HighGirthRowSupportPacking.lean#L18)
· [Preserve exclusion under packing](OnlineReachabilityPreservers/HighGirthRowSupportPacking.lean#L141)
· [Pack owner groups to width](OnlineReachabilityPreservers/HighGirthRowSupportPacking.lean#L193)
· [Indexed frozen witness](OnlineReachabilityPreservers/HighGirthRowSupportPacking.lean#L229)
· [Distinct nonempty frozen witness](OnlineReachabilityPreservers/HighGirthRowSupportPacking.lean#L278).

A rectangular high-girth support can group several copies of a
template path system into common arrival layers. Each owner uses
one row per layer, and each global row meets one owner of each
owner color. High girth localizes short bridges to an owner, where
rows and corners project to the original template. A girth greater
than four, at least two owners per row, and nonempty template rows
make the glued rows distinct. Simplicity is inherited from the template.

At each incidence, the glued row has the exact predecessor rank of
its local row. Consequently any safe shift of the glued degree blocks
induces a safe shift in each template copy. The occupied copy counts
add over owners, so a local lower bound on the required support
scales by the number of owners. The original degree width is
unchanged, and the numerator of the path width is multiplied by
the number of owners per row.
[Rectangular high-girth support](OnlineReachabilityPreservers/ColoredRectangularOwnerSupport.lean#L73)
· [Distinct rows](OnlineReachabilityPreservers/ColoredRectangularOwnerSupport.lean#L218)
· [Half-bridge projection](OnlineReachabilityPreservers/ColoredRectangularOwnerSupport.lean#L261)
· [Exact arrival ranks](OnlineReachabilityPreservers/ColoredRectangularOwnerSupport.lean#L330)
· [Project a safe degree shift](OnlineReachabilityPreservers/ColoredRectangularOwnerSupport.lean#L374)
· [Copy-budget lower bound](OnlineReachabilityPreservers/ColoredRectangularOwnerSupport.lean#L461)
· [Original widths](OnlineReachabilityPreservers/ColoredRectangularOwnerSupport.lean#L480).

Layering the 37-petal example gives a dense, distinct half-five-free
input at its original widths 37 and 77. For a finite group of size
\(H\), it has \(1792H\) vertex labels, \(851H\) rows, and \(16576H\)
incidences. The rows already satisfy the length cap. Every permitted
offset at a center leaves 36 petals requiring a cut at a private
auxiliary label. Together with the occupied center copies, a
half-five-preserving shift of the full input requires at least
\(2704H\) labels, exceeding the three-halves allowance of \(2688H\).
This bounds the unchanged-incidence shift method. The general
half-five cleaning assertion remains open.
[Original template exclusion](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L248)
· [Active petals require an auxiliary cut](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L467)
· [Local copy lower bound](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L562)
· [Dense original input](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L679)
· [Original-width copy obstruction](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L708).

The same dense input has an explicit cleaning. Retain each owner's
center, skip the 37 layers without centers, and make one center
copy per 37 remaining arrivals. Forgetting the copy indices gives
subsequences of the original rows. The cleaned rows are distinct,
nonempty, and exclude full bridges through five. Each row has
length 16 and each copied center has degree 37. This uses \(352H\)
labels and \(814H\) rows, satisfies all four original-average caps,
and retains \(13024H\) incidences, more than half the original mass.
[Projection to original rows](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L767)
· [Full-bridge exclusion through five](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L823)
· [Distinct rows](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L858)
· [Exact copy degree](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L890)
· [Both budgets and all four caps](OnlineReachabilityPreservers/HalfFiveSharedTerminalShiftAudit.lean#L920).

A separate dense, distinct example rules out every shift of the
consecutive degree blocks at the original width 51 that retains
all incidences. In the shared auxiliary-vertex construction,
each auxiliary vertex occurs in four pairs of adjacent arrival
ranks, one pair per owner color. A shift can cut at most one of
the four pairs. Each owner has 50 active petals requiring such
a cut. If the inner support group has size \(H\), there are
\(200H\) obligations and only \(153H\) auxiliary vertices.
Chronological layering preserves this obstruction, gives rows
of length 32, and raises the original length width to 128.
Adding a multiple of the width to a vertex offset only relabels
that vertex's copies, so arbitrary offsets give the same impossibility.
The obstruction applies to shifted splitting with every incidence
retained. The unrestricted half-five cleaning claim remains open.
[Half-five exclusion in the shared core](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L94)
· [Exact helper arrival ranks](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L285)
· [Counting obstruction at width 51](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L491)
· [Dense original input and widths](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L596)
· [No safe shift at the original degree width](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L659).

On this width-51 input, keeping the two-helper prefix layers gives a
distinct simple cleaning with degree four, row length 32 and exactly one
fifth of the original mass. It meets both original budgets and all four
original-average caps. Full bridges through size five are excluded because
the high-girth supports confine them to one tile, where every retained
comparison runs from a start helper to a join helper.
[Projection to original rows](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L768)
· [Distinct retained rows](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L783)
· [Exact degree four](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L901)
· [Both budgets, four caps, and one fifth of the mass](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L921)
· [Full bridge exclusion through five](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L1031).

A second cleaning of the same width-51 family keeps all rows and
uses the original vertex budget exactly. Each center has four copies.
Put the two incidences of each opposite comparison in the same
copy at that center. Keeping their endpoint together preserves
half-bridge exclusion through five even though the copy groups are
nonconsecutive. Delete twelve middle-helper layers to pay for the
extra copies. The resulting degrees are eight and 51, the distinct
simple rows have lengths 16 or 32, and all four original-average caps
hold. The retained mass is exactly \(81M/85\).
[Pairs stay in one copy](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L1083)
· [Half-five exclusion in the packed core](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L1264)
· [Exact row projection](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L1403)
· [Dense half-five exclusion](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L1414)
· [Distinct retained rows](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L1427)
· [Degrees eight and 51](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L1433)
· [Exact mass and original caps](OnlineReachabilityPreservers/HalfFiveSharedHelperShiftAudit.lean#L1457).



















For cleaning at the original averages in full mode, ordinary degree
copying leaves only the rows to test. At width \(L=\lfloor4M/p\rfloor\),
charge each marked component in an overlong row for its size above
\(\lfloor L/4\rfloor\). A single occupied erasure mask makes the remaining
components fit and costs at most this sum. The row charge is at most the
previous charge on both axes. If eighteen times the row charge is at most
\(M\), the cleaned family retains at least \(M/32\) within both original
budgets and all four original-average caps at the same cutoff. The indexed
input is simple and full-free, with mass at least both positive budgets.
The distinct nonempty version uses \(k\ge2\). This is a sufficient
condition on the input.
[Retained row test](OnlineReachabilityPreservers/FullMarkedFrozen.lean#L41)
· [Charge comparison](OnlineReachabilityPreservers/FullMarkedFrozen.lean#L90)
· [Row erasure](OnlineReachabilityPreservers/FullMarkedFrozen.lean#L144)
· [Indexed frozen cleaning](OnlineReachabilityPreservers/FullMarkedFrozen.lean#L187)
· [Distinct nonempty frozen cleaning](OnlineReachabilityPreservers/FullMarkedFrozen.lean#L204).

For full bridges the row charge can also be measured after ordinary
degree copying. Each copied row graph maps injectively into its original
marked row graph. If an original component breaks into several pieces,
the sum of those pieces' excess sizes is at most its original excess.
The copied-row charge is therefore at most the original-row charge.
With copied-row charge at most \(M/18\), the same \(M/32\) guarantee holds
at the original averages and cutoff within both original budgets. The
indexed theorem uses simple full-free paths and \(M\) at least both
positive budgets. The literal theorem takes and gives distinct nonempty
paths and uses \(k\ge2\). The copied-row bound is a sufficient condition.
[Overflow under injective homomorphisms](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L613)
· [Charge after copying](OnlineReachabilityPreservers/FullMarkedCopiedRows.lean#L12)
· [General copied-row cleaning](OnlineReachabilityPreservers/FullMarkedCopiedRows.lean#L30)
· [Indexed copied-row bound](OnlineReachabilityPreservers/FullMarkedCopiedRows.lean#L87)
· [Distinct nonempty copied-row bound](OnlineReachabilityPreservers/FullMarkedCopiedRows.lean#L103).

A separate projection works for disjoint pieces that may interleave
within their parent rows. Require each original comparison between
different pieces of the same parent to have no projected return within
\(\max(0,k-3)\) edges. The lift takes the detour after its last
visit to the river parent, then shortcuts other repeated parents
in their row order. It preserves the river parent and the last
arc parent, so the same cutoff holds in full mode and in half
mode when pieces follow their parents’ arrival order.
[Return condition](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2639) · [Bridge projection](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2649) · [Full bridge exclusion](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2762) · [Half-bridge exclusion](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2779).

For the vertex-copy step, the two copies of a repeated projected corner
must be nonconsecutive along the detour and cannot be the two river
endpoints. The first and last arcs of the closed projected part are on
distinct rows. The interior return takes at most \(\max(0,k-4)\) steps
in the original precedence graph. If the copies agree at the ends
of every such short return and all comparisons project to their original
rows, each bridge through the cutoff projects with distinct corners and
the same arc and river labels. This preserves either exclusion.
[Agreement of vertex copies](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2798) · [Lift with distinct projected corners](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2807) · [Preservation in either mode](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2871).

For simple rows admissible at the chosen cutoff, group the incident rows
at each vertex so the first and last rows of each tested short return are
together. Assume the groups
are disjoint and fit the degree width. Choose a valid partition with the
minimum number of groups and use the groups as copies. Every original
row is recovered by projection, each degree is within the width, and at
most one copy of each vertex is at or below half the width. For simple
input, the copies preserve the chosen full or half exclusion.
[Short-return pairs of incident rows](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L14) · [Bounded degree groups](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L21) · [Admissible capped degree copies](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L140).

Start with simple rows whose mass \(M\) is at least both positive
budgets. If standard degree copying at the original width preserves
the cutoff, protect the endpoints of each row comparison with a
backward return through \(\max(0,k-3)\) in the copied precedence graph.
If each protected support fits the original path width, pack it
into block zero and keep the row order within each piece. This
keeps every incidence before trimming and yields the indexed
\(M/16\) witness with the cutoff, both budgets and all four frozen caps.
[Protected vertices](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L532) · [Preservation through the cutoff](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L560) · [Frozen witness at both original widths](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L589).

For simple rows already admissible at the given cutoff, the protected
endpoints can be placed in several groups per row. Assume a disjoint
partition within the path width, with both endpoints of every tested
comparison in one group. A minimum-cardinality partition has at most
one piece of length at most half the width per parent. Filtering each
row by its group keeps the original order, every incidence and every
vertex degree. It preserves the given full or half cutoff, with the
pieces in parent arrival order in half mode.
[Partition constraints](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L107) · [Minimum-size partition](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L89) · [Degree-preserving pieces](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L395).

For simple input of mass \(M\) at least both positive budgets, apply
the grouping to admissible standard degree copies at the original
width. If each copied row admits the partition at the original path
width, the full degree blocks and the pieces above half the path
width give quadratic loss bounds for the two support trims. Their
individual losses are at most \(M/12\) and \(M/8\). After frozen peeling,
the indexed witness has mass at least \(M/4\), both budgets, all four
caps and the original full or half cutoff.
[Two support trims](OnlineReachabilityPreservers/FrozenQuadraticTrimming.lean#L154) · [Frozen quarter-mass witness](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L547).

The two support trims also apply when the degree groups have varying
sizes. Assume simple admissible copies of mass \(M\) at least both
positive budgets, with all degrees within the original width. At most
\(n\) copy labels may have degree at or below half that width. If the
copied rows admit the short-return
path partition at the original path width, each support trim loses at
most \(M/8\). The later peeling uses the two original lower caps and
leaves a frozen witness of mass at least \(M/4\) within both budgets.
[Separate heavy-group thresholds](OnlineReachabilityPreservers/FrozenQuadraticTrimming.lean#L85) · [Frozen cleaning from both grouped profiles](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L276).

The path-group bound can be checked on the original rows. Exact row
projection sends every copied return and its linked component to the
original graph. Projection is injective on each copied row, so its
component size cannot grow. For simple admissible input of mass \(M\)
at least both positive budgets, bounded degree groups at the original
degree width and original row components within the original path
width give a frozen \(M/4\) witness outright. Both budgets, all four caps
and the chosen cutoff hold in either exclusion mode.
[Component size does not increase under row copying](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L196) · [Frozen cleaning under both original-width tests](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L338).

The degree grouping premise has a finite component test too. For each
original vertex, connect any two incident rows that start and end a
tested short return there. A partition respecting those links exists
at the degree width exactly when each component fits. If both the
degree and path components fit their original widths, the on-input
tests give the frozen indexed quarter-mass witness at the chosen cutoff.
[Components and bounded partitions](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L72) · [Graph of linked incident rows](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L364) · [Exact degree component criterion](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L386) · [Frozen witness from both finite tests](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L404).

For distinct nonempty simple inputs with positive budgets and mass
\(M\) at least the vertex budget, the same tests apply at every
admissible cutoff of at least two. The literal transfer gives
a distinct nonempty witness of mass at least \(M/8\), within both original
budgets and all four original caps, preserving the chosen cutoff.
[Frozen cleaning for distinct nonempty paths](OnlineReachabilityPreservers/ShortReturnDistinctCleaning.lean#L10).

Restricting simple rows to sublists can only shrink the two component
graphs and their components. Delete each incidence for which either
original component exceeds its width. The restricted rows satisfy
both component bounds at those same widths. Retained mass plus the
number of deleted incidences equals the original mass. An incidence
with two oversized components contributes one to the loss.
[Exact mass of removed incidences](OnlineReachabilityPreservers/ShortReturnOverflow.lean#L92) · [Retained mass plus removed mass](OnlineReachabilityPreservers/ShortReturnOverflow.lean#L99) · [Both component bounds after deletion](OnlineReachabilityPreservers/ShortReturnOverflow.lean#L108).

The two support trims can use the smaller retained mass in their
quadratic loss bounds while keeping the original widths. For simple
admissible input of mass \(M\) at least both positive budgets, a
sublist restriction that retains at least \(2M/3\) and satisfies both
component tests at the original widths yields an indexed witness of
mass at least \(M/18\) with both budgets, the chosen cutoff and all four
frozen caps. In particular this applies when the original oversized
components account for at most \(M/3\) deleted incidences.
[Grouped width trimming after earlier losses](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L252) · [Frozen witness from a two-thirds restriction](OnlineReachabilityPreservers/ShortReturnOverflow.lean#L158) · [Frozen witness from the overflow bound](OnlineReachabilityPreservers/ShortReturnOverflow.lean#L200).

Within a connected component, keep the first elements in the finite
order up to the prescribed width. Disjointness ensures that a component
of size \(s\) keeps exactly \(\min(s,w)\) elements at width \(w\). The loss
over all distinct components is the sum of their excesses above \(w\).
[Bounded selection from each component](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L244) · [Exact selection size per component](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L256) · [Mass lost to component excess](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L279).

For simple rows, first clip each degree component to the vertex width
by keeping a bounded number of its row labels. Compute the path
components and clip them to the path width. Both component bounds
hold on the final sublists. The total loss is the degree excess on
the original rows plus the path excess after the degree restriction.
[Exact degree-component loss](OnlineReachabilityPreservers/ShortReturnComponentClipping.lean#L63) · [Exact path-component loss](OnlineReachabilityPreservers/ShortReturnComponentClipping.lean#L90) · [Successive clipping with both bounds](OnlineReachabilityPreservers/ShortReturnComponentClipping.lean#L146).

For simple admissible input with mass \(M\) at least both positive
budgets, compute the successive component excesses at the original
widths. If their sum is at most \(M/3\), the indexed frozen witness
has mass at least \(M/18\), both budgets, all four original caps and
the chosen cutoff. The same guarantee holds for literal distinct
nonempty input and output at cutoff at least two.
[Indexed excess criterion](OnlineReachabilityPreservers/ShortReturnComponentClipping.lean#L174) · [Literal excess criterion](OnlineReachabilityPreservers/ShortReturnComponentClipping.lean#L202).

For two fixed partitions of the same finite incidence set, a deleted
incidence can spend one unit of excess in both of its classes. A shared
deletion set may use at most the original excess in each class of either
partition. There is a deletion set meeting both fixed widths within a
given budget exactly when the total of the two excesses is at most
that budget plus the size of some shared deletion set. This comparison
uses the original class labels throughout.
[Exact criterion for two partitions](OnlineReachabilityPreservers/SharedCapacityClipping.lean#L87).

The maximum cardinality of a feasible shared set is attained over the
finite powerset. Its value is at most each separate excess sum.
A budget suffices exactly when it is at least the sum of the two
excesses minus that maximum, and a valid deletion set attains this count.
The labels and widths are fixed in the optimization.
[Maximum shared credit](OnlineReachabilityPreservers/SharedCapacityOptimum.lean#L30) · [Bounds on the credit](OnlineReachabilityPreservers/SharedCapacityOptimum.lean#L53) · [Budget equivalence](OnlineReachabilityPreservers/SharedCapacityOptimum.lean#L72) · [Attained minimum](OnlineReachabilityPreservers/SharedCapacityOptimum.lean#L91).

Apply the fixed-partition criterion to the degree and path components
of the original simple admissible rows. An incidence has one class on
each side. The two class-excess sums are the original short-return
excesses at the two widths. If a shared set spends at most each class's
original excess and the combined excess is at most
\(\lfloor M/3\rfloor\) plus its size, delete at most
\(\lfloor M/3\rfloor\) incidences to fit both original component widths.
The recomputed components on the retained rows fit as well. With
positive budgets and original mass \(M\) at least both budgets, this
gives a frozen \(M/18\) witness with the same cutoff, both budgets and
all four caps. Feasible literal distinct nonempty input also gives a
distinct nonempty witness at cutoff at least two.
[Degree class excess](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L106) · [Path class excess](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L119) · [Shared deletion certificate](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L131) · [Indexed frozen witness](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L224) · [Literal frozen witness](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L245).

For simple input rows at a fixed cutoff, each recomputed degree or path
class after rowwise deletion lies within one original class. Total excess
on each side therefore cannot
increase at a fixed width. When deletions spend at most the original
excess in each class of both fixed partitions, the two fixed excess sums
decrease by exactly the number of deletions. Recomputing the components
reduces each excess by at least that much and can reduce it further by
splitting a class.
[Fixed-label accounting](OnlineReachabilityPreservers/SharedCapacityClipping.lean#L150) · [Excess under refinement](OnlineReachabilityPreservers/SharedCapacityClipping.lean#L167) · [Excess under sublists](OnlineReachabilityPreservers/ShortReturnExcessRefinement.lean#L63) · [Excess saved after recomputation](OnlineReachabilityPreservers/ShortReturnExcessRefinement.lean#L78).

An arbitrary rowwise restriction of simple admissible input can precede
component clipping. Compute both clips at the original widths after
the restriction. Charge the original mass lost in the first deletion,
the degree excess of the restriction and the path excess after degree
clipping. If the total charge is at most a third of the original mass,
the frozen witness keeps at least \(M/18\), the chosen exclusion and
all four caps within both original positive budgets. The original
mass must be at least both budgets. Using the two recomputed excesses
before either clip also suffices, since degree clipping cannot increase
path excess. The successive version gives a literal distinct nonempty
witness for feasible literal input at cutoff at least two.
[Exact successive excess expression](OnlineReachabilityPreservers/ShortReturnClippingAfterDeletion.lean#L10) · [Clipping after a restriction](OnlineReachabilityPreservers/ShortReturnClippingAfterDeletion.lean#L19) · [Both excesses before the clips](OnlineReachabilityPreservers/ShortReturnClippingAfterDeletion.lean#L46) · [Literal witness after a restriction](OnlineReachabilityPreservers/ShortReturnClippingAfterDeletion.lean#L75).

A seven-vertex spine with its six adjacent backward darts attaches at
vertex zero to a ten-leaf bidirected star. With padding for indexed
rows, the original budgets are 48 and 59, the mass is 59, and both
frozen widths are four. The rows exclude every full bridge. At cutoff
seven its center degree class has size 22 and the spine path class has
size seven. They share at most one incidence, so capping both original
classes requires at least 20 deletions, exceeding the one-third deletion
allowance of 19. Delete the incidence of vertex three on the reverse row from
four to three. The recomputed path excess is zero and the degree
excess is at most 18. The initial deletion and both clips now fit the
budget, giving a frozen \(M/18\) witness at any chosen full cutoff
within both original budgets and all four caps.
[Original widths](OnlineReachabilityPreservers/ShortReturnRecomputedExample.lean#L24) · [Original full exclusion](OnlineReachabilityPreservers/ShortReturnRecomputedExample.lean#L178) · [Fixed-class lower bound](OnlineReachabilityPreservers/ShortReturnRecomputedExample.lean#L436) · [Path excess after one deletion](OnlineReachabilityPreservers/ShortReturnRecomputedExample.lean#L215) · [Frozen full witness](OnlineReachabilityPreservers/ShortReturnRecomputedExample.lean#L256).

Arbitrary initial sublists can also precede the shared deletion test.
At the original widths, compute both component excesses on the
retained rows and choose a feasible shared set there. Add the initial
mass lost to the two new excesses, then subtract the shared set size.
If the resulting charge is at most \(\lfloor M/3\rfloor\), the frozen
witness retains at least \(M/18\) with the chosen exclusion, both
original positive budgets and all four caps. The simple admissible
original input must have mass at least both budgets. For feasible
literal distinct nonempty input, the retained witness can also be
distinct and nonempty at cutoff at least two.
[Each excess bounds the shared set](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L171) · [Restriction at prescribed widths](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L188) · [Shared excess after a restriction](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L269) · [Literal recomputed shared witness](OnlineReachabilityPreservers/ShortReturnSharedClipping.lean#L307).

When differently labelled row families can meet only at one fixed
common vertex, any bridge stays within its river's family. The first and last
steps outside that family would require the shared vertex at two
different corners. Combining such families preserves either bridge
exclusion through any common cutoff with the original arrival order.
[Localize a bridge at a one-vertex intersection](OnlineReachabilityPreservers/BridgeAtJoint.lean#L13) · [Preserve both exclusions](OnlineReachabilityPreservers/BridgeAtJoint.lean#L56).

A checked shared-deletion instance attaches two reversed length-15
rows and a 10-leaf bidirected star at their common center. The original
budgets are 57 and 22, the mass is 70, and the two widths are four and
twelve. It excludes every full bridge. At cutoff seven the sum of the
original excesses is at least 24, above the deletion budget of 23.
There is a deletion set of size 22 that leaves all degrees at most four
and all lengths at most twelve. The fixed-partition equivalence gives
a shared certificate at every cutoff. This supplies a frozen
\(M/18\) witness with the chosen full cutoff, both original budgets
and all four caps.
[Original full exclusion](OnlineReachabilityPreservers/ShortReturnSharedExample.lean#L194) · [Original widths](OnlineReachabilityPreservers/ShortReturnSharedExample.lean#L202) · [Shared certificate at budget 22](OnlineReachabilityPreservers/ShortReturnSharedExample.lean#L264) · [Frozen full witness](OnlineReachabilityPreservers/ShortReturnSharedExample.lean#L281) · [Failure of separate excess charging](OnlineReachabilityPreservers/ShortReturnSharedExample.lean#L429).

For simple rows, standard degree copying preserves full exclusion
through any chosen cutoff. For such input that excludes full bridges
through the cutoff and has mass at least both positive budgets,
the original path-component bound alone gives the frozen quarter-mass
witness. A restriction retaining at least two thirds of the original mass and
passing the same path test also suffices for a frozen \(M/18\) witness.
In particular it suffices that original path excess is at most \(M/3\).
The latter conclusion has a literal distinct nonempty version at
cutoff at least two, with the same budgets, cutoff and four frozen caps.
[Full cleaning with the original path bound](OnlineReachabilityPreservers/ShortReturnFullCleaning.lean#L11) · [Full cleaning after a path-only restriction](OnlineReachabilityPreservers/ShortReturnFullCleaning.lean#L28) · [Full cleaning from path excess](OnlineReachabilityPreservers/ShortReturnFullCleaning.lean#L47) · [Literal full-bridge witness](OnlineReachabilityPreservers/ShortReturnFullCleaning.lean#L62).

The path-component criterion also applies in half mode whenever standard
degree copying preserves half exclusion by the existing sufficient test.
The degree test holds when the precedence graph has no cycle of length
at most \(k-3\), when \(k\le4\), when full bridges are excluded
through \(k-2\), or when every degree is already within the original width.
For a simple admissible input with positive budgets and mass at least
both budgets, the original path components fitting the original width
give a frozen witness of mass at least \(M/4\). Restricting to sublists
that retain at least \(2M/3\) and pass both the degree-safety and path
tests gives mass at least \(M/18\). Clipping at most \(M/3\) by path
excess alone guarantees this bound when the original degree test holds,
since that test survives taking sublists at the original width. At
\(k\ge2\), the path-excess result also gives a distinct nonempty
witness for a feasible literal input.
[Degree test](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1550) · [Degree test after sublists](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L11) · [Original path room](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L52) · [Path room after restriction](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L126) · [Path-excess witness](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L148) · [Literal path-excess witness](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L172).

Another path test keeps the labels of the original degree copies after
deletion. For positive budgets and original mass \(M\) at least both
budgets, require a simple copied restriction of mass \(K\ge2M/3\) that
excludes the selected bridges through the cutoff. Require its path
components, computed on the surviving copies, to fit the original width.
The original degree profile supplies a fixed vertex support and loses
at most \(M/12\).
The path support loses at most \(K^2/(8M)\). Together they retain at
least \(19M/36\) before enforcing the lower caps, giving a frozen
witness of mass at least \(M/36\) within both original budgets and all
four caps. Initial deletion and subsequent path clipping can share the
one-third loss budget. Full exclusion on the original rows certifies
the initial copies. In half mode, start with half exclusion on the
original rows. The earlier-copy return test on the surviving copies
then certifies their half exclusion before clipping.
[Fixed-copy restriction](OnlineReachabilityPreservers/ShortReturnFixedCopyCleaning.lean#L33) · [Shared loss budget](OnlineReachabilityPreservers/ShortReturnFixedCopyCleaning.lean#L174) · [Full test on the copied graph](OnlineReachabilityPreservers/ShortReturnFixedCopyCleaning.lean#L209) · [Half exclusion on retained copies](OnlineReachabilityPreservers/ShortReturnFixedCopyCleaning.lean#L233).

The component clipping loss is optimal among subsets with at most the
given width in each original component. A nondecreasing vertex rank on
every strict comparison is one way to bound that loss. A comparison
with a backward return has equal ranks at its endpoints, so each
short-return component lies within one rank class. If a rowwise selection
keeps at most the original path width per rank class, component clipping
keeps at least as much mass. For a simple full-bridge-free input through
the chosen cutoff with mass at least both positive budgets, a selection
of at least two thirds of the original mass on the standard degree
copies gives a frozen \(M/36\) witness with both budgets, all four caps
and full exclusion through that cutoff.
[Optimal clipping for fixed components](OnlineReachabilityPreservers/ShortReturnRankedExcess.lean#L12) · [Rank bound on total excess](OnlineReachabilityPreservers/ShortReturnRankedExcess.lean#L51) · [Frozen full-bridge witness from copied ranks](OnlineReachabilityPreservers/ShortReturnRankedExcess.lean#L92).

A second full-mode example uses indexed rows with budgets 51 and 23, two opposing
length-21 rows, and three singleton incidences for each of seven
vertices between those rows. Its mass is 63 and its frozen widths are
four and ten. The two long original path components each have size 21
at cutoff seven, so their combined excess is at least 22. This exceeds
one third of the mass. Standard degree copying assigns different
labels on the two long rows at those seven vertices. A nondecreasing
rank on the copied rows lets a bounded selection keep 55 incidences,
so the copied path excess is at most eight at every cutoff. The
original rows exclude every full bridge and the copied path criterion
gives a frozen witness at any chosen cutoff within both original
budgets and all four caps.
[Original widths](OnlineReachabilityPreservers/ShortReturnCopiedRankExample.lean#L23) · [Full exclusion](OnlineReachabilityPreservers/ShortReturnCopiedRankExample.lean#L54) · [Original path test fails](OnlineReachabilityPreservers/ShortReturnCopiedRankExample.lean#L144) · [Copied path excess bound](OnlineReachabilityPreservers/ShortReturnCopiedRankExample.lean#L248) · [Frozen full witness](OnlineReachabilityPreservers/ShortReturnCopiedRankExample.lean#L260).

The bidirected 23-leaf star has one row per dart, 24 vertices and 46
rows of mass 92. Every full bridge is excluded. Its original widths
are 15 for degree and eight for path length. At cutoff seven, the
center has a single degree component of size 46. Its excess of 31
already exceeds one third of the total mass. The path components
fit, so the full-mode path test gives the original-budget quarter-mass
witness at cutoff seven.
[Full exclusion at every cutoff](OnlineReachabilityPreservers/ShortReturnFullCleaningStar.lean#L68) · [The center component](OnlineReachabilityPreservers/ShortReturnFullCleaningStar.lean#L140) · [Original widths](OnlineReachabilityPreservers/ShortReturnFullCleaningStar.lean#L144) · [Failure of the two-sided excess test](OnlineReachabilityPreservers/ShortReturnFullCleaningStar.lean#L151) · [Full frozen witness at cutoff seven](OnlineReachabilityPreservers/ShortReturnFullCleaningStar.lean#L171).

The path-partition premise has an exact finite test. Within one row,
link the endpoints of every comparison with a short backward return.
Each connected component must lie in one group of any valid partition.
When every component fits the width, the components themselves give a
valid partition. For admissible standard degree copies at the original
width, this test at the original path width gives the same indexed
\(M/4\) witness in either mode.
[Graph of linked endpoints](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L125) · [Exact component criterion](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L144) · [Frozen quarter-mass witness](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L209).

A six-vertex family with twelve indexed rows and mass twelve has one
increasing row, three disjoint backward pairs and eight empty labels.
The original degree and path widths are eight and four. At cutoff
four, all six vertices of the long row are protected, so a single
protected block would overflow. Each connected group has at most two
vertices at every cutoff. With the same widths, the partition method
gives the frozen quarter-mass witness at every full cutoff.
[Full exclusion before splitting](OnlineReachabilityPreservers/ShortReturnPieceComponentExample.lean#L43) · [Component width bound](OnlineReachabilityPreservers/ShortReturnPieceComponentExample.lean#L96) · [Single-block limit](OnlineReachabilityPreservers/ShortReturnPieceComponentExample.lean#L146) · [Frozen witness at every full cutoff](OnlineReachabilityPreservers/ShortReturnPieceComponentExample.lean#L159).

An eight-vertex example shows a limit of the disjoint-component rank test.
Its seven original rows exclude full bridges through three. Standard
width-two blocks form a directed cycle. Each vertex starts a strict
comparison in only one piece, so the pieces exclude full bridges at
every cutoff. The two pieces of the first parent share an SCC in the
detour constraint graph at every cutoff. The example uses a supplied
width of two. Its original factor-four cap is nine.
[Original exclusion](OnlineReachabilityPreservers/RiverDetourRankLimits.lean#L27) · [All-size exclusion after the split](OnlineReachabilityPreservers/RiverDetourRankLimits.lean#L64) · [Component test failure](OnlineReachabilityPreservers/RiverDetourRankLimits.lean#L72).

The same limitation occurs at the prescribed path width. Use
\(2m+16\) vertices and \(2m+3\) rows. Put two portions of eight consecutive
vertices of a directed cycle in one row. Each step on the two connecting
chains has its own row. Each chain has \(m+1\) edges, and the original
system excludes full bridges through \(m+1\). The mass is \(4m+20\) and for
\(m\ge 27\) the original factor-four path width is eight. Splitting the
original rows at that width preserves full exclusion at every size.
The two pieces of the central row share a component of the constraint
graph at every cutoff.
[Original exclusion](OnlineReachabilityPreservers/LongRankCriterionCycle.lean#L215) · [Original path width and component test](OnlineReachabilityPreservers/LongRankCriterionCycle.lean#L495).

The original factor-four degree width is seven. Every vertex has degree
at most three, so it keeps its block-zero label. The degree copies exclude
full bridges through \(m+1\). After splitting at width eight, the pieces
exclude full bridges at every size and the same two pieces still share a
component of the constraint graph. Restricting the supports of the pieces
and peeling gives a frozen witness of mass at least \(M/16\), with
both original budgets and all four caps.
[Admissibility and component test at both widths](OnlineReachabilityPreservers/LongRankCriterionCycle.lean#L706) · [Frozen witness from the original widths](OnlineReachabilityPreservers/LongRankCriterionCycle.lean#L731).

A finer finite graph joins each possible river’s start to every vertex on
a detour walk of at most \(k-1\) steps that omits the river piece. Treat these
links as undirected. Every bridge through \(k\) lies in one component.
The components refine those of the earlier graph. Check short returns
within these smaller components, or require distinct pieces of one
parent to meet disjoint components. With admissible degree copies and
the same simple input, mass and budget conditions, the short-return
test gives the frozen \(M/16\) witness at the original widths in either
mode. At both prescribed widths in the long-cycle family, each vertex
starts comparisons in only one piece. The finer graph therefore has
no edges at any cutoff and the distinct pieces pass its separation test.
[Bounded detour graph](OnlineReachabilityPreservers/RiverDetourVertices.lean#L43) · [Bridge localization](OnlineReachabilityPreservers/RiverDetourVertices.lean#L92) · [Component refinement](OnlineReachabilityPreservers/RiverDetourVertices.lean#L132) · [Frozen witness](OnlineReachabilityPreservers/RiverDetourVertices.lean#L209) · [Exact long-cycle separation](OnlineReachabilityPreservers/LongRankCriterionCycle.lean#L758).

The full bridges through \(k\) give exact constraints on the arrival
order. Require the river to precede the final arc of each such bridge.
There is a half-\(k\)-free ordering of all the rows exactly when the
directed graph of these constraints is acyclic. At the two original
widths, an acyclic graph on the pieces permits a new arrival order
without losing incidences. For simple input with mass \(M\) at least both
positive budgets, the reordered pieces give a half-\(k\)-free witness of
mass at least \(M/16\) within both original budgets and all four frozen caps.
[Exact order constraint](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L56) · [Frozen cleaning after reordering](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L228).

Taking sublists of simple pieces can only remove arrival constraints.
Keep the original degree copies and path blocks when deleting incidences.
If the surviving pieces have acyclic constraints through \(k\) and
the deletion costs at most \(M/18\), reordering, restriction and peeling
retain \(M/32\) with both original budgets and all four frozen caps.
[Constraint monotonicity](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L87) · [Frozen cleaning after arrival deletions](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L248).

For simple input of mass \(M\) at least both positive budgets, discard
unused copy and row labels when both occupied supports fit. Restricting
the labels preserves acyclicity and every retained incidence. For mass
\(K\) with \(a\) occupied vertices and \(b\) nonempty rows, peeling retains at least
\(K-aM/(4n)-bM/(4p)\). At the original widths with acyclic constraints and
both occupied supports fitting, losing at most \(M/4\) still gives an
indexed witness with at least \(M/4\), both budgets and all four frozen caps.
[Acyclicity under restriction](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L268) · [Peeling with occupied supports](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L289) · [Quarter-loss guarantee at the original widths](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L335).

An arrival constraint survives an incidence deletion exactly when some
pre-deletion bridge on the pieces retains every required corner occurrence.
Fix any injective ranking of the pieces. It respects the surviving constraints
exactly when the deletions hit every original bridge whose final arc ranks
earlier than its river. If the deletions hit every such bridge through \(k\)
and cost at most \(M/18\) actual incidences at the original widths, the
indexed half-\(k\)-free witness retains at least \(M/32\), both original
budgets and all four frozen caps.
[Survival of an arrival constraint](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L35) · [Exact cover for a ranking](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L62) · [Frozen cleaning from an incidence cover](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L83).

Choose a set of arrival edges whose removal makes the graph acyclic.
For each chosen edge, delete on its final arc piece every vertex shared
with its river piece. Each bridge giving the edge uses one of those
occurrences. The surviving graph is a subgraph of the graph with the
chosen edges removed. If the sum of the selected intersection sizes
is at most \(M/18\), this gives the indexed \(M/32\) guarantee for simple
input of mass at least both positive budgets, with all four frozen caps.
[Count of erased incidences](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L137) · [Surviving constraints](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L146) · [Frozen cleaning from selected edges](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L169).

Start with simple rows excluding half-bridges through five. Each copied
comparison projects to a comparison on the same original row. The
sufficient rank test at each vertex compares the river and final arc
of a full three-bridge ending there and the start and return rows of
a two-step return. Weak increase on these edges preserves half-five
exclusion when a vertex and rank determine its copy. Every assignment
in this test is constant on each strongly connected component. The
component ranks distinguish all different components.
[Terminal constraint graph](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L13) · [Half-five copy preservation](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L158) · [Forced equalities within components](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L174) · [Exact component ranks](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L215).

The explicit rank assignment copies each occurrence to its vertex and
assigned rank. An example on six rows already excludes half-bridges at
every size. A three-bridge and a two-step return force equal ranks for
two rows at vertex 2. The assigned ranks at that vertex decrease on the
two last rows, both of which end a comparison there. The local test
still gives half-five exclusion on the copied family.
[Vertex copying by rank](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L238) · [Original exclusion](OnlineReachabilityPreservers/HalfFiveTerminalRankExample.lean#L35) · [Rows in the same terminal component](OnlineReachabilityPreservers/HalfFiveTerminalRankExample.lean#L65) · [Half-five exclusion after copying](OnlineReachabilityPreservers/HalfFiveTerminalRankExample.lean#L77) · [Ranks decreasing in arrival order](OnlineReachabilityPreservers/HalfFiveTerminalRankExample.lean#L84).

A four-row family on six vertices excludes all full bridges. Its first
two rows share vertices 0 and 1 in reverse order. At each of these
vertices, return edges put both rows in one strongly connected component.
Every assignment passing the terminal rank test therefore gives these
two rows two common copied vertices. The test by itself can preserve
half-five exclusion while leaving repeated intersections.
[Original full exclusion](OnlineReachabilityPreservers/HalfFiveTerminalRankCoincidence.lean#L28) · [Two terminal cycles](OnlineReachabilityPreservers/HalfFiveTerminalRankCoincidence.lean#L41) · [Forced common copies](OnlineReachabilityPreservers/HalfFiveTerminalRankCoincidence.lean#L55).

The degree-copy test can use a smaller graph. Keep both rank comparisons
only for a three-bridge ending at the vertex followed by a two-step
return to it, with five distinct rows and the returning row earlier
than the river. Every projected half-five obstruction produces this
pattern. The same weak-rank inequalities still preserve half-five
exclusion. The smaller graph is empty at any vertex with no full
three-bridge ending there, including every vertex of the four-row example.
[Collision patterns](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L31) · [Subgraph of the broad test](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L63) · [Half-five preservation with the smaller graph](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L253) · [Empty smaller graph in the example](OnlineReachabilityPreservers/HalfFiveTerminalRankCoincidence.lean#L78).

For simple half-five-free input, an explicit degree-copy assignment
preserves half-five exclusion exactly when it realizes none of the
projected terminal patterns. A pattern is realized when ranks match
at all five joins, including the two joins with the river, and the
two projected terminal copies have distinct ranks. Lean lifts each
realized pattern to a half-five bridge and recovers a realized pattern
from each forbidden bridge among the copies.
[Realized joins](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L325) · [Lift to a forbidden half-five](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L370) · [Exact copy criterion](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L449).

At half cutoff five, choose an offset independently at each vertex
before splitting its incidences into consecutive arrival blocks. A
projected terminal pattern threatens exclusion only if the river and
last prefix arc land in different blocks and the two joins at the
terminal both survive. Its forbidden offsets are the boundary offsets
between the river and last prefix arc minus those that break either
terminal join. Missing every such local collision suffices to preserve
half-five exclusion. Other joins can also prevent the complete pattern
from being realized.

For simple half-five-free paths of mass \(M\) at least both positive budgets,
assume the original length cap and a permitted offset at each overfull
vertex at the original degree width \(D\). The shifted copies preserve all incidences before restriction. The
occupied copy support exceeds the occupied original support by at
most \(2M/(D+1)\). Selecting
vertices and peeling give both original budgets, all four starting
caps and at least \(M/6\) in the indexed model, or at least \(M/8\) for distinct
nonempty inputs and outputs. If the minimum occupied copy support over
the locally permitted offsets already fits the vertex budget, the
indexed witness retains at least \(M/2\).
[Boundary-offset formula](OnlineReachabilityPreservers/HalfFiveShiftedTerminalBlocks.lean#L52)
· [Preservation](OnlineReachabilityPreservers/HalfFiveShiftedTerminalBlocks.lean#L104)
· [Minimum occupied support](OnlineReachabilityPreservers/HalfFiveShiftedTerminalBlocks.lean#L132)
· [Copy count bound](OnlineReachabilityPreservers/HalfFiveShiftedTerminalBlocks.lean#L244)
· [Indexed original caps](OnlineReachabilityPreservers/HalfFiveShiftedTerminalBlocks.lean#L268)
· [Distinct nonempty original caps](OnlineReachabilityPreservers/HalfFiveShiftedTerminalBlocks.lean#L349)
· [Indexed half-mass witness](OnlineReachabilityPreservers/HalfFiveShiftedTerminalBlocks.lean#L203)
· [Distinct witness when support fits](OnlineReachabilityPreservers/HalfFiveShiftedTerminalBlocks.lean#L322).

The degree shift can also break a join away from the terminal. Assign
each projected pattern to one of four sites. These are its terminal,
the common start, the first detour join, and the middle of the return. At the
terminal, rule out a local collision. At an auxiliary site, separate
the two ranks supporting that join. A safe shift within a given
occupied-copy budget exists exactly when some assignment leaves a
permitted offset at each occupied vertex and the resulting independent
minimum support fits that budget. The criterion works on simple
half-five-free input. When the original length cap holds, the
minimum support can also be restricted and peeled under the stated
ratio and retention inequality to obtain all four original-average
caps inside both original budgets.
[Four possible sites](OnlineReachabilityPreservers/HalfFiveShiftedBlockingSites.lean#L39)
· [Permitted offsets at each vertex](OnlineReachabilityPreservers/HalfFiveShiftedBlockingSites.lean#L69)
· [Equivalence with a bounded safe shift](OnlineReachabilityPreservers/HalfFiveShiftedBlockingSites.lean#L124)
· [Original-average cleaning](OnlineReachabilityPreservers/HalfFiveShiftedBlockingSites.lean#L169).

At each vertex, put the rows involved in any projected collision constraint
first in its degree packing order. If those rows fit into one block of
the original width, all collision rank inequalities hold. Each copy degree
is within the cap, and projection recovers every original row. For simple
half-five-free input of mass at least both positive budgets with path
lengths already within the original cap, the construction gives an indexed
witness of mass at least \(M/4\) with both budgets and all four frozen caps.
[Constrained rows](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L20) · [Degree cap](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L182) · [Half-five exclusion](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L189) · [Frozen witness with capped path lengths](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L215).

To handle long rows after degree packing, protect both endpoints of each
comparison reversed on another copied row. Put the protected vertices
first in the packing order, then keep the original order within each piece.
If the protected vertices of every row fit the path width, the pieces
preserve half-five exclusion in parent arrival order. When both protected
supports fit their widths, these two packings keep every incidence before
restriction and peeling. For simple half-five-free input of mass at least
both positive budgets, the indexed witness has both original budgets,
all four frozen caps and mass at least \(M/16\).
[Protected path vertices](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L373) · [Half-five path splitting](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L416) · [Exact mass](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L403) · [Frozen cleaning with both packings](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L493).

The usual nested split example can be padded to six vertices and ten
indexed rows with mass ten. Two extra vertices belong only to the
long row and seven labels have empty rows. The original family excludes
full bridges at every size. Its prescribed widths are six for degree
and four for length. The original order of the resulting pieces contains
a half-four bridge. At every cutoff at least four, the arrival graph
has exactly one constraint, from the river on row \([2,1]\) to the first
piece of the long row. Reordering, restricting the supports and peeling
give the frozen witness at every cutoff. The earlier midpoint example
has cyclic constraints at cutoff four and admits no new order.
[Fixed-order half-four bridge](OnlineReachabilityPreservers/HalfBridgeArrivalOrderAudit.lean#L172) · [Exact single constraint](OnlineReachabilityPreservers/HalfBridgeArrivalOrderAudit.lean#L178) · [Frozen witness at the original widths](OnlineReachabilityPreservers/HalfBridgeArrivalOrderAudit.lean#L212) · [Cyclic midpoint example](OnlineReachabilityPreservers/HalfBridgeArrivalOrderAudit.lean#L230).

On this same six-vertex example, packing the reversed corners
keeps both prescribed widths and the original arrival order. The
packed pieces exclude half-bridges through five and give the frozen
witness of mass at least \(10/16\) with both budgets and all four caps.
[Prescribed packings](OnlineReachabilityPreservers/HalfFiveTerminalPackingExample.lean#L53) · [Ordinary split and packed pieces](OnlineReachabilityPreservers/HalfFiveTerminalPackingExample.lean#L72) · [Frozen witness](OnlineReachabilityPreservers/HalfFiveTerminalPackingExample.lean#L82).

The midpoint obstruction also occurs at both prescribed widths in a
literal family. Add one extra vertex to the split row and 41 distinct
singleton rows. The input has 49 vertices and 45 distinct nonempty
rows of mass 56. It excludes half-bridges through four and both
factor-four widths are four. On the resulting pieces, the size-three
and size-four bridges impose a directed two-cycle. Every arrival order
fails at cutoff four and above. Four disjoint two-vertex rows give a
separate literal witness of mass eight, full exclusion at every size,
both original budgets and all four frozen caps.
[Literal input parameters](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L23) · [Original half-four exclusion](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L88) · [Cyclic constraints at both widths](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L177) · [Separate literal witness](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L193).

Deleting vertex 5 from the row \([2,5]\) leaves mass 55 and removes the
size-three constraint. The size-four bridge still violates the original
arrival order. From cutoff four onward its river-to-final-arc comparison
is the only constraint. The new order after this deletion gives an
indexed witness at every cutoff, with mass at least \(56/32\), both
original budgets and all four frozen caps.
[Retained mass](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L355) · [Half-four bridge in the retained order](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L321) · [Exact retained constraint](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L328) · [Frozen witness after reordering](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L367).

In the indexed convention, pad the four midpoint rows with eight empty
labels. The input has seven vertices, twelve row labels and mass 14.
It excludes half-bridges through four. At its original degree and path
widths eight and four, two bridges impose opposite arrival orders.
The loss bound \(M/18\) allows zero deletions in this example, so
every sublist family within that loss bound still has cyclic constraints
at cutoff four and above. The unrestricted half-four cleaning result
supplies a separate witness at cutoff four.
[Input parameters](OnlineReachabilityPreservers/HalfBridgeArrivalBudgetAudit.lean#L14) · [Original half-four exclusion](OnlineReachabilityPreservers/HalfBridgeArrivalBudgetAudit.lean#L19) · [Failure of the small-deletion premise](OnlineReachabilityPreservers/HalfBridgeArrivalBudgetAudit.lean#L86) · [Unrestricted half-four cleaning](OnlineReachabilityPreservers/FrozenHalfFourCleaning.lean#L469).

The same conditional \(M/16\) and [\(M/32\) after rowwise deletions](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1623)
keep both budgets and all four original-average caps.
Alternatively, use each row's last safe boundary as its rank. A cut is
safe when no return of at most \(\max(0,k-3)\) precedence edges connects a
later vertex to an earlier vertex across that cut. This condition permits
cuts between runs even when a fixed-width cut crosses a short return.
Assume simple input with the matching bridge exclusion through \(k\),
positive budgets, and incidence mass \(M\) at least both budgets. In half
mode the degree split still uses one of the four sufficient conditions.
Packing the runs gives [\(M/16\) retention](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1808) when each
run fits into \(\lfloor M/p\rfloor\) and [\(M/54\) retention](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1790) when each
fits into \(\lfloor 4M/p\rfloor\). If longer runs carry at most \(M/56\) of the
mass, [pruning the original runs gives \(M/108\)](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1846) with the degree
condition on the retained rows in half mode. Each bound uses both original
budgets and all four original-average caps.
The unrestricted cyclic results at higher half cutoffs and the remaining
finite full cutoffs stay open.

For Lemmas 23 and 39, the [common-order extremal theorem](OnlineReachabilityPreservers/CommonOrderExtremal.lean)
uses a finite maximum. For every positive pair of budgets and either
bridge exclusion it gives one subsystem with both budgets and all four
caps, retaining at least one sixteenth of the maximum.

For any cutoff \(k\ge3\), the full extremum with four vertices and five paths
is exactly eleven incidences and the half extremum is exactly twelve. Both
witnesses have distinct nonempty rows and satisfy their respective exclusions
at every cutoff. The verified upper bounds allow empty rows and repeated
singletons and apply to families at or below both budgets. This
establishes a finite difference between the half and full extrema underlying
Lemmas 23 and 39. The constant-factor comparison for unbounded budgets in
the literal Lemma 39 remains open.
[Full upper bound](OnlineReachabilityPreservers/FourVertexBridgeExtrema.lean#L289)
· [Full witness](OnlineReachabilityPreservers/FourVertexBridgeExtrema.lean#L316)
· [Half upper bound](OnlineReachabilityPreservers/HalfSaturatedComparisons.lean#L183)
· [Half witness](OnlineReachabilityPreservers/FourVertexBridgeExtrema.lean#L372).

At half cutoff three, let \(L\) be the length of the latest nontrivial
row on \(n\) vertices. For each consecutive comparison of that row and
each outside vertex, at least one of the two comparisons in the detour
is absent. The candidates for different consecutive comparisons and outside
vertices are distinct. For simple rows of lengths \(\ell_i\), this gives
\(\sum_i \binom{\ell_i}{2}+(L-1)(n-L)\le n(n-1)\).
[Exact comparison count](OnlineReachabilityPreservers/HalfLatestRowComparisons.lean#L69)
· [Missing detour](OnlineReachabilityPreservers/HalfLatestRowComparisons.lean#L92)
· [Latest-row bound](OnlineReachabilityPreservers/HalfLatestRowComparisons.lean#L118).

For the remaining case of the half upper bound, suppose a row spans the
vertices and every directed comparison occurs. For three vertices in the
spanning row's order, the reverse comparisons must share one row. With
three distinct reverse rows, the last-arc rule gives opposite arrival
requirements on two of them. The reverse comparison of the spanning row's
endpoints therefore belongs to a second spanning row. Every other row has
length at most one, since the two spanning rows supply both directions of
every comparison.
[Reverse triangle](OnlineReachabilityPreservers/HalfSaturatedComparisons.lean#L16)
· [Second spanning row](OnlineReachabilityPreservers/HalfSaturatedComparisons.lean#L69)
· [Other rows are short](OnlineReachabilityPreservers/HalfSaturatedComparisons.lean#L47).

The cited Bridge Girth construction is ordered by slope. All-arcs-earlier
exclusion holds on every rectangular lattice in the construction. The
three-layer example has a half-3-bridge, so the construction leaves the
half-bridge-free benchmark in the literal Lemma 39 unresolved.
[Generic lattice proof](OnlineReachabilityPreservers/OrderedLatticeBridgeAudit.lean#L45)
· [Three-layer example](OnlineReachabilityPreservers/OrderedLatticeBridgeAudit.lean#L139).

At diagonal-scale budgets, Theorem 38 gives one constant \(K\) with upper
bound \(Km^{13/10}\) whenever both budgets are at most \(m\). The cited
all-arcs-earlier convention allows \(t^3\) distinct nonempty lattice rows
of length \(t+1\) on \(2(t+1)t^2\) vertices. The lattice uses slopes
zero through \(t-1\), which shift to one through \(t\) by adding the
layer to the height. At those budgets its mass is at least a constant
times \(t^{1/10}\) times every half-four-free mass. The comparison holds
against families at or below each
budget, including repeated and empty indexed rows. This establishes an
unbounded gap between the ordered-girth and last-arc conventions. The
literal full-versus-half comparison from Lemma 39 remains open in general.

[Diagonal upper bound](OnlineReachabilityPreservers/OrderedLatticeAsymptoticGap.lean#L14)
· [Distinct lattice rows](OnlineReachabilityPreservers/OrderedLatticeAsymptoticGap.lean#L55)
· [Polynomial gap](OnlineReachabilityPreservers/OrderedLatticeAsymptoticGap.lean#L70)
· [Unbounded gap](OnlineReachabilityPreservers/OrderedLatticeAsymptoticGap.lean#L129).

With at least three layers, four slopes and three starts, every reordering
of the complete slope lattice contains a half-three bridge. The slope-one
and slope-two lines that meet at layer two are each the river of a full
three-bridge whose last arc is the other line. The slope-zero and slope-three
first arcs give the two conflicting ordering constraints.
[Obstruction for every arrival order](OnlineReachabilityPreservers/OrderedLatticeBridgeAudit.lean#L160).

The same polynomial gap holds with Theorem 29's heights and positive slopes
at \(n=2\ell^3, p=\ell^3\). The code translates each height by its layer
index. On the actual lines the height is the start plus the layer index
times the positive slope, within \(2\ell^2\) heights. The bijection preserves
all comparisons and row labels. Each of the \(\ell^3\) distinct nonempty
lines has length \(\ell\). There is one constant for the comparison against
every half-four-free family within both budgets, for every \(\ell\ge1\).
[Height translation](OnlineReachabilityPreservers/PositiveSlopeLattice.lean#L17)
· [Line coordinates](OnlineReachabilityPreservers/PositiveSlopeLattice.lean#L31)
· [Gap at the cited dimensions](OnlineReachabilityPreservers/PositiveSlopeLattice.lean#L68).

The last-arc half and full extrema are within a fixed factor in two
budget regimes. For positive \(n,p\), cutoff \(k\ge2\), and an integer
\(a\ge3\), assume \(2n(n-1)\le a(a-1)p\) or both \(k\ge3\) and
\(p(p-1)\le a(a-3)n\). The length and degree moment bounds give
\(H(n,p,k)\le a\max(n,p)\). The full maximum is at least both budgets,
so \(H(n,p,k)\le a\beta(n,p,k)\). Full exclusion also gives
\(\beta(n,p,k)\le H(n,p,k)\). This works for the indexed extrema and,
when the full exact counts are feasible, the literal distinct nonempty
extrema. A fixed nonnegative integer bound \(C\) on \(n(n-1)/p\)
or on \(p(p-1)/n\) in the corresponding regime permits \(a=C+3\).
[Budget ratios](OnlineReachabilityPreservers/UnbalancedBridgeExtrema.lean#L19)
· [Half mass bound](OnlineReachabilityPreservers/UnbalancedBridgeExtrema.lean#L38)
· [Indexed comparison](OnlineReachabilityPreservers/UnbalancedBridgeExtrema.lean#L59)
· [Literal exact-count comparison](OnlineReachabilityPreservers/UnbalancedBridgeExtrema.lean#L75).

At cutoffs through two the half and full exclusions coincide for every
family of simple rows. At any input cutoff of at least two, literal half
feasibility supplies distinct nonempty full-free rows within both budgets at
every cutoff. A spanning row suffices when \(p\le n\). Otherwise the first
two vertices of each nonsingleton row and the original singletons form a
distinct half-free family with mean length at most two. Its mass is at
least \(p\), and the short-row construction yields a full witness of mass
at least \(\max(n,p)/8\). With either unbalanced-budget inequality above,
the full witness has mass at least \(H(n,p,k)/(8a)\) at a literal half
maximum. This comparison uses a full witness with at most the given
budgets and needs only half feasibility.
[Equivalence through two](OnlineReachabilityPreservers/LiteralFullBridgeBudget.lean#L12)
· [Full witness from half feasibility](OnlineReachabilityPreservers/LiteralFullBridgeBudget.lean#L24)
· [Unbalanced-budget comparison](OnlineReachabilityPreservers/LiteralFullBridgeBudget.lean#L98).

With positive budgets and \(k\ge2\), a literal half-free input of mass
\(n\le M\le8\max(n,p)\) has one literal output that excludes full bridges
at every size and meets all four original-average caps. The output mass is
in \([M/8,M]\) and its counts are at most \(n,p\). At the literal half
maximum, the mass bound follows from \(\min(n,p)\le8\), \(n(n-1)\le28p\),
or both \(k\ge3\) and \(p(p-1)\le40n\), with only literal half feasibility
at the exact counts. These cases give Lemma 39 with its printed half
benchmark and caps at the starting averages.
[Simultaneous full witness](OnlineReachabilityPreservers/LiteralFrozenFullLowMass.lean#L13)
· [Literal extremal witness](OnlineReachabilityPreservers/LiteralFrozenFullLowMass.lean#L51).

For every positive pair of budgets and \(k\ge4\), Lean proves
\(H(n,p,k)\le Cn^{7/50+\varepsilon(n)}\beta_\infty(n,p)\) in the indexed
convention, with one constant \(C\) and nonnegative \(\varepsilon(n)\to0\).
Here \(\beta_\infty\) excludes full bridges at all sizes. Through the
independence upper direction, the three lattice lower bounds give full
mass of order at least the largest of \(n^{2/3}p^{1/2}\),
\(n^{1/2}p^{2/3}\), and \(n^{2/5}p^{3/4}\) in the range \(n\ge2\),
\(p\le n^2\). The comparisons with the two powers of Theorem 38 use
the thresholds \(p=n\) and \(p=n^{6/5}\). The linear mass bound handles
the other budgets. For literal half input at the same cutoff, a distinct
nonempty full witness at or below both counts keeps the same power
comparison and all four caps at its own averages. The constant-factor
bound in general remains open.
[Indexed power comparison](OnlineReachabilityPreservers/HalfFullLatticeComparison.lean#L129)
· [Literal witness and output caps](OnlineReachabilityPreservers/HalfFullLatticeComparison.lean#L213).

At full cutoff three, a distinct nonempty simple family with exactly \(p\) rows
on \(n\) available vertex labels exists precisely when
\(p\le n+2\lfloor n/2\rfloor\lceil n/2\rceil\). Any larger full cutoff has
the same upper bound. The first steps of the longer rows are distinct
and have no transitive triangle. Balanced bipartite steps in both
directions and singleton rows attain the capacity at cutoff three.
[First-step count](OnlineReachabilityPreservers/FullThreeLiteralFeasibility.lean#L178)
· [Exact cutoff-three feasibility](OnlineReachabilityPreservers/FullThreeLiteralFeasibility.lean#L313).

At half cutoff at least three, the same upper bound applies to the
exact row count. Use every consecutive pair of vertices in each simple
row. No comparison can occur in two rows. In a transitive triangle of
adjacent comparisons the shortcut and the two detour steps belong
to distinct rows. Half exclusion forces the shortcut to arrive before
the last step. Thus the two endpoints of a reciprocal pair cannot have
a common out-neighbor. In the reciprocal-pair deletion, each other vertex
has at most two directed links to the deleted pair. Induction gives
the balanced bidirectional bound on the count of all consecutive
comparisons. For nonempty indexed rows, this is a bound on \(M-p\).
For distinct literal rows it also bounds the number of nonsingletons.
The full-three construction attains the same exact row capacity and
proves the converse for half cutoff three.
[Directed bound](OnlineReachabilityPreservers/HalfThreeLiteralCapacity.lean#L147)
· [Triangle arrival order](OnlineReachabilityPreservers/HalfThreeLiteralCapacity.lean#L225)
· [Mass bound](OnlineReachabilityPreservers/HalfThreeLiteralCapacity.lean#L318)
· [Literal row bound from cutoff three](OnlineReachabilityPreservers/HalfThreeLiteralCapacity.lean#L363)
· [Exact half-three feasibility](OnlineReachabilityPreservers/HalfThreeLiteralCapacity.lean#L374).

At half cutoff at least four, a three-step detour of consecutive
comparisons gives a river-before-final-row constraint when the reverse
middle step or the specified cross step is also present. The latter
edges rule out a shared first and last row by requiring a comparison
to be consecutive across a gap. Adjacent repeated rows can be
contracted while preserving the final label. The constraints rule out
opposite three-step detours and a directed cross cycle with the two
specified pair edges. Two disjoint reciprocal pairs consequently
have at most three consecutive comparisons between them.
[Three-step arrival order](OnlineReachabilityPreservers/HalfFourAdjacentObstructions.lean#L26)
· [Opposite detours](OnlineReachabilityPreservers/HalfFourAdjacentObstructions.lean#L98)
· [Cross cycle](OnlineReachabilityPreservers/HalfFourAdjacentObstructions.lean#L121)
· [At most three cross edges](OnlineReachabilityPreservers/HalfFourAdjacentObstructions.lean#L207).

The cross bound sharpens the global count. Delete the endpoints of a
reciprocal pair. With no reciprocal pair left, the remaining directed
edges inject into the unordered pairs. The two vertices of a second
reciprocal pair contribute at most three cross links, saving one from
their allowance of four. Induction gives at most \(\binom n2+1\) consecutive
steps at every half cutoff of at least four. The literal row count is
at most \(n+\binom n2+1\), and the mass above the nonempty row count
is at most \(\binom n2+1\).
[Directed count](OnlineReachabilityPreservers/HalfFourLiteralCapacity.lean#L32)
· [Consecutive-step count](OnlineReachabilityPreservers/HalfFourLiteralCapacity.lean#L101)
· [Mass bound](OnlineReachabilityPreservers/HalfFourLiteralCapacity.lean#L118)
· [Literal count at cutoffs at least four](OnlineReachabilityPreservers/HalfFourLiteralCapacity.lean#L129).

For \(n\ge2\), one family attains the cutoff-four bound and excludes
half bridges of every size. Take every increasing pair and every
singleton, and add the reverse of the pair of highest
vertices. Order the rows lexicographically by their endpoint labels.
Identify the two highest vertices with the same rank. Every step
weakly increases rank, and the first step from any lower vertex
strictly increases it. A detour with at least two steps from a lower
vertex therefore has a later final row. A detour of at least two
steps from either highest vertex would have to repeat a vertex.
Keeping an initial segment
gives every smaller row count. Thus for \(n\ge2\) the exact literal
capacity is \(n+\binom n2+1\) at every half cutoff at least four, and
for \(n\le1\) it is \(n\). At the saturated count with \(n\ge2\),
every feasible family has mass \(n+2(\binom n2+1)\).
[Rank proof](OnlineReachabilityPreservers/HalfAllLiteralCapacity.lean#L105)
· [Row count of the construction](OnlineReachabilityPreservers/HalfAllLiteralCapacity.lean#L167)
· [Exact feasibility from cutoff four](OnlineReachabilityPreservers/HalfAllLiteralCapacity.lean#L252)
· [All-size feasibility](OnlineReachabilityPreservers/HalfAllLiteralCapacity.lean#L272)
· [Saturated mass](OnlineReachabilityPreservers/HalfAllLiteralCapacity.lean#L283).

At the saturated half budget \(p=n+\binom n2+1\), the literal half mass
is exactly \(n^2+2\) for \(n\ge2\) at half cutoffs of at least four.
A literal witness with \(v\) vertices and \(q\) rows excludes full bridges
of every size if its full cutoff is at least \(\min(v,q)\). Its row
capacity is at most \(n+\lfloor n^2/4\rfloor\)
for large \(n\). Adding the uniform subquadratic mass of long rows
bounds the full mass by \((1/2+\varepsilon)n^2\) for large enough
\(n\). The one-way square bipartite witness on \(2\lfloor n/2\rfloor\)
vertices has degree \(\lfloor n/2\rfloor\), row length two, and
mass at least \((1/2-\varepsilon)n^2\). It fits both original budgets
and meets all four original-average caps. In particular, at full
cutoffs covering \(n\), the best literal full mass is asymptotically
one half of the saturated half mass.
[Full mass upper bound](OnlineReachabilityPreservers/SaturatedLiteralHalfFull.lean#L16)
· [Original-average pair witness](OnlineReachabilityPreservers/SaturatedLiteralHalfFull.lean#L66)
· [Joint comparison](OnlineReachabilityPreservers/SaturatedLiteralHalfFull.lean#L150).

At full cutoff four, arrange \(3\lfloor n/3\rfloor\) vertices in three
equal layers and take one ordered pair from each vertex to each vertex
in the next layer, cyclically. A one-step row advances one layer. A
two- or three-step detour reaches a layer different from the river's
target layer. Every point has
degree \(2\lfloor n/3\rfloor\) and every row has length two. For large \(n\)
the resulting mass is at least \((2/3-\varepsilon)n^2\), within both
saturated half budgets and all four original-average caps.
[Bridge exclusion](OnlineReachabilityPreservers/SaturatedLiteralFullFourLower.lean#L70)
· [Vertex degree](OnlineReachabilityPreservers/SaturatedLiteralFullFourLower.lean#L96)
· [Exact mass](OnlineReachabilityPreservers/SaturatedLiteralFullFourLower.lean#L142)
· [Cyclic pair witness with original caps](OnlineReachabilityPreservers/SaturatedLiteralFullFourLower.lean#L149).

In a literal full-four-free family, take the first comparison of each
row of length at least two. Their undirected shadow has no four-clique. Four
mutually adjacent vertices would force a transitive triangle. The
reciprocal arcs give a graph in which any two vertices have at most one
common neighbor, since two common neighbors give a full four-bridge.
Turán's bound on the shadow and the subquadratic bound on the reciprocal
edges give at most \((1/3+o(1))n^2\) rows. Rows of length at least three contribute
\(o(n^2)\) mass. With the cyclic construction, this proves that at full
cutoff four the best literal full mass is asymptotically two thirds of
the exact saturated half mass \(M=n^2+2\).
[Row-count bound](OnlineReachabilityPreservers/SaturatedLiteralFullFour.lean#L241)
· [Uniform full mass upper bound](OnlineReachabilityPreservers/SaturatedLiteralFullFour.lean#L280)
· [Sharp comparison to the exact half mass](OnlineReachabilityPreservers/SaturatedLiteralFullFour.lean#L321).

At every full cutoff of at least five, the first-comparison shadow
omits the complete tripartite graph with two vertices per part. An
orientation of one edge fixes the directions in its cross triangles
because a transitive triangle is forbidden. Two vertices in each of
the first two parts and one in the third then give a four-step chain
and a shortcut on five distinct row labels. Erdős–Stone and deletion
of minimum-degree vertices bound the shadow by \((1/4+o(1))n^2\)
edges. The reciprocal edges and the mass of rows of length at least
three contribute lower-order terms. The one-way bipartite witness
works at all cutoffs, so the optimal ratio to the exact saturated
half mass tends to one half as the budgets grow, uniformly over full cutoffs of at least five.
[Quarter-square row bound](OnlineReachabilityPreservers/SaturatedLiteralFullFive.lean#L155)
· [Uniform full mass upper bound](OnlineReachabilityPreservers/SaturatedLiteralFullFive.lean#L200)
· [Sharp comparison from cutoff five](OnlineReachabilityPreservers/SaturatedLiteralFullFive.lean#L218).

At full cutoff three, both orientations of every pair between two equal
layers give a witness on \(2\lfloor n/2\rfloor\) vertices. A two-step
detour returns to its starting layer. Each row goes to the other
layer. Every vertex has degree \(2\lfloor n/2\rfloor\) and every row
has length two. The mass is \(4\lfloor n/2\rfloor^2\). The witness
meets both original budgets and all four starting-average caps. The
full-three row bound and the subquadratic mass of rows of length at
least three give the matching upper bound. At the saturated literal
half budget, the optimal full-three mass divided by \(M=n^2+2\) tends
to one.
[Opposite pair exclusion](OnlineReachabilityPreservers/SaturatedLiteralFullThree.lean#L39)
· [Exact degree](OnlineReachabilityPreservers/SaturatedLiteralFullThree.lean#L58)
· [Exact mass](OnlineReachabilityPreservers/SaturatedLiteralFullThree.lean#L101)
· [Witness with original caps](OnlineReachabilityPreservers/SaturatedLiteralFullThree.lean#L109)
· [Uniform full mass upper bound](OnlineReachabilityPreservers/SaturatedLiteralFullThree.lean#L195)
· [Sharp comparison at cutoff three](OnlineReachabilityPreservers/SaturatedLiteralFullThree.lean#L230).




The cutoff-three capacity supplies a literal family of mass \(p\) within
both budgets with full exclusion at every size. Its ordered pairs all go
across the balanced parts in one direction, and it also uses singleton
rows. At full cutoff \(k\ge3\), for \(q=\min(n,p)\) and input mass \(M\),
restrict one support and keep its distinct longer rows, or use this
family of mass \(p\). The larger mass \(W\) satisfies
\(\min(k,q)M\le2qW\) and \(W\le M\). When \(p\le n\), keeping whole original
rows gives \(\min(k,q)M\le qW\). These comparisons preserve both budgets,
literal nonempty distinct rows, and full exclusion at all sizes.
[Mass \(p\) construction](OnlineReachabilityPreservers/FullThreeLiteralFeasibility.lean#L398)
· [All-size mass comparison](OnlineReachabilityPreservers/LiteralFullCutoffComparison.lean#L78)
· [Whole-row comparison](OnlineReachabilityPreservers/LiteralFullCutoffComparison.lean#L13).

At full exclusion of all sizes, the exact domain has
\(p\le n+\max(2(n-1),\lfloor n^2/4\rfloor)\) for \(n\ge1\), and \(p=0\)
for \(n=0\). It is also the domain at every full cutoff covering at least
one whole budget. The selected first arcs have no substitute routes
within the graph they form. With \(c\)
strongly connected components, two connector forests account for at most
\(2(n-c)\) arcs. The condensation is acyclic and has no transitive
triangle, so its underlying graph contributes at most
\(\lfloor c^2/4\rfloor\) arcs. The bidirectional star and the one-way
balanced bipartite construction attain the two alternatives with all
singletons available. This gives exact feasibility under full exclusion.
[First-arc representation](OnlineReachabilityPreservers/FullThreeLiteralFeasibility.lean#L118)
· [Detour exclusion](OnlineReachabilityPreservers/AllSizeLiteralFeasibility.lean#L16)
· [Arc bound](OnlineReachabilityPreservers/EssentialArcCount.lean#L173)
· [Exact all-size feasibility](OnlineReachabilityPreservers/AllSizeLiteralFeasibility.lean#L112)
· [Finite cutoff covering a budget](OnlineReachabilityPreservers/AllSizeLiteralFeasibility.lean#L137).

For every full cutoff at least three, the number and incidence mass of
simple indexed rows of length at least three are both \(o(n^2)\), uniformly in the row
budget. The first three vertices define edge-disjoint triangles on
three copies of the vertex set. Full-two and full-three exclusion give
exactly those triangles. Triangle removal controls their number,
and the squared-length bound and Cauchy–Schwarz control their mass.
Hence the total incidence mass is at most \(2p+o(n^2)\).
[Long-row count](OnlineReachabilityPreservers/FullThreeLongRows.lean#L89)
· [Long-row incidence mass](OnlineReachabilityPreservers/FullThreeLongRows.lean#L173)
· [Total incidence mass](OnlineReachabilityPreservers/FullThreeLongRows.lean#L198).

At \(p\le\lfloor n^2/4\rfloor\), a one-way bipartite family of exactly
\(p\) distinct pairs gives mass \(2p\) and excludes full bridges at every
size. Thus the literal and indexed full extrema are between \(2p\)
and \(2p+o(n^2)\) for all \(k\ge3\) in this range. The long-mass bound
extends uniformly over smaller vertex budgets \(v\le n\). If \(M>8p\)
and \(M\ge\eta n^2\), the original lower cap \(M/(4p)\) requires every
output row to be long. For each fixed \(\eta>0\) and positive integer
\(r\), the resulting full incidence mass is below \(M/r\) for large
enough \(n\), independently of the output row count. The half-side
density bound below rules out these inputs at unbounded vertex budgets.
[Uniform bound](OnlineReachabilityPreservers/FullThreeFrozenMassAudit.lean#L13)
· [Conditional obstruction](OnlineReachabilityPreservers/FullThreeFrozenMassAudit.lean#L35)
· [Pair-capacity sharpness](OnlineReachabilityPreservers/FullThreeFrozenMassAudit.lean#L70).

The full-three mass of rows of length at least three is also
\(o(n\sqrt p)\) as \(p\) grows, uniformly in the vertex count and over
every output budget at most \((n,p)\). On three tagged copies of the
vertices each row contributes a complete tripartite block of side
\(\lfloor L/3\rfloor\). All triangles belong to one row, and the cyclic
addition construction packs a squared side length of edge-disjoint
triangles per row. Triangle removal controls the squared third widths
when all rows are at most a sufficiently small fraction of \(n\), and
thus the squared lengths of the rows of length at least three. Rows
above the fraction add \(O(n)\) mass. For \(M>8p\) and \(M\ge\eta n\sqrt p\), all full
witnesses through size three satisfying the original lower length cap
have mass below \(M/r\) at sufficiently large \(p\), for fixed
\(\eta>0\) and positive integer \(r\). This extension of the obstruction
uses both output budgets and is conditional on the starting parameters.
The half-side density bound below also rules out these inputs at
unbounded path budgets.
[Long-row estimate](OnlineReachabilityPreservers/FullThreeBlockMass.lean#L278)
· [Uniform estimate](OnlineReachabilityPreservers/FullThreeBlockMass.lean#L361)
· [Stronger lower-cap obstruction](OnlineReachabilityPreservers/FullThreeBlockMass.lean#L389).

For any half cutoff \(k\ge3\), the first triples of long rows give
edge-disjoint positive matchings in the bipartite first-to-middle graph,
one matching per last vertex. The three parts each use at most the
original vertex budget. Conversely, a family of positive matchings with
disjoint edges gives distinct simple length-three rows with all-size
half exclusion on the disjoint union of the parts. For fixed final
vertex, an unmatched edge between two matched endpoints forces the
left endpoint's row to precede the right endpoint's row. Existence of
an order meeting the constraints is equivalent to existence of the
positive weights.
The result concerns the count of rows of length at least three.
[Arbitrary half input](OnlineReachabilityPreservers/PositiveMatchingHalfRows.lean#L308)
· [Weights from the arrival order](OnlineReachabilityPreservers/PositiveMatchingHalfRows.lean#L195)
· [All-size half construction](OnlineReachabilityPreservers/PositiveMatchingHalfRows.lean#L138).

A quadratic shift construction supplies many such matchings. Use all
\(N^d\) shift vectors with coordinates in \(\{0,\ldots,N-1\}\).
For the source \((x,z)\) use the inner box of size \(dN^{d+2}\);
the target for shift \(a\) is \((x+a,z+\|a\|^2)\) in the outer
box. For a candidate label \(c\), the two endpoint weights on an
edge of shift \(a\) sum to \(1-2\|a-c\|^2\), positive exactly
at \(a=c\). Every fiber has the same cardinality and the fibers are
pairwise edge-disjoint. The tagged half family has
\(p=dN^{2d+2}\) distinct rows of length three, with half exclusion
at every cutoff. At fixed positive \(d\), the ambient vertex budget is of
order \(N^{d+2}\), so its mass is at least a constant times
\(n^{2-2/(d+2)}\) along this sequence. Here \(M=3p\).
[Positive shift matching fibers](OnlineReachabilityPreservers/QuadraticShiftHalfRows.lean#L182)
· [Exact half witness](OnlineReachabilityPreservers/QuadraticShiftHalfRows.lean#L200)
· [Integer-power mass bound](OnlineReachabilityPreservers/QuadraticShiftHalfRows.lean#L237).

The entire long mass admits the same reduction up to a factor of five.
Splitting into all complete contiguous triples and preserving parent
order keeps the size-three exclusions. For row lengths \(L_i\), there
are exactly \(\sum_i\lfloor L_i/3\rfloor\) triples. The half case gives
disjoint positive matching fibers and the full case gives edge-disjoint
triangles with no accidental triangle. The latter is the induced
matching setting of Bridge Girth v4 Theorem 81. If a half family had
\(M\ge\eta n^2\) and \(M>8p\), its triples would give at least
\(\eta n/8\) positive matching fibers of size at least \(\eta n/8\).
The regularity argument below bounds the total mass of such fibers.
[Half long-mass reduction](OnlineReachabilityPreservers/ThreeBlockMatchingReduction.lean#L66)
· [Full long-mass reduction](OnlineReachabilityPreservers/ThreeBlockMatchingReduction.lean#L81)
· [Linear fiber sizes](OnlineReachabilityPreservers/ThreeBlockMatchingReduction.lean#L143).

For any \(\varepsilon>0\) and sufficiently large \(n\), positive matching
families on two \(n\)-vertex sides with at most \(n\) colors have at most
\(\varepsilon n^2\) edges. Sort each color by left weight with distinct
tie-breaking indices. A backwards cross edge between distinct matches
would have positive weight for that color and violate its matching
property. Apply Szemerédi regularity to the underlying bipartite graph.
An edge in a retained dense regular pair must have either fewer than
\(\lceil\delta|U|\rceil\) later matching edges on its left part \(U\) or
fewer than \(\lceil\delta|W|\rceil\) earlier matching edges on its right
part \(W\). Otherwise the two endpoint subsets form a forbidden empty
rectangle. The count charges each extreme set once per part.
For arbitrary simple half input at cutoffs of at least three, the
entire long-row incidence mass is therefore \(o(n^2)\), with the
threshold uniform in the row budget. If \(M>8p\), then \(M=o(n^2)\) as
\(n\) grows, and \(M=o(n\sqrt p)\) as \(p\) grows, uniformly in \(n\).
The second assertion uses the necessary path density below and
\(p\le n^2\) from the pair bound. Both conditional counterexample regimes
above are now excluded. The general constant-factor comparison in
the literal Lemma 39 remains open.
[Matching density](OnlineReachabilityPreservers/PositiveMatchingDensity.lean#L174)
· [Long-row mass](OnlineReachabilityPreservers/PositiveMatchingDensity.lean#L249)
· [Total mass](OnlineReachabilityPreservers/PositiveMatchingDensity.lean#L275)
· [Large vertex budgets](OnlineReachabilityPreservers/PositiveMatchingDensity.lean#L288)
· [Large path budgets](OnlineReachabilityPreservers/PositiveMatchingDensity.lean#L301).

For any fixed positive density threshold \(\delta\) and error
\(\varepsilon\), \(p\ge\delta n^2\) gives half mass at most
\((2+\varepsilon)p\) for simple indexed input and sufficiently large \(n\), uniformly over
half cutoffs at least three. With \(p\le\lfloor n^2/4\rfloor\), the
all-size full-free system of \(p\) distinct two-vertex rows has exact
mass \(2p\). Every simple indexed half input has mass at most
\((1+\varepsilon)2p\), using the error \(2\varepsilon\) in the half bound. For the
original-average version of the literal Lemma 39, positive quadratic
path density alone gives \(M\le3p\) at any feasible exact-count half
maximum and sufficiently large \(n\). The low-mass construction yields
distinct nonempty simple rows within both budgets, with mass in
\([M/8,M]\), the four original caps, and full exclusion at every size.
[Relative mass bound](OnlineReachabilityPreservers/DensePathBudgetFrozenFull.lean#L14)
· [Pair-capacity comparison](OnlineReachabilityPreservers/DensePathBudgetFrozenFull.lean#L29)
· [Literal frozen comparison](OnlineReachabilityPreservers/DensePathBudgetFrozenFull.lean#L51).

At any fixed positive quadratic row density, every distinct nonempty
simple family excluding half bridges through at least size three has
mass within \(\varepsilon n^2\) of \(2p\) for sufficiently large \(n\).
Within the same budgets, the optimal literal full mass at every cutoff
of at least five is within \(\varepsilon n^2\) of
\(2\min(p,n^2/4)\). Use a union of cyclic perfect matchings between two
layers of width \(\lfloor n/2\rfloor\), all directed from the first
layer to the second. Keep only whole matchings to make every retained
vertex degree equal. The resulting distinct nonempty witness excludes
all full bridges, has mass at most the starting mass, and meets all four
original-average caps. The matching upper bound holds at any row budget.
[Cyclic pair rows](OnlineReachabilityPreservers/QuadraticPathBudgetFullFive.lean#L24)
· [Full exclusion at every cutoff](OnlineReachabilityPreservers/QuadraticPathBudgetFullFive.lean#L54)
· [Exact degrees](OnlineReachabilityPreservers/QuadraticPathBudgetFullFive.lean#L74)
· [Exact incidence mass](OnlineReachabilityPreservers/QuadraticPathBudgetFullFive.lean#L123)
· [Finite witness with original caps](OnlineReachabilityPreservers/QuadraticPathBudgetFullFive.lean#L131)
· [Upper bound at any row budget](OnlineReachabilityPreservers/QuadraticPathBudgetFullFive.lean#L232)
· [Sharp comparison at positive quadratic density](OnlineReachabilityPreservers/QuadraticPathBudgetFullFive.lean#L293).

In simple indexed half input at any cutoff at least three, the mass of
rows of length at least three is \(o(n\sqrt p)\) as the path budget grows.
The threshold is uniform in \(n\) and in the cutoff. Restrict to just
those rows with the original order. Their count \(p'\) is at most \(n^2\)
by comparison uniqueness, and is at least \(\eta\sqrt p\) if they carry
mass \(\eta n\sqrt p\). The upstream bound then gives \(p'\ge\delta n^2\)
for a positive \(\delta\) depending on \(\eta\). The regularity estimate bounds their mass by \(2p'+o(n^2)\),
while each retained row has length at least three. The result gives
an \(\eta n\sqrt p+C_\eta n\) bound at all budgets and an
\(\eta n\sqrt p\) bound within all smaller budgets for sufficiently large
outer \(p\). Adding the short rows yields total \(2p+o(n\sqrt p)\).
[Large path budget](OnlineReachabilityPreservers/HalfThreeLongMassScale.lean#L13)
· [Uniform bound with a linear term](OnlineReachabilityPreservers/HalfThreeLongMassScale.lean#L87)
· [Both smaller budgets](OnlineReachabilityPreservers/HalfThreeLongMassScale.lean#L107)
· [Total half mass](OnlineReachabilityPreservers/HalfThreeLongMassScale.lean#L132).

The hexagonal grid uses integer points with \(0\le x,y\le2w-2\) and
\(w-1\le x+y\le3(w-1)\), for \(w\ge1\). Lines keep \(x\), \(y\), or \(x+y\)
fixed and are oriented respectively down, right, and up-left. Distinct
rows sharing a corner have different orientations. An arc with both
river endpoints must have its direction, and the other two directions
cannot form a two-step detour in the river direction. Every vertex lies
on one line from each family. This gives exactly \(3(2w-1)\) indexed rows,
length in \([w,2w-1]\), vertex budget at most \((2w-1)^2\), and mass
three times the vertex count. Full exclusion holds through size three.
[Grid definition](OnlineReachabilityPreservers/FullThreeHexGrid.lean#L29)
· [Full-three proof](OnlineReachabilityPreservers/FullThreeHexGrid.lean#L117)
· [Degree three](OnlineReachabilityPreservers/FullThreeHexGrid.lean#L137)
· [Line lengths](OnlineReachabilityPreservers/FullThreeHexGrid.lean#L177)
· [Exact mass](OnlineReachabilityPreservers/FullThreeHexGrid.lean#L261).

At cutoff three, the original-average form of the literal Lemma 39
holds for \(0<p\), \(8p\le n\), and \(p(p-1)\le108n\), when an exact
literal half family is feasible. For its maximum \(M\), if \(M\le8n\),
use the low-mass literal witness. Otherwise the half degree moment
implies \(p^2>40n\) and \(M\le12n\). Use width \(w=\lceil M/(4p)\rceil\).
The moment and budget bounds yield \((2w-1)^2\le n\) and
\(3(2w-1)\le p\). Pack disjoint grid copies up to the smaller capacity.
The retained mass is in \([M/8,M]\), all four starting-average caps
hold, and the output rows are distinct, nonempty and simple. The
regular-copy argument works for any full-three-free seed family with
uniform degree, the prescribed length range, and the stated budget
and original-mass inequalities.
[Moment estimate](OnlineReachabilityPreservers/FullThreeHexGridCleaning.lean#L14)
· [Disjoint regular copies](OnlineReachabilityPreservers/FullThreeHexGridCleaning.lean#L69)
· [Hexagonal witness](OnlineReachabilityPreservers/FullThreeHexGridCleaning.lean#L173)
· [Literal Lemma 39 in this range](OnlineReachabilityPreservers/FullThreeHexGridCleaning.lean#L186).

The square grid lists every horizontal and vertical line of \([w]^2\)
in both directions. One step with the same endpoints as a river
determines the same axis, line and direction. A two-step detour would
have to stay on the river's axis, since one perpendicular step cannot
cancel and two perpendicular steps cannot change the river coordinate.
All three rows would then lie on the same line, which has only two
orientations. Thus the \(4w\) indexed rows are full-three-free, have
length \(w\), and give degree four at each of \(w^2\) vertices. If
\(w\ge2\), take the first two values of each coordinate. Each of the
eight oriented sides has a three-step detour through the other three
sides. Their relative vertex orders agree with the wider rows. With
the latest of these eight rows as river, this is a half-four bridge
for every arrival permutation.

For \(0<p\le n\) and \(p(p-1)\le208n\), a feasible exact literal
half-three maximum has mass \(M\le16n\) by the half degree moment.
When \(M>8n\), it also has \(p^2>40n\). The ceiling width
\(w=\lceil M/(4p)\rceil\) obeys \(pw\le5n\), so one square fits
both budgets. Its disjoint copies, or the low-mass witness when
\(M\le8n\), give distinct nonempty simple rows through full cutoff
three with mass in \([M/8,M]\) and the four original-average caps.
[Full-three proof](OnlineReachabilityPreservers/FullThreeSquareGrid.lean#L86)
· [Half-four at width two](OnlineReachabilityPreservers/FullThreeSquareGrid.lean#L132)
· [Half-four in every arrival order at widths at least two](OnlineReachabilityPreservers/FullThreeSquareGrid.lean#L316)
· [Degree four](OnlineReachabilityPreservers/FullThreeSquareGrid.lean#L165)
· [Witness at prescribed mass](OnlineReachabilityPreservers/FullThreeSquareGrid.lean#L188)
· [Literal comparison at the maximum](OnlineReachabilityPreservers/FullThreeSquareGrid.lean#L222).

At every half cutoff \(k\ge3\), simple indexed families have
\(M\le8(n+p)\) or \(M^3\le1024(np)^2\), hence mass
\(O((np)^{2/3}+n+p)\). Later branches cannot share an upstream vertex
before their respective intersections with the base row. After
pruning to unique intersections, count incidences with both large
arrival rank at the vertex and large position in the row. Each such
incidence specifies several earlier bases and upstream vertices, and
each resulting pair has a unique source. This gives the bound directly
for locally ordered rows. For fixed \(\eta>0\), if a half input at
large \(p\) has \(M\ge\eta n\sqrt p\), it has \(p\ge\delta n^2\) for a
constant \(\delta>0\) depending only on \(\eta\). This identifies the
path-density regime required by the \(n\sqrt p\)-scale obstruction.
[Mass estimate](OnlineReachabilityPreservers/HalfThreeUpstreamMass.lean#L347)
· [Necessary density](OnlineReachabilityPreservers/HalfThreeUpstreamMass.lean#L378).

At positive budgets \(n\le Cp\) and \(p\le Cn\) for a fixed
\(C\ge1\), Lemma 39 with its literal \(H\) benchmark holds at cutoff
three with the four caps at the witness's own averages. A finite-field
line family gives a literal full-three witness with both budgets and
mass between \(M/[16(8C)^2]\) and \(M\) for any positive-mass simple
half input excluding through size three. Every line has \(q\) points and each vertex lies on
exactly \(q\) lines. There are no repeated lines and no size-three
incidence cycle by Vandermonde independence. The construction uses a
power of two \(q\) with \(q^3\le\min(n,p)\) and \(q^4\le M\) when the
smaller budget is at least eight and \(M\ge16\). Either side fixes the
scale. The remaining positive-mass cases use one row on \(\min(n,M)\)
vertices. The result applies at the literal half maximum whenever
the exact positive literal budgets are feasible.
[Regular field family](OnlineReachabilityPreservers/WengerThreeRows.lean#L128)
· [Comparable-budget Lemma 39 case](OnlineReachabilityPreservers/WengerThreeRows.lean#L242).

For positive budgets and any half cutoff at least three, counting all
thresholds together improves the mass estimate to
\((M-2(n+p))_+^3\le48(np)^2\). The shifted estimate gives an exact
starting-average case of the literal Lemma 39 at \(n=p=q^3\), for a
finite field of order \(q\ge11\), with cutoff three. The literal half
maximum exists and satisfies \(q^4\le M\le4q^4\). Use the field family
on the same exact budgets. Its degrees and lengths are all \(q\),
between a quarter and four times the starting averages \(M/q^3\).
Its mass is \(q^4\) and lies in \([M/4,M]\).
[Refined half bound](OnlineReachabilityPreservers/HalfThreeUpstreamMass.lean#L324)
· [Literal frozen case at the half maximum](OnlineReachabilityPreservers/FrozenWengerThree.lean#L90).

The same exact-budget witness covers all finite field orders \(q\).
For \(q\ge5\), the latest-hit estimate uses \(4n+p\le q^4\) and
\((np)^2=(q^4)^3\) at \(n=p=q^3\). For \(q=2,3,4\), the
pair-count quadratic and \(2q^3\le4q(4q-1)\) give
\(M\le4q^4\). This proves the cutoff-three starting-average
case at every equal field cube, with mass \(q^4\) between
\(M/4\) and \(M\).
[Half mass at every field cube](OnlineReachabilityPreservers/AllFieldCubeFrozenFullThree.lean#L14)
· [Literal witness at every field cube](OnlineReachabilityPreservers/AllFieldCubeFrozenFullThree.lean#L48).

The starting-average case of literal Lemma 39 at cutoff three also
holds for all equal budgets \(n=p\ge256^3\). Count only the latest
common vertex on the later row for each pair of intersecting rows.
Every skipped choice is charged to a different earlier incidence.
At any half cutoff at least three and each \(T\ge0\), the resulting
bound on the original mass is
\((M-\lfloor M/(T+1)\rfloor-((T+1)n+p))_+^3\le6(np)^2\).
Taking \(T=15\) and \(q=2^{\lfloor\log_8 n\rfloor}\) gives
\(M\le4nq\). The literal maximum exists, and one or two disjoint
field copies with singleton padding give \(q^4\le M\) and \(nq\le4M\).
One full-three field copy then fits both budgets, meets the four
starting-average caps, and has mass \(W=q^4\) in \([M/32,M]\).
[Latest common vertex bound](OnlineReachabilityPreservers/HalfThreeUpstreamMass.lean#L541)
· [Equal-budget literal frozen case](OnlineReachabilityPreservers/EqualBudgetFrozenFullThree.lean#L44).

The same cutoff-three conclusion covers nearby budgets
\(b=\min(n,p)\ge512^3\) and \(a=max(n,p)\) with \(64a\le65b\).
With \(q=2^{\lfloor\log_8 b\rfloor}\), the latest-common-vertex
estimate bounds every half-three-free mass by \(4bq\). Up to three
disjoint field copies fit the smaller budget, and the remaining path
labels can be filled by distinct singletons using the original vertex
budget. This supplies exact half feasibility and bounds
\(q^4\le M\) and \(aq\le4M\) at the literal maximum. One full-three
copy then lies within both budgets, has mass in \([M/32,M]\), and
satisfies all four starting-average caps.
[Half mass at nearby budgets](OnlineReachabilityPreservers/NearBudgetFrozenFullThree.lean#L13)
· [Exact singleton padding](OnlineReachabilityPreservers/ExtremalCopyBounds.lean#L272)
· [Nearby-budget literal frozen case](OnlineReachabilityPreservers/NearBudgetFrozenFullThree.lean#L71).

For \(b\ge1024^3\) and \(2a\le3b\), the cutoff-three result
retains at least \(M/16\). In a field of order \(Q\), restrict both
the layers and slope labels to width \(w\). The regular full-three
family has \(v=wQ^2\) vertices and paths, and mass \(vw\).
Choose the power-of-two field so that \(v\le b\le4v\)
and \(16b\le65w^3\). The latest-hit bound gives \(M\le4bw\).
Using \(\lfloor b/v\rfloor\) disjoint copies and distinct singleton
padding gives an exact eligible half family with mass at least
\(bw/2\), supplying the upper caps at both starting averages.
One restricted field family satisfies all four bounds at the
literal maximum and fits both budgets.
[Restricting layers and slopes](OnlineReachabilityPreservers/WengerThreeRows.lean#L478)
· [Half mass at ratio at most three halves](OnlineReachabilityPreservers/ComparableFrozenFullThree.lean#L21)
· [Starting caps at comparable large budgets](OnlineReachabilityPreservers/ComparableFrozenFullThree.lean#L124).

For \(b\ge8192^3\) and \(a\le2b\), use separate layer and slope
widths \(\ell,d\) in a field of order \(Q\). The regular full-three
family and its transpose have budgets \((\ell Q^2,dQ^2)\) and the
reverse pair, with common mass \(\ell dQ^2\).
Choose \(Q,d\) using the larger budget and leave one layer out
when selecting \(\ell\). When \(p\ge n\), a balanced two-layer
family on the reserved labels supplies the remaining short rows.
Its vertex labels are disjoint from the restricted field family. When
\(p\le n\), distinct singleton padding suffices. The latest-hit
estimate bounds the literal half maximum by both \(4bd\) and
\(4a\ell\). Together with the exact padded family, this gives all
four starting-average caps. The restricted full family fits both
budgets and has mass in \([M/16,M]\).
[Independent layer and slope widths](OnlineReachabilityPreservers/WengerThreeRows.lean#L461)
· [Half mass at ratio at most two](OnlineReachabilityPreservers/FactorTwoFrozenFullThree.lean#L44)
· [Starting caps at ratio at most two](OnlineReachabilityPreservers/FactorTwoFrozenFullThree.lean#L489).

At the same minimum budget \(8192^3\), the cutoff-three result
extends to \(5\max(n,p)\le11\min(n,p)\). The field scale is chosen
with a tighter switch between consecutive powers of two. The full
witness still meets the four caps at the literal half maximum's
starting averages, fits both original budgets, and retains at least
one sixteenth of that maximum.
[Half mass estimate at ratio eleven fifths](OnlineReachabilityPreservers/FactorTwoFrozenFullThree.lean#L71)
· [Starting caps at ratio eleven fifths](OnlineReachabilityPreservers/FactorTwoFrozenFullThree.lean#L442).

When the smaller budget is at least \(131{,}072^3\), the same
conclusion holds throughout \(2\max(n,p)\le5\min(n,p)\). The
larger minimum budget permits a sharper shifted-cube estimate,
together with the tighter switch between consecutive powers of two.
The full witness still fits both original budgets, meets all four
starting-average caps, and retains at least one sixteenth of the
literal half maximum.
[Half mass estimate at ratio five halves](OnlineReachabilityPreservers/FactorTwoFrozenFullThree.lean#L102)
· [Starting caps at ratio five halves](OnlineReachabilityPreservers/FactorTwoFrozenFullThree.lean#L466).

When the path budget is at least the vertex budget, the cutoff-three
comparison holds throughout \(n\le p\le8n\) for
\(n\ge65{,}536^3\). Use the Wenger slope groups in both directions
as needed. The field scale can switch when the vertex budget needs
another layer. The regular full witness fits both original budgets,
satisfies all four starting-average caps, and retains at least
one sixteenth of the literal half maximum.
[Select the field scale](OnlineReachabilityPreservers/PathHeavyWengerFullThree.lean#L97)
· [Control the half-three mass in the two load scales](OnlineReachabilityPreservers/PathHeavyWengerFullThree.lean#L55)
· [Literal comparison for path budgets through eight times the vertex budget](OnlineReachabilityPreservers/PathHeavyWengerFullThree.lean#L227).

For a field of order \(q\), take \(\nu\) outside the image of
\(z\mapsto z^2+z\) and use slope \((s,t,s^2+st-\nu t^2)\).
The points have four coordinates, and each line is specified by the
two slope parameters and three translations. Any pair of distinct
points has at most one common line. If three distinct lines meet
pairwise at three distinct points, the first-coordinate increments
give a nonzero quadratic value that must vanish. This rules out
incidence cycles of lengths four and six, and proves full-three
exclusion in both incidence orientations regardless of row order.
The regular lengths and degrees are \(q,q^2\) and \(q^2,q\),
respectively. At \(q\ge5\) and either exact budget
\((q^4,q^5)\) or \((q^5,q^4)\), the literal half maximum \(M\)
at cutoff three lies between \(q^6\) and \(4q^6\). The regular
family has mass \(q^6\) on the original budgets and meets all four
starting-average caps.
[Quadratic construction and its transpose](OnlineReachabilityPreservers/QuadraticThreeRows.lean#L152)
· [Half mass at quadratic budgets](OnlineReachabilityPreservers/QuadraticThreeRows.lean#L179)
· [Quadratic-budget literal frozen case](OnlineReachabilityPreservers/QuadraticThreeRows.lean#L205).

The layers and slopes of this quadratic family can be restricted
independently. Over a field of order \(q\ge36\), keep \(u\) layers
with \(q/2\le u\le q\), and \(s\) slopes with \(q^2/2\le s\le q^2\).
At the exact budget pair \((u q^3,s q^3)\) or its transpose, the
full-three witness has mass \(usq^3\), at least a quarter of the
literal half maximum. It satisfies the four caps at the half
maximum’s starting averages.
[Restrict both coordinates](OnlineReachabilityPreservers/QuadraticThreeRows.lean#L368)
· [Bound the half-three mass](OnlineReachabilityPreservers/RectangularQuadraticHalfMass.lean#L15)
· [Literal Lemma 39 witness in the rectangular range](OnlineReachabilityPreservers/RectangularQuadraticHalfMass.lean#L60).

For \(q\ge80\), the cutoff-three conclusion also holds throughout
the integer budget cells around the restricted quadratic family.
The layer-side budget ranges from \(\lceil q/2\rceil q^3\) to strictly
below \((q+1)q^3\). The slope-side budget ranges from
\(\lceil q^2/2\rceil q^3\) to strictly below \((q^2+1)q^3\). Either
ordering of the two budgets is allowed. Singletons certify the lower
mass comparison at the exact budgets. The regular full witness uses
the smaller grid counts and meets all four starting-average caps.
[Locate the exact budget cell](OnlineReachabilityPreservers/QuadraticBudgetCells.lean#L32)
· [Bound half-three mass through the cell](OnlineReachabilityPreservers/QuadraticBudgetCells.lean#L67)
· [Literal Lemma 39 witness](OnlineReachabilityPreservers/QuadraticBudgetCells.lean#L149).

The same proof handles more unequal restrictions when both retained
counts are at least 40 and \(q^3\le4us\). For example, when \(q=256\),
one can keep 64 layers and all 65,536 slopes. The original budgets
can still exceed the grid budgets by less than \(q^3\) on each side,
and either orientation is allowed.
[Half mass bound under the product condition](OnlineReachabilityPreservers/QuadraticBudgetCells.lean#L54)
· [Literal cutoff-three witness](OnlineReachabilityPreservers/QuadraticBudgetCells.lean#L88).

The quadratic rows can also be used in both directions. This keeps
their lengths and the vertex budget, and doubles the row budget,
vertex degrees and mass. The doubled quadratic cells use the weaker
product condition \(q^3\le8us\), with both counts at least 40.
Each original budget may still exceed its corresponding grid
budget by less than \(q^3\). The regular full witness attains the four
starting-average caps and at least one quarter of the literal half
maximum at cutoff three.
[Use both row directions](OnlineReachabilityPreservers/DoubledQuadraticBudgetCells.lean#L16)
· [Literal witness for doubled row budgets](OnlineReachabilityPreservers/DoubledQuadraticBudgetCells.lean#L40).

Add the reversals of all rows in selected groups to attain intermediate
row budgets. A group contains \(q^3\) rows and contributes exactly one
incidence at each vertex. Let \(w\) be the retained row length and
\(d\) the total degree after adding the reversals. The regular
witness has budgets \((wq^3,dq^3)\) and mass \(wdq^3\). It works
when \(w,d\ge40\), \(q^3\le4wd\), and either \(w\le q,d\le2q^2\)
or \(w\le q^2,d\le2q\). Each original budget can exceed the witness
budget by less than \(q^3\). The witness has at least one quarter
of the literal half maximum and meets all four starting-average caps
at cutoff three.
[Exact effect of reversing groups](OnlineReachabilityPreservers/PartialRowOrientations.lean#L81)
· [Choose the total degree](OnlineReachabilityPreservers/FlexibleQuadraticBudgetCells.lean#L41)
· [Literal cutoff-three witness](OnlineReachabilityPreservers/FlexibleQuadraticBudgetCells.lean#L78).

The grid estimate uses the step size and the two retained widths.
For the Wenger family the grid step is \(q^2\). At cutoff three, take
\(w,d\ge40\), \(w\le q\), \(d\le2q\), and \(q^2\le4wd\).
The regular full witness has budgets \((wq^2,dq^2)\) and mass
\(wdq^2\). Each original budget may exceed its grid value by less
than \(q^2\). The witness meets all four starting-average caps and
has at least one quarter of the literal half maximum. For example,
\(q=512\), \(w=65\), and \(d=1023\) allow the off-grid budgets
\((17{,}039{,}361,268{,}173{,}313)\) with an odd vertex degree.
[Regular budget comparison](OnlineReachabilityPreservers/RegularBudgetCells.lean#L144)
· [Wenger group construction](OnlineReachabilityPreservers/WengerThreeRows.lean#L366)
· [Literal cutoff-three witness for Wenger budgets](OnlineReachabilityPreservers/FlexibleWengerBudgetCells.lean#L66).

For \(q\ge16\), the cutoff-three claim extends to the rectangles
\(N\le n\le9N/8\), \(P\le p\le9P/8\) above either quadratic
budget \((N,P)\). Take \(q-1\) first-coordinate layers in the
quadratic construction. In the point-to-line count with
\((N,P)=(q^4,q^5)\), the unused layer frees \(q^3\) vertex labels
for a disjoint family of short rows, enough to reach the exact row
count \(p\). In the transposed counts, the unused row labels fit
distinct singleton padding. Both exact-count candidates have mass
at least \(q^5(q-1)\). The latest-hit bound gives
\(M\le4q^5(q-1)\), where \(M\) is the literal half maximum.
The restricted full witness meets the four starting-average caps and
has mass \(q^5(q-1)\) between \(M/4\) and \(M\).
[Restricted field layers](OnlineReachabilityPreservers/QuadraticThreeRows.lean#L387)
· [Full disjoint union](OnlineReachabilityPreservers/FullDisjointUnion.lean#L225)
· [Half mass near quadratic budgets](OnlineReachabilityPreservers/QuadraticBudgetFrozenFullThree.lean#L100)
· [Literal frozen case near quadratic budgets](OnlineReachabilityPreservers/QuadraticBudgetFrozenFullThree.lean#L515).

For \(q\ge16\) at cutoff three, the quadratic starting-average comparison
extends to original budgets at least the two field dimensions with
\(8np\le11q^9\). A regular full-three witness with one fewer layer
has mass \(W=q^5(q-1)\). The exact literal half maximum is in
\([W,4W]\). The bound uses the latest-intersection cube
estimate and the product of the budgets.
[Product bound on half mass](OnlineReachabilityPreservers/QuadraticBudgetFrozenFullThree.lean#L77) · [Starting-average witness in the product range](OnlineReachabilityPreservers/QuadraticBudgetFrozenFullThree.lean#L431).

At cutoff three and field order \(q\ge43\), the quadratic result allows
\(np\le2q^9\) when both budgets are at least their field dimensions. It keeps the
one-layer-short witness and all four starting-average caps.
[Quadratic mass bound for twice the base product](OnlineReachabilityPreservers/QuadraticBudgetFrozenFullThree.lean#L198) · [Quadratic starting-average witness](OnlineReachabilityPreservers/QuadraticBudgetFrozenFullThree.lean#L454).

At cutoff three and field order \(q\ge1066\), the same
quadratic witness works up to \(np\le3q^9\) when both budgets
are at least their field dimensions. The stronger intersection
estimate keeps the starting-average caps and quarter-mass guarantee.
[Quadratic mass bound for three times the base product](OnlineReachabilityPreservers/QuadraticBudgetFrozenFullThree.lean#L234) · [Quadratic starting-average witness](OnlineReachabilityPreservers/QuadraticBudgetFrozenFullThree.lean#L483).

Over a field of order \(q\), an affine Hermitian construction in a
quadratic extension has \(q^7\) point labels and \(q^8\) line labels.
Each line contains \(q^2\) points and each point lies on \(q^3\)
lines. Two distinct points determine at most one line. Points on
the same line are Hermitian orthogonal. A three-line incidence
triangle would require two orthogonal normalized line directions
through one point. The resulting norm identity equates their slope
coordinates, so the lines coincide. Both incidence orientations
therefore exclude full bridges through three. For \(q\ge3\) the
exact literal half maximum at either budget is at most \(4q^{10}\),
and the full witness has mass \(q^{10}\) and all four
starting-average caps.
[Hermitian construction and its transpose](OnlineReachabilityPreservers/HermitianThreeRows.lean#L306)
· [Half mass at Hermitian budgets](OnlineReachabilityPreservers/HermitianThreeRows.lean#L353)
· [Hermitian-budget literal frozen case](OnlineReachabilityPreservers/HermitianThreeRows.lean#L377).

At every cutoff \(k\ge2\) and prime field order \(q\), the first
\(k-1\) slope moments give regular distinct nonempty rows on the
exact budgets \((q^k,q^k)\). Order each row by its first
coordinate in \(\{0,\ldots,q-1\}\). In a putative bridge, group
the signed first-coordinate differences by slope. There are at
most \(k\) distinct slopes, so the first \(k\) moment equations
force every grouped coefficient to vanish. The first arc has
a different slope from the river. The sum of the positive
increments of its slope is strictly between zero and \(q\),
giving a contradiction in the prime field. The mass is \(q^{k+1}\)
and all degrees and lengths equal \(q\). The exact statement
excludes every cutoff \(c\) with \(\min(c,q)\le k\), including
all cutoffs when \(q\le k\). This supplies regular full witnesses
and a lower bound on the full extremum at those budgets.
[Regular full witnesses at prescribed cutoffs](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L575).

The literal witness-average comparison in Lemma 39 has a sharper
quantitative bound for equal positive budgets. For every fixed \(k\ge4\),
let \(M=H(n,n,k)\) in the distinct nonempty simple-row convention.
There is a full-bridge-free witness of mass \(T\le M\) on at most \(n\)
vertices and \(n\) rows, satisfying its own four average caps, with
\(M\le C_k n^{3/10-1/k}T\). The prime moment rows exclude full bridges
through size \(k\). A prime selected by Bertrand's postulate fits the
equal budgets and gives \(T\ge n^{1+1/k}/2^{k+1}\). At \(n<2^k\), use
singletons. Padding with disjoint singletons proves the comparison
\(T\le M\) at the exact budgets. The half-four diagonal rate \(n^{13/10}\)
then gives the stated loss, in particular \(n^{1/20}\) for \(k=4\).
[Equal-budget half and full comparison](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L73).

For any fixed positive integer \(A\), this polynomial-loss
comparison extends to positive feasible budgets with
\(\max(n,p)\le A\min(n,p)\). The loss is
\(C_{A,k}\max(n,p)^{3/10-1/k}\). For large \(\min(n,p)\), apply Bertrand's
postulate with at most half that budget. On the unused vertices the
all-size full capacity bound allows enough additional rows to compare
with the exact half maximum. The witness uses just the regular prime
moment rows. Below the large-budget threshold, the one-vertex
singleton witness works with a constant depending on \(A,k\).
[Comparable-budget half and full comparison](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L168).

A second comparison uses the packed block at a sixth-root width.
For a fixed positive ratio bound \(A\) between the positive budgets,
let \(M=H(n,p,k)\) in the literal last-arc half convention with
feasible exact counts and \(k\ge4\). There is a distinct nonempty
full witness excluding every bridge size, fitting both original
budgets and meeting the four caps at its own averages. Its mass
\(T\) satisfies \(T\le M\le C_A\max(n,p)^{2/15}T\). The constant
depends on the budget ratio alone. In the large case choose a width
\(w=\lfloor(\min(n,p)/4)^{1/6}\rfloor\), so a packed block of mass
at least \(w^7\) fits within half of either budget. The spare vertices
allow the same exact-count padding comparison. A singleton handles
the bounded cases. Combining the \(7/6\) lower power with the
\(13/10\) half-four upper power gives \(2/15\), improving the earlier
loss exponent at each \(k\ge7\). The unrestricted
constant-factor half-to-full comparison remains open.
[Sixth-root regular block](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L281)
· [All-size full witness at comparable budgets](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L331).

At cutoff three, the comparison with the literal half maximum also
holds throughout a two-sided power range. Let \(b=\min(n,p)\) and
\(a=\max(n,p)\) be positive, with feasible exact half counts.
For any fixed positive integer \(A\), assume \(b^5\le A a^4\) and
\(a^4\le A b^5\). At large dyadic field scales, a regular quadratic
family or its transpose fits within half of both budgets. Distinct short
rows on the unused labels certify the lower bound on the exact
half maximum. The half-three mass estimate then bounds that maximum
by a constant times the regular witness mass. A singleton covers
the bounded field scales. The witness fits both budgets, has mass
at most the half maximum, and satisfies all four caps at its own
averages. One explicit comparison factor is \(16(128A)^2(4\cdot128A)^2\).
[Cutoff three in the two-sided power range](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L657).

At large Hermitian field scales, the same argument uses both orientations
of the family with budgets \((q^7,q^8)\) and mass \(q^{10}\).
If \(b^8\le A a^7\) and \(a^7\le A b^8\), the cutoff-three
literal half maximum is at most \(16(1024A)^2(4\cdot1024A)^2\)
times the witness mass. The witness fits both budgets and meets
all four caps at its own averages.
[Cutoff three in the Hermitian power range](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L694).

A narrower Hermitian range also gives the starting-average caps.
For a field of order \(q\ge4\), take either budget pair
\((q^7,q^8)\) or its transpose and allow each budget to grow by
a factor up to \(9/8\). Independently restrict the layers and
slopes to \(q^2-1\) and \(q^3-1\) choices. The resulting
regular full-three family has mass \(W=(q^2-1)(q^3-1)q^5\).
At least \(q^5\) labels remain for exact-count padding in either
orientation. The literal half maximum lies in \([W,4W]\),
and the restricted full witness fits both budgets and satisfies
the four caps at the half maximum's starting averages.
[Independent Hermitian restrictions](OnlineReachabilityPreservers/HermitianThreeRows.lean#L566) · [Half mass bound](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L801) · [Starting-average witness](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L1095).

The starting-average comparison also holds when both budgets are at
least their field dimensions and \(8np\le11q^{15}\). This permits
either budget to grow by a factor up to \(11/8\) when the other is
at its field dimension. The same restricted family has mass \(W\),
and the exact literal half maximum remains in \([W,4W]\).
[Product bound on half mass](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L777) · [Starting-average witness in the product range](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L1009).

At cutoff three and field order \(q\ge8\), the Hermitian result allows
\(np\le2q^{15}\) when both budgets are at least their field dimensions. The
restricted witness still has mass at least one quarter of the
half maximum and meets all four starting-average caps.
[Hermitian mass bound for twice the base product](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L820) · [Hermitian starting-average witness](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L1033).

At cutoff three and field order \(q\ge34\), the same
Hermitian witness works up to \(np\le3q^{15}\) when both budgets
are at least their field dimensions. It satisfies all four
starting-average caps and retains at least one quarter of the half maximum.
[Hermitian mass bound for three times the base product](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L853) · [Hermitian starting-average witness](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L1063).

Keeping both orientations of each restricted Hermitian row doubles the
number of rows, the incidence mass and each vertex degree. The
comparisons still exclude full bridges through three. The cutoff-three
starting-average comparison now covers budgets at least
\((q^7,2q^8)\) or \((q^8,2q^7)\) with \(np\le4q^{15}\)
and field order \(q\ge8\). The doubled restricted witness fits
both budgets and retains at least one quarter of the literal half
maximum.
[Preservation under both orientations](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L64) · [Doubled Hermitian rows](OnlineReachabilityPreservers/HermitianThreeRows.lean#L586) · [Starting-average witness with doubled rows](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L1125).

For the Hermitian family, the grid step is \(q^5\). Adding the
reversals of selected groups gives the regular budgets
\((wq^5,dq^5)\) and mass \(wdq^5\). Both widths must be at least
40 and satisfy \(q^5\le4wd\). The field bounds are either
\(w\le q^2,d\le2q^3\) or \(w\le q^3,d\le2q^2\). Each original
budget can exceed its grid value by less than \(q^5\). The witness
satisfies the four starting-average caps and has at least one
quarter of the literal half maximum at cutoff three. For example,
\(q=128\) allows \(w=16{,}384\) and the odd degree \(d=524{,}289\),
with either budget one above its grid value.
[Hermitian group construction](OnlineReachabilityPreservers/HermitianThreeRows.lean#L418)
· [Choose the total Hermitian degree](OnlineReachabilityPreservers/FlexibleHermitianBudgetCells.lean#L41)
· [Literal cutoff-three witness for Hermitian budget cells](OnlineReachabilityPreservers/FlexibleHermitianBudgetCells.lean#L78).

Disjoint copies replace the step \(q^5\) by \(tq^5\) for any positive
copy count \(t\). The same width and field bounds apply. If
\(tq^5\le4wd\), the same cutoff-three comparison and four
starting-average caps hold throughout the copied budget cell,
with regular mass \(wdtq^5\).
For example, two copies over the field of order nine give length
81 and degree 365. The original budgets satisfy
\(9{,}565{,}938\le n<9{,}684{,}036\) and
\(43{,}105{,}770\le p<43{,}223{,}868\). Lean proves that none of
these budget pairs meets the single-field Hermitian guards
in either orientation.
[Disjoint copies of regular families](OnlineReachabilityPreservers/CopiedRegularBudgetCells.lean#L15)
· [Copied Hermitian witness](OnlineReachabilityPreservers/CopiedHermitianBudgetCells.lean#L16)
· [Entire two-copy cell over the field of order nine](OnlineReachabilityPreservers/CopiedHermitianBudgetCells.lean#L45)
· [That cell excludes every single-field Hermitian cell](OnlineReachabilityPreservers/CopiedHermitianBudgetCells.lean#L77).

The two disjoint families can also have different grid steps,
provided their row lengths and vertex degrees agree. Their disjoint
union has the sum of the steps and the same length and degree.
A Hermitian family over the field of order nine and a Wenger family
over the field of order 241 share length 81 and degree 362. Their
total step is \(9^5+241^2=117{,}130\), with regular mass
\(3{,}434{,}485{,}860\). The full witness meets all four starting
caps at cutoff three and has at least one quarter of the literal
half maximum throughout
\(9{,}487{,}530\le n<9{,}604{,}660\) and
\(42{,}401{,}060\le p<42{,}518{,}190\). This whole cell lies
outside the preceding Hermitian guards even when any positive
number of copies of a single Hermitian family is allowed.
[Disjoint union of regular families](OnlineReachabilityPreservers/DisjointUnionRegularity.lean#L90)
· [Comparison at a sum of two grid steps](OnlineReachabilityPreservers/CombinedRegularBudgetCells.lean#L15)
· [Hermitian and Wenger comparison](OnlineReachabilityPreservers/HermitianWengerBudgetCells.lean#L18)
· [Exclusion from every copied Hermitian cell](OnlineReachabilityPreservers/HermitianWengerBudgetCells.lean#L59).

For simple rows, taking both orientations gives full-three exclusion
exactly when the original incidence relation has unique pair
incidences and no incidence triangle. At every cutoff \(k\), original incidence
girth strictly greater than \(2k\) suffices. Applying this to the
regular high-girth family gives, at any finite cutoff, a full-free
family for each prescribed row length of at least two. It has twice as
many rows as vertices and vertex degree twice its row length.
[Exact cutoff-three condition](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L142) · [High-girth preservation](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L194) · [Regular family at any cutoff](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L692).

The girth condition is also necessary for simple original rows. A
shortest incidence cycle alternates distinct row labels and distinct
vertex labels. Use one oriented row for the river and the other
oriented rows for its detour. Consequently both orientations exclude
full bridges through \(k\) exactly when the original incidence graph
has girth strictly greater than \(2k\).
[Exact girth characterization](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L585).


The literal exact-count domains differ. At four vertices and eleven rows,
the half family consists of four singletons and seven directed comparisons.
Three comparisons leave vertex zero early in the arrival order. The other
four form a bidirectional star on the remaining vertices. This family
excludes half-bridges at every size. For full exclusion through at least
size four, there are at most four singleton and six longer rows. Seven
longer rows would have seven distinct first steps and a reciprocal pair.
Contracting that pair exposes a shortcut on three or four original
vertices, supported by distinct rows. Thus the exact full extremum has
no eligible family at these counts. Lemma 39 asks for an output within
the budgets, which allows smaller full families at the same input counts.
[Half witness](OnlineReachabilityPreservers/FourVertexLiteralFeasibility.lean#L34)
· [Full count bound](OnlineReachabilityPreservers/FourVertexLiteralFeasibility.lean#L322)
· [Exact feasibility separation](OnlineReachabilityPreservers/FourVertexLiteralFeasibility.lean#L408).

Here \(\ell,d\) are average path length and vertex degree and \(H\) is the
half-bridge-free extremal function. The analogous full bridge-free function is \(\beta\).
See [source notes](SOURCE_NOTES.md) for explicit discrepancies and the distinction between a
false intermediate assertion and an incomplete proof step.

## Repository provenance

The starting upstream revision was `7bacf7871a0dddd88d72e1ab50a219967e9464f4`.
All fetched heads and commit/path histories were searched for the paper title,
arXiv ID, and relevant path names. The existing
[reachability contracts](https://github.com/gbodwin/paper-formalizations/tree/94dcaef65d355cc1dd8f071eaeb0789fee60ed4e)
and [half-cover](https://github.com/gbodwin/paper-formalizations/tree/a12bcc14266a97efeb9c62006bb414d8f59b7a5f)
are for *A Note on Distance-Preserving Graph Sparsification*. Its later
[SCC quotient](https://github.com/gbodwin/paper-formalizations/blob/11690f560db73f1f05ef121d5687a1e088168482/A%20Note%20on%20Distance-Preserving%20Graph%20Sparsification/SlackSparsification/SCCQuotient.lean)
and [internal connector](https://github.com/gbodwin/paper-formalizations/blob/1f4df0b5e56e2e60ff763986179d9abd39e0db09/A%20Note%20on%20Distance-Preserving%20Graph%20Sparsification/SlackSparsification/SCCInternal.lean)
give reusable reachability arguments, phrased there over an undirected ambient graph
and oriented arcs. Their offline sourcewise bound does not supply an online algorithm.
No existing Site in the owner's PaperLab listing matched the target title.
The [publications entry](https://gregbodwin.com/publications/index.html) had an arXiv
link and no Lean link at the start of this work.

### Grouping bounded forests of opposite incidences

An ordered forest with at most one later successor at each occurrence
can be split into groups of at most \(B\) occurrences by deleting at most
one occurrence per \(B+1\) original occurrences. Each surviving edge lies
in one group. Apply this at each vertex after removing incidences with
multiple later opposite partners. For simple half-five-free rows with
positive budgets at most \(M\) and lengths within the original cap, at most \(M/4\) branching
incidences suffice for a cleaning with at least \(M/100\) mass, both
original budgets, and all four original-average caps.
[Bounded groups in an ordered forest](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L23)
· [Grouping after branching deletions](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L273)
· [Half-five cleaning for length-capped rows](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L599).

The same bound allows longer original rows if the short-return
components at cutoff five each fit the original upper length cap.
The proof transports each component bound through the ordered row
restriction and the relabelling into degree copies.
[Projected component bound](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L160)
· [Half-five cleaning for bounded row components](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L580).

The forest cleaning can also start after prior deletions. Use the
original mass \(M\) for both widths. If the retained input has mass
\(S\le M\), its branching count is \(T\), and \(3M+4T\le4S\),
the same component-width premise gives a witness with at least \(M/100\)
incidences and the original budgets and caps.
[Cleaning after prior deletions](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L562).

At half cutoff five the path splitting step can protect just the
direct opposite comparisons. Pack their two ends together in both
parent rows. The forest guarantee then applies when each of these
row components fits the original length width.
[Packing the directly opposite endpoints](OnlineReachabilityPreservers/HalfFiveBoundedLocalPartners.lean#L389)
· [Forest cleaning at return radius one](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L540).

Only branching at vertices above the original degree width has to
be charged. The proof leaves each lighter vertex in a single group.
Use the high-degree branching count as \(T\) in the same retained-mass
test, with the same row-component cap and both original budgets.
A checked nine-row input has mass 25 and seven branching incidences,
all at vertices within the degree width. Its high-degree branching
charge is zero.
[Forest cleaning with degree-based branching](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L510)
· [Whole-system branching count](OnlineReachabilityPreservers/HalfFiveHighBranchingAudit.lean#L45)
· [Zero high-degree branching count](OnlineReachabilityPreservers/HalfFiveHighBranchingAudit.lean#L53).

At half cutoff five, the direct-opposite row components can be clipped
before or after removing branching incidences. In the path-first order,
add the initial deletion count, the original-width clipping loss and
the branching count after clipping. In the branching-first order, add
the original branching count and the clipping loss recomputed after
that deletion. For simple half-five-free input with positive budgets
at most the original mass \(M\), a total at most \(M/4\) in either
order gives \(M/100\) retention, both budgets and all four original-average
caps. For distinct nonempty input the distinct version also keeps those
conditions on the output.
[Indexed path-first guarantee](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L112)
· [Distinct nonempty path-first guarantee](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L158)
· [Indexed branching-first guarantee](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L131)
· [Distinct nonempty branching-first guarantee](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L177).

The same shared budget can count branching only above the original
degree width. In the path-first order, evaluate that count after path
clipping. In the branching-first order, delete only overfull branching
incidences before recomputing the path excess. The retention and both
original budgets and caps follow under the same quarter-mass guard.
[Indexed path-first with high-degree branching](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L51)
· [Distinct nonempty path-first with high-degree branching](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L194)
· [Indexed high-degree branching-first](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L84)
· [Distinct nonempty high-degree branching-first](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L212).

**Half-five with selected partner pairs.** The row splitting can align marked
pairs in synchronized width blocks while keeping each direct opposite component
of an unmarked row intact. The component-width hypothesis then applies only to
unmarked rows. A marked row can be prescribed its exact reverse in the original
system, and its partner restriction survives ordered sublists and vertex
copying. With the same high-degree branching and retained-mass guard, the
conditional frozen conclusion retains at least one hundredth of the original
benchmark mass within both original budgets. See [Exact reverse isolation](OnlineReachabilityPreservers/HalfFiveHybridOppositeCleaning.lean#L35) · [Mixed width splitting](OnlineReachabilityPreservers/HalfFiveHybridOppositeCleaning.lean#L260) · [Frozen regularization](OnlineReachabilityPreservers/HalfFiveHybridOppositeCleaning.lean#L309).

**Clipping with selected partner pairs.** Keep the marked rows intact and
clip direct-opposite components only in the other rows. The unmarked
component excess is the exact clipping loss, and the affected components
fit the original upper length cap even while the marked rows are kept.
If earlier deletions, this excess, and the high-degree branching count
on the result together cost at most one quarter of the original mass,
the conclusion retains at least one hundredth of that mass within both
budgets and all four original-average caps. See [Exact clipping loss and remaining width](OnlineReachabilityPreservers/HalfFiveHybridResidualClipping.lean#L45) · [Indexed guarantee](OnlineReachabilityPreservers/HalfFiveHybridResidualClipping.lean#L81) · [Distinct nonempty guarantee](OnlineReachabilityPreservers/HalfFiveHybridResidualClipping.lean#L117).

**Half-five with a single opposite partner per overlong component.**
The synchronization can be chosen per incidence, so a row can contain
several separate protected cohorts as well as short components with
branching. If each component wider than the original length cap has just
one opposite partner, its vertices belong to the matching component on
the other row. Marking only the overlong components gives compatible
synchronized cuts across the two rows. The same high-degree branching
and retained-mass guard then gives the frozen budgets, four caps, and
one-hundredth mass guarantee. See [Cohort width splitting](OnlineReachabilityPreservers/HalfFiveHybridOppositeCleaning.lean#L104) · [Marking the overlong components](OnlineReachabilityPreservers/HalfFiveHybridOppositeCleaning.lean#L415) · [Frozen regularization](OnlineReachabilityPreservers/HalfFiveHybridOppositeCleaning.lean#L446).

**Clipping unmarked components inside a mixed row.** Protected cohorts can
share an input row with unmarked components that need clipping. Compatibility
makes the mark constant on each direct-opposite component. The clipping
keeps marked incidences, charges precisely the excess in the unmarked
components, and leaves those components within the original upper length cap.
Adding the prior deletion loss and the recomputed high-degree branching
count to this excess gives the same quarter-mass cost test and the same
one-hundredth guarantee. See [Exact loss and residual width](OnlineReachabilityPreservers/HalfFiveHybridCohortClipping.lean#L38) · [Frozen regularization](OnlineReachabilityPreservers/HalfFiveHybridCohortClipping.lean#L135).

**Automatic marking of reciprocal components.** Any opposite comparison
that a compatible marking can protect belongs to a pair of components that
use only each other as opposite partners. Marking all such pairs is itself
compatible. Compute this marking on the retained rows, then apply the
quarter-mass test to the unmarked component excess and the high-degree
branching that remains. This leaves an explicit cost to be bounded for
components that fail reciprocity, including those whose only partner
has several partners. See [Compatibility of the automatic marking](OnlineReachabilityPreservers/HalfFiveHybridOppositeCleaning.lean#L561) · [Necessity of reciprocity](OnlineReachabilityPreservers/HalfFiveHybridOppositeCleaning.lean#L584) · [Frozen regularization without prescribed marks](OnlineReachabilityPreservers/HalfFiveHybridCohortClipping.lean#L154).

**Junction deletion in overlong opposite components.** An occurrence is
a junction when its row has two opposite partners at that vertex. Delete
only junctions whose original direct-opposite component exceeds the
original length cap. Every still-overlong component then has one
opposite partner, so synchronized splitting can keep the surviving
cohorts. Short components can retain branching. The exact deletion count
plus the high-degree branching count on the retained rows may be
charged to the same quarter-mass budget. See [Exact deletion count](OnlineReachabilityPreservers/HalfFiveWideJunctionCleaning.lean#L36) · [One partner in each remaining overlong component](OnlineReachabilityPreservers/HalfFiveWideJunctionCleaning.lean#L57) · [Indexed guarantee](OnlineReachabilityPreservers/HalfFiveWideJunctionCleaning.lean#L83) · [Distinct nonempty guarantee](OnlineReachabilityPreservers/HalfFiveWideJunctionCleaning.lean#L111).

**Shared deletions for overlong opposite components.** A fork consists of
two opposite comparisons through one vertex of the same row, using distinct
partner rows. A deletion cover may hit any of the at most seven incidences
of each fork in an original overlong component. This is exactly the
condition that those original components have no surviving junctions.
One deleted partner incidence may hit forks from several junctions. The
half-five cleaning guarantee uses the actual number of incidence deletions
plus the high-degree branching count on the retained rows. See [Cover characterization](OnlineReachabilityPreservers/HalfFiveWideForkCover.lean#L31) · [Single-partner components after deletion](OnlineReachabilityPreservers/HalfFiveWideForkCover.lean#L93) · [Indexed guarantee](OnlineReachabilityPreservers/HalfFiveWideForkCover.lean#L111) · [Distinct nonempty guarantee](OnlineReachabilityPreservers/HalfFiveWideForkCover.lean#L139).

**Local opposite graph obstruction.** Four ordered rows exclude half
bridges at every cutoff, and their opposite graph on the rows incident
with vertex zero is a four-clique. An induced selection of these rows
with at most one opposite neighbor per row therefore retains at most two
of the four incidences at that vertex. This refutes a uniform pointwise
two-thirds bound for that selection rule. See [Rows and all-cutoff exclusion](OnlineReachabilityPreservers/HalfFiveLocalOppositeCliqueAudit.lean#L72) · [Four-clique](OnlineReachabilityPreservers/HalfFiveLocalOppositeCliqueAudit.lean#L76) · [Pointwise retention limit](OnlineReachabilityPreservers/HalfFiveLocalOppositeCliqueAudit.lean#L82).

**Per-row forest repair.** For each row, join two of its labels when another
row orders them oppositely. If these graphs are acyclic after excluding
coherently marked incidences, select at least two thirds of the unmarked labels
and retain every marked incidence. The retained rows have at most one
opposite partner at each occurrence. For unmarked occurrences, two
distinct partners would require distinct witness labels by half-two
exclusion, contradicting the degree-one selection within that row. The
repair yields an original-average witness for simple half-five-free
rows meeting the original budget and mass assumptions. The witness
retains at least one two-hundred-fiftieth of the starting mass. See [Two-thirds forest selection](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L16) · [Marked-cohort repair](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L208) · [Indexed guarantee with marks](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L279) · [Unmarked specialization](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L301) · [Distinct nonempty guarantee with marks](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L317).

**Per-row forests after deletion.** Before the forest selection, one may
delete up to one tenth of the original incidences to make the residual
row graphs acyclic. The coherent marking can be computed on the retained
rows. The forest selection then keeps at least three fifths of the
original mass, sufficient for the same frozen half-five guarantee with
the original two budgets and all four caps. See [Supplied marking after deletion](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L338) · [Automatic reciprocal marking after deletion](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L383).

**Automatic marks and the forest test.** On fixed retained rows, the
reciprocal marking leaves a subgraph of the residual graph of every
compatible marking. Thus if any compatible marking leaves forests, the
automatic marking does too. The four-clique fixture at vertex zero also
has acyclic opposite graphs on its rows, where the forest selection
keeps at least eleven of its sixteen incidences. See [Residual graph inclusion](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L401) · [Equivalent forest tests](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L423) · [Forest repair of the four-clique fixture](OnlineReachabilityPreservers/HalfFiveLocalOppositeCliqueAudit.lean#L109).

**Rows with cyclic opposite graphs.** When the unmarked row graphs have
maximum degree two under compatible marks, order each component along a
spanning path. Choose two consecutive vertices out of each three and skip
the final vertex on a cycle, so the closing edge cannot join two selected
vertices. In a cycle of length at least three the
floor count meets the three-fifths target except at lengths four and
seven. For residual row graphs, a square would have four consecutive
opposite links and is forbidden already by half-four exclusion. If there
are no seven-cycles, the selection gives the indexed and distinct-nonempty
half-five caps at the original averages, retaining one two-hundred-fiftieth
of the starting mass. See [Degree-two selection](OnlineReachabilityPreservers/DegreeTwoDissociation.lean#L195) · [Four-cycle exclusion](OnlineReachabilityPreservers/HalfFiveDegreeTwoRowOppositeCleaning.lean#L118) · [Indexed frozen caps](OnlineReachabilityPreservers/HalfFiveDegreeTwoRowOppositeCleaning.lean#L132) · [Literal frozen caps](OnlineReachabilityPreservers/HalfFiveDegreeTwoRowOppositeCleaning.lean#L157).

**Seven-cycle obstruction to per-row selection.** The ascending row on
seven vertices, the six descending adjacent pairs, and the descending
last-to-first pair in the specified arrival order exclude half bridges
through size five. All their per-row opposite graphs have maximum degree
two. Reciprocal marking leaves a seven-cycle on the ascending row, and
any induced degree-one choice within that row retains at most four labels,
below the three-fifths target. See [Half-five exclusion](OnlineReachabilityPreservers/HalfFiveSevenCycleRowAudit.lean#L39) · [Row degree bound](OnlineReachabilityPreservers/HalfFiveSevenCycleRowAudit.lean#L87) · [Residual seven-cycle](OnlineReachabilityPreservers/HalfFiveSevenCycleRowAudit.lean#L92) · [Four-label limit](OnlineReachabilityPreservers/HalfFiveSevenCycleRowAudit.lean#L101).

**Phase masks for residual row graphs.** On a path, a vertex is selected
in two of the three residue phases and a consecutive pair in one.
Rotations of a degree-one cycle template preserve the degree-one
property and select each edge in at most one third of the phases.
The five-label template on seven positions can have just one pivot with
two selected neighbors, and selects each edge in exactly three of the
seven phases. Under half-two exclusion and compatible marks, a residual
edge has a unique opposite witness row where both endpoints are also
unmarked. In the full phase product, fixing the pivot phase still allows
the partner coordinate to range uniformly, which bounds the share of
assignments in which the partner edge survives. These
lemmas provide the phase counts and edge correspondence for correcting
seven-cycle pivots. See [Path phase edge count](OnlineReachabilityPreservers/CyclicPhaseSelection.lean#L154) · [Cycle edge bound](OnlineReachabilityPreservers/CyclicPhaseSelection.lean#L60) · [Seven-cycle pivot](OnlineReachabilityPreservers/CyclicPhaseSelection.lean#L207) · [Seven-cycle edge count](OnlineReachabilityPreservers/CyclicPhaseSelection.lean#L196) · [Unique opposite edge](OnlineReachabilityPreservers/HalfFiveResidualOppositeEdges.lean#L31) · [Independent phase bound](OnlineReachabilityPreservers/FiniteCoordinateAveraging.lean#L73).

**Averaging across components.** A component with two labels can pay the
one-unit scaled deficit of a charged seven-cycle because it has four
units of scaled surplus. An injection of charged components into
two-label components suffices to absorb the deficits. Summing the
finite phase counts then certifies an assignment retaining at least
three fifths of the total mass. This accounting assumes the stated
local budgets. [Component mass accounting](OnlineReachabilityPreservers/FiniteCoordinateAveraging.lean#L157).

Finite degree-two components now have exact path or cycle coordinates. The bijection
identifies the full component support and preserves adjacency. A cycle model
also provides a cycle witness of its exact size. The ordinary cyclic mask
keeps floor(2s/3) vertices on a cycle of size s, has induced degree at most
one, and keeps any given edge in at most a third of its rotations. The
three path residue masks also have induced degree at most one. [Component coordinates](OnlineReachabilityPreservers/DegreeTwoComponentModel.lean#L173) · [Cycle mask size](OnlineReachabilityPreservers/DegreeTwoComponentModel.lean#L184) · [Cycle mask degree](OnlineReachabilityPreservers/DegreeTwoComponentModel.lean#L199) · [Cycle rotation edge bound](OnlineReachabilityPreservers/DegreeTwoComponentModel.lean#L232) · [Path mask degree](OnlineReachabilityPreservers/DegreeTwoComponentModel.lean#L219).

A component’s local phase scores lift to the product of all choices. If a
seven-cycle uses the five-label mask and erases its pivot when its
designated reciprocal edge for that phase is selected in a different
component, it suffices that each such edge survives at most three sevenths
of its component’s phases. The
resulting mean retention is at least three fifths. For the other case,
charged components choosing a reciprocal edge into a two-vertex component
have distinct targets, since that component has only one edge. [Lifting local scores](OnlineReachabilityPreservers/CoupledComponentPhaseBudgets.lean#L16) · [Seven-cycle repair budget](OnlineReachabilityPreservers/CoupledComponentPhaseBudgets.lean#L45) · [Distinct charge targets](OnlineReachabilityPreservers/CoupledComponentPhaseBudgets.lean#L113).

The coupled selection theorem combines the phase and charge bounds. It
chooses one assignment, erases a pivot when its designated reciprocal edge
is present in the initial masks, and keeps at least three fifths of the
vertices. A retained vertex can have at most one retained incident edge
whose reciprocal edge also survives. The theorem assumes the supplied local masks, pivot data,
and reciprocal involution. [Phase data](OnlineReachabilityPreservers/CoupledComponentSelection.lean#L22) · [Coupled selection](OnlineReachabilityPreservers/CoupledComponentSelection.lean#L255).

In coordinates, keep paths of one or two vertices in full and use the
three residue phases for longer paths. Ordinary cycles of length other
than four use rotations of the degree-one mask, with the single deficit
at length seven. An uncharged
seven-cycle uses the five-label rotations and the designated port from the
pivot to its next vertex. If both neighbors of the pivot survive, one
has to be that next vertex. [Path phase plan](OnlineReachabilityPreservers/DegreeTwoLocalPhaseTemplates.lean#L49) · [Ordinary cycle phase plan](OnlineReachabilityPreservers/DegreeTwoLocalPhaseTemplates.lean#L104) · [Five-label cycle phase plan](OnlineReachabilityPreservers/DegreeTwoLocalPhaseTemplates.lean#L166).

The coordinate plans now yield a simultaneous selection for any finite
square-free graph of maximum degree two whose oriented edges have an
involutive reciprocal pairing in different components that commutes
with orientation reversal. At least three fifths of all vertices survive,
and at most one incident edge at each retained vertex has both its
endpoints and both reciprocal endpoints retained. [Transport of masks and ports](OnlineReachabilityPreservers/DegreeTwoComponentPhaseTransport.lean#L142) · [Constructed phase data](OnlineReachabilityPreservers/DegreeTwoComponentPhaseTransport.lean#L212) · [Degree-two reciprocal selection](OnlineReachabilityPreservers/DegreeTwoComponentPhaseTransport.lean#L252).

The residual incidence graph has one vertex for each occupied unmarked
row-label pair. Components stay within their rows and inherit their degree
bound. With maximum degree two, a half-four-free system with compatible
marks has no four-cycles in this graph.
Half-two exclusion pairs each oriented edge with the same oriented endpoints
on its unique opposite row. The pairing is involutive and commutes with
reversal. Thus the joint selection applies to these actual row incidences,
including when residual seven-cycles occur. [Four-cycle exclusion](OnlineReachabilityPreservers/HalfFiveReciprocalIncidenceGraph.lean#L117) · [Reciprocal involution](OnlineReachabilityPreservers/HalfFiveReciprocalIncidenceGraph.lean#L182) · [Selection on row incidences](OnlineReachabilityPreservers/HalfFiveReciprocalIncidenceGraph.lean#L239).

**Degree-two residual rows including seven-cycles.** The joint
selection on simple half-four-free rows with compatible marks keeps every
marked incidence and at least three fifths of the original incidence mass. If an opposite comparison
survives on both rows, its four eligible occurrences were selected, or
it is already handled by a compatible mark. The resulting sublists
have at most one opposite partner per occurrence. Under the half-five
hypothesis and the original mass assumptions, this gives all four
frozen caps at the original vertex and path budgets and retains at
least one two-hundred-fiftieth of the original mass. The maximum
degree two condition on the residual row graphs is required. [Three-fifths sublists](OnlineReachabilityPreservers/HalfFiveReciprocalDegreeTwoCleaning.lean#L229) · [Indexed frozen caps](OnlineReachabilityPreservers/HalfFiveReciprocalDegreeTwoCleaning.lean#L277) · [Distinct nonempty frozen caps](OnlineReachabilityPreservers/HalfFiveReciprocalDegreeTwoCleaning.lean#L297).

The reciprocal selection now also accepts variable credits per component.
The probability bound is needed at the reciprocal edge of each designated
pivot port. Distinct charged components use disjoint edges of a fixed
degree-one mask, so its retained vertex count is at least twice the number
of charges it receives. A fixed mask that keeps two thirds of its component
has sufficient surplus to cover one unit per such charge. [Variable component credits](OnlineReachabilityPreservers/FiniteCoordinateAveraging.lean#L124) · [Reciprocal selection with credits](OnlineReachabilityPreservers/CoupledComponentSelection.lean#L237) · [Distinct edge slots](OnlineReachabilityPreservers/CoupledComponentPhaseBudgets.lean#L214) · [Fixed mask surplus](OnlineReachabilityPreservers/CoupledComponentPhaseBudgets.lean#L230).

**Mixed residual components.** Components are treated separately within
each row. A forest component can have arbitrary degree and supply a fixed
degree-one mask retaining at least two thirds of its labels. Other components may
have degree at most two, including seven-cycles. A seven-cycle whose
reciprocal edge lies in a fixed mask can use the surplus of that mask,
with different charges taking disjoint selected edges. The joint selection
keeps at least three fifths of the original incidence mass and all marked
incidences in the intermediate sublists. On simple half-five-free input
with compatible marks and the original mass assumptions, the indexed and distinct nonempty witnesses
satisfy the original budgets and all four caps, with at least one
two-hundred-fiftieth of the original mass. [Component-local coordinates](OnlineReachabilityPreservers/DegreeTwoComponentModel.lean#L90) · [Cycle-local square exclusion](OnlineReachabilityPreservers/HalfFiveReciprocalIncidenceGraph.lean#L73) · [Mixed graph selection](OnlineReachabilityPreservers/MixedComponentPhaseSelection.lean#L531) · [Indexed mixed component caps](OnlineReachabilityPreservers/HalfFiveMixedResidualSelection.lean#L174) · [Distinct nonempty mixed component caps](OnlineReachabilityPreservers/HalfFiveMixedResidualSelection.lean#L193).

A component of arbitrary degree can use a fixed mask whenever it admits
an induced degree-one selection retaining at least two thirds of its
vertices. This includes cyclic components with such a certificate.
Only the remaining components require maximum degree two. The same
original-average caps and mass retention follow under the stated
half-five, marking, and input hypotheses. [Fixed mask selection](OnlineReachabilityPreservers/MixedComponentPhaseSelection.lean#L513) · [Indexed fixed mask caps](OnlineReachabilityPreservers/HalfFiveMixedResidualSelection.lean#L228) · [Distinct nonempty fixed mask caps](OnlineReachabilityPreservers/HalfFiveMixedResidualSelection.lean#L247).

In a residual row graph, an edge that fails the consecutive common-label
test belongs to a triangle. An intermediate shared label is also unmarked
by the compatibility condition, and it gives both other sides of the
triangle on the same row. Thus on triangle-free residual rows every edge
is a consecutive opposite link. Half-five exclusion then rules out cycles
of length at most five in these rows without a degree bound. [Link or residual triangle](OnlineReachabilityPreservers/HalfFiveResidualTriangles.lean#L15) · [Short-cycle exclusion](OnlineReachabilityPreservers/HalfFiveResidualTriangles.lean#L51).

A fixed degree-one selection can pay for an opposite-edge charge only
at a selected edge, so selected vertices with no selected neighbor do
not need to reserve credit. If the component has \(s\) vertices, the
selection keeps \(m\) of them, and \(a\) of those have a selected
neighbor, the fixed selection suffices when \(6s+a\le10m\). The
half-five bounds also apply when each residual component has such a mask
or maximum degree two. [Occupied endpoint bound](OnlineReachabilityPreservers/CoupledComponentPhaseBudgets.lean#L159) · [Indexed half-five bounds](OnlineReachabilityPreservers/HalfFiveMixedResidualSelection.lean#L282) · [Distinct nonempty half-five bounds](OnlineReachabilityPreservers/HalfFiveMixedResidualSelection.lean#L301).

A cycle with one or more leaves at a single attachment vertex has a
fixed degree-one mask that funds all its retained edges. Use blocks of
three on the cycle, followed by an alternating block of size zero, two
or four. The attachment vertex is omitted, so every leaf is retained
as an isolated vertex in the selection. The theorem transports this mask and its
budget to any residual component with the stated coordinates. [Budget on cycle coordinates](OnlineReachabilityPreservers/CycleWithLeavesBudget.lean#L46) · [Transport to component](OnlineReachabilityPreservers/CycleWithLeavesBudget.lean#L220).

A component can also use a finite family of degree-one masks retaining
three fifths on average and keeping each edge in at most three sevenths
of the phases. Such components participate in the reciprocal repair
alongside fixed masks and degree-two components. One concrete case is a
seven-cycle with a three-vertex pendant path. Its seven phases each
retain six of the ten vertices. [Safe phases on the pendant path](OnlineReachabilityPreservers/SevenCycleThreePathPhases.lean#L67) · [Indexed bounds with local masks](OnlineReachabilityPreservers/HalfFiveMixedResidualSelection.lean#L336) · [Distinct nonempty bounds with local masks](OnlineReachabilityPreservers/HalfFiveMixedResidualSelection.lean#L355).

**Seven-cycle with a leaf.** The nine-row example is half-five-free. Its long residual row is a seven-cycle
with a leaf, has maximum degree three, and an induced degree-one subset
can keep at most five of its eight vertices. It therefore fails the
two-thirds-or-degree-two criterion. The budgeted criterion applies to
the actual unmarked system. [Half-five exclusion](OnlineReachabilityPreservers/HalfFiveSevenCycleLeafAudit.lean#L36) · [Earlier criterion fails](OnlineReachabilityPreservers/HalfFiveSevenCycleLeafAudit.lean#L245) · [Budgeted criterion holds](OnlineReachabilityPreservers/HalfFiveSevenCycleLeafAudit.lean#L226).

An edge can be subdivided by three vertices when at least one of its
endpoints is retained in every phase and each of the three nonempty
endpoint patterns occurs in at most three sevenths of the phases. Add
exactly two of the new vertices in each phase. The resulting masks still
have induced maximum degree one, retain the three-fifths bound on average,
and keep each edge in at most three sevenths of the phases. The four new
edges inherit the same pattern bounds, so the subdivision can repeat. [Degree-one masks](OnlineReachabilityPreservers/ThreeVertexSubdivisionPhases.lean#L77) · [Repeatable endpoint counts](OnlineReachabilityPreservers/ThreeVertexSubdivisionPhases.lean#L261) · [Edge-frequency bound](OnlineReachabilityPreservers/ThreeVertexSubdivisionPhases.lean#L280) · [Average mass](OnlineReachabilityPreservers/ThreeVertexSubdivisionPhases.lean#L338).

### Reversing selected rows outside short cycles

A simple row family with full exclusion through cutoff `k` retains that
exclusion after adding reverse copies of selected rows whose incidence
vertices lie on no cycle of length at most `2k`. Short cycles elsewhere in
the incidence graph are allowed. A bridge using a reverse copy
would have every row projecting to the same original row. Its two possible
orientations have opposite comparisons, and a larger bridge needs more than
two distinct rows. A bridge using only forward copies would already occur in
the original family.

[Cycle condition](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1201) · [Bridge owners](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1343) · [Selected reverse copies](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L259).

### Selective reversal at exact half-bridge maxima

Selective reversal also preserves half exclusion through the same cutoff
when the forward copies retain their relative arrival order. A reverse
copy of a row outside the short incidence cycles may therefore take the
arrival slot of any other row. The exact vertex and row budgets stay
fixed. When the reverse row is longer than the removed row, this exchange
increases total incidence mass. The distinct nonempty version uses
half-two exclusion to certify that the longer reverse row is distinct.

It follows that every row outside incidence cycles of length at most `2k`
has minimum row length at an indexed half-free maximum through cutoff `k`.
The same holds at a distinct nonempty maximum when `k ≥ 2`. In that case,
every longer-than-average row lies on an incidence cycle of length at
most `2k`.

[Half-bridge preservation with arrival order](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L271) · [Indexed maximum](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L352) · [Distinct nonempty maximum](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L374) · [Cycles through longer-than-average rows](OnlineReachabilityPreservers/OppositeOrientationFullThree.lean#L438).

### Missing incidences at bridge-free maxima

A bridge of size \(s\) has a simple cycle of length \(2s\) in the incidence
graph, with both edges of each bridge comparison. If appending a missing
vertex to a row creates a bridge, its incidence cycle uses the new edge.
The rest of the cycle gives a walk from the row to the vertex in the
original incidence graph.

At an indexed maximum with either form of bridge exclusion through
cutoff \(k\), every missing row–vertex incidence therefore has an
original connecting walk of length at most \(2k-1\). Otherwise the
append would increase mass by one within the same two budgets. The
distinct nonempty maximum has the same property at \(k\ge 2\).
A duplicate of the enlarged row would give a parallel comparison,
excluded already at size two.

[Bridge cycle](OnlineReachabilityPreservers/MarkedCyclePairCleaning.lean#L124) · [Preservation under an append](OnlineReachabilityPreservers/ShortIncidenceSaturation.lean#L105) · [Indexed maximum](OnlineReachabilityPreservers/ShortIncidenceSaturation.lean#L157) · [Distinct nonempty maximum](OnlineReachabilityPreservers/ShortIncidenceSaturation.lean#L199).

### Feasible positions for a missing vertex

For an admissible family, when a single row gains comparisons while
retaining its prior order, check each added comparison individually. A bridge uses any row at most
once, so a violation uses at most one added comparison. This applies
both to full exclusion and to half exclusion in the original arrival order.

For simple rows, insert a missing vertex \(x\) at position \(t\). If
\(x\to u\) would enable a forbidden bridge, then \(t\) must exceed the
original rank of \(u\). If \(v\to x\) would enable a forbidden bridge, then \(t\) must be
at most the original rank of \(v\). These bounds characterize all legal
positions. A legal position exists exactly when every required predecessor
precedes every required successor.

At an exact maximum, a legal insertion would increase mass by one within
the same budgets. Every missing incidence therefore has two forbidden
comparisons \(x\to u\) and \(v\to x\) with the rank of \(v\) at most the rank
of \(u\). The distinct nonempty form takes cutoff at least two.

[One-row comparison test](OnlineReachabilityPreservers/IncidenceInsertionObstructions.lean#L103) · [Position bounds](OnlineReachabilityPreservers/IncidenceInsertionObstructions.lean#L202) · [Existence criterion](OnlineReachabilityPreservers/IncidenceInsertionObstructions.lean#L231) · [Indexed maximum](OnlineReachabilityPreservers/IncidenceInsertionObstructions.lean#L277) · [Distinct nonempty maximum](OnlineReachabilityPreservers/IncidenceInsertionObstructions.lean#L320).

### Replacing an entire row

In an admissible family, replace any one row while keeping the other rows
in their original positions. The resulting family is admissible exactly
when each comparison in the replacement row is individually permitted.
A violating bridge can use the replaced row only once. If its comparison
were an old comparison, the entire bridge would already occur in the
original family.

At an exact maximum, every row is therefore a longest simple sequence
whose forward comparisons are individually permitted at that row. The
distinct nonempty version uses cutoff at least two. In that case, a longer
admissible replacement is nonempty and cannot duplicate an unchanged row.

[Replacement criterion](OnlineReachabilityPreservers/IncidenceInsertionObstructions.lean#L34) · [Indexed maximum](OnlineReachabilityPreservers/IncidenceInsertionObstructions.lean#L352) · [Distinct nonempty maximum](OnlineReachabilityPreservers/IncidenceInsertionObstructions.lean#L364).

### Counting forbidden comparisons on an ordered subset

Take any ordered list of \(m\) distinct labels. Join two ranks when the
forward comparison between their labels is permitted in the selected row.
Every clique yields a simple replacement that preserves bridge exclusion.
At an exact maximum, the clique number is at most the current row length \(\ell\).
This applies in both bridge modes, including distinct nonempty maxima
at cutoff at least two.

If \(B\) is the number of forbidden forward comparisons on the chosen
subset, Turán's theorem gives \(\binom m2\le B+t(m,\ell)\), where
\(t(m,\ell)\) is the Turán number. For positive \(\ell\) it also gives
\(m^2\le \ell m+2\ell B\). The chosen order may reverse the order of
labels on a different row.

[Indexed maximum clique bound](OnlineReachabilityPreservers/IncidenceForbiddenComparisonDensity.lean#L71) · [Distinct nonempty maximum clique bound](OnlineReachabilityPreservers/IncidenceForbiddenComparisonDensity.lean#L82) · [Forbidden pair membership](OnlineReachabilityPreservers/IncidenceForbiddenComparisonDensity.lean#L102) · [Exact Turán bound](OnlineReachabilityPreservers/IncidenceForbiddenComparisonDensity.lean#L116) · [Quadratic bound](OnlineReachabilityPreservers/IncidenceForbiddenComparisonDensity.lean#L138).

### Short connections through other rows

In an admissible family, suppose adding a comparison between two distinct
labels at row \(i\) would create a forbidden bridge through cutoff \(k\).
Replace row \(i\) by the two labels in the proposed order. The violating
bridge uses that row and its two incident edges in the incidence cycle.
Removing the row and those edges leaves a walk of length at most \(2k-2\)
between the labels, using only the original other rows.

Consequently, on an ordered subset of \(m\) labels, the set of forbidden
forward pairs lies among the pairs connected by these short walks. The
Turán lower bound for forbidden pairs therefore bounds these connected
pairs from below at indexed maxima and, for cutoff at least two, at
distinct nonempty maxima. Both bridge modes are covered.

[Walk through other rows](OnlineReachabilityPreservers/IncidenceForbiddenComparisonWalks.lean#L56) · [Inclusion of forbidden pairs](OnlineReachabilityPreservers/IncidenceForbiddenComparisonWalks.lean#L146) · [Count of short connections](OnlineReachabilityPreservers/IncidenceForbiddenComparisonWalks.lean#L173).

### Insertion obstructions after trimming a longer row

Among exact maxima, choose a family minimizing the sum of squared row
lengths. Suppose one row is at least two labels longer than another.
Delete one label from the longer row. Every missing label of the shorter
row still has two conflicting insertion bounds in the trimmed family.
Otherwise a legal insertion there would restore the original total mass
and reduce the sum of squares.

The argument applies in both bridge modes. The distinct nonempty version
uses cutoff at least two. The two changed rows are long enough that a
duplicate would give a parallel comparison of size two, and the proof
checks both budgets through the fixed vertex and row sets.

[Indexed minimum-square maximum](OnlineReachabilityPreservers/IncidenceBalancedMaximumObstructions.lean#L53) · [Distinct nonempty minimum-square maximum](OnlineReachabilityPreservers/IncidenceBalancedMaximumObstructions.lean#L65) · [Indexed obstruction after trimming](OnlineReachabilityPreservers/IncidenceBalancedMaximumObstructions.lean#L181) · [Distinct nonempty obstruction after trimming](OnlineReachabilityPreservers/IncidenceBalancedMaximumObstructions.lean#L197).

### Short cycles through incidences of longer rows

At a maximum minimizing squared row lengths, take a row at least two
labels longer than another and remove one incidence of the longer row.
The shorter row still reaches any missing label by an incidence walk of
length at most \(2k-1\). For a label already in the shorter row, its
original incidence gives a walk of length one. Thus these routes can
avoid any specified incidence of the longer row.

For each incidence of the longer row, route between its endpoints by
using another label of that row and the two short walks through the
shorter row. This supplies an original incidence cycle containing the
specified edge, of length at most \(4k\). If a short incidence trail
already uses that edge to reach a missing label from the shorter row,
the bound improves to \(4k-2\) in the indexed case. The indexed
all-incidences result uses positive cutoff and the distinct nonempty
result uses cutoff at least two.

[Indexed walk after trimming](OnlineReachabilityPreservers/IncidenceBalancedMaximumRouteCycles.lean#L25) · [Distinct nonempty walk after trimming](OnlineReachabilityPreservers/IncidenceBalancedMaximumRouteCycles.lean#L52) · [Cycle using an incidence on a short trail](OnlineReachabilityPreservers/IncidenceBalancedMaximumRouteCycles.lean#L191) · [All long-row incidences, indexed](OnlineReachabilityPreservers/IncidenceBalancedMaximumRouteCycles.lean#L267) · [All long-row incidences, distinct nonempty](OnlineReachabilityPreservers/IncidenceBalancedMaximumRouteCycles.lean#L281).

### Degree balancing at a fixed row-length profile

Every admissible row-length profile has a representative minimizing the
sum of squared label degrees. Starting at a maximum and keeping every row
length preserves the maximum mass, including the choice of a
minimum-square row-length profile. In a degree minimizer, replacing a
label on one row by a missing label of degree at least two lower would
reduce the degree square sum. Every insertion position after the deletion
must therefore violate admissibility, subject to the stated row-length
and cutoff conditions for distinct nonempty families.

Each blocked replacement gives a short walk from the row to the missing
label that avoids the erased incidence. For two labels whose degrees
differ by at least two, take two rows containing the higher-degree label
and missing the lower-degree one. The walks show that at least one of
their incidences at the higher-degree label lies on a cycle of length at
most \(4k\). For distinct nonempty rows this step uses two rows of length
at least two and cutoff at least two.

After removing all incidences on cycles of length at most \(4k\) in the
original incidence graph, the degree of any label is at most one more
than the original degree of any comparison label. For a degree gap of
at least two, rows already containing the comparison label count toward
its degree. In the distinct nonempty case a singleton at the
higher-degree label can also be charged to the singleton at the
comparison label, which optimality forces to exist. At most one
uncharged incidence remains in this case. A retained-mass bound for
this removal is still open.

[Indexed minimizing representative](OnlineReachabilityPreservers/IncidenceDegreeBalanceObstructions.lean#L156) · [Distinct nonempty minimizing representative](OnlineReachabilityPreservers/IncidenceDegreeBalanceObstructions.lean#L166) · [Indexed two-incidence cycle guarantee](OnlineReachabilityPreservers/IncidenceDegreeBalanceObstructions.lean#L304) · [Distinct nonempty two-incidence cycle guarantee](OnlineReachabilityPreservers/IncidenceDegreeBalanceObstructions.lean#L324) · [Indexed residual degree bound](OnlineReachabilityPreservers/IncidenceDegreeBalanceObstructions.lean#L438) · [Distinct nonempty residual degree bound](OnlineReachabilityPreservers/IncidenceDegreeBalanceObstructions.lean#L464).

### Cleaning away short cycles at overloaded endpoints

Select an exact maximum that minimizes the sum of squared row lengths.
Keep its row lengths and choose the representative minimizing the sum of
squared label degrees. Remove an incidence if it lies on an original
cycle of length at most \(4k\) and either endpoint originally exceeds its
cap of four times its original average.

Every row above that cap has all its incidences in such short cycles,
by comparison with a row at or below the original average. At a
label above its cap, the degree bound on incidences outside short cycles
controls the remaining degree, by comparison with a label at or below
the original floor average. The kept rows are sublists of the original
rows, so admissibility is preserved. The indexed result requires positive
cutoff and the distinct nonempty maximum uses cutoff at least two.

If the deletion loses at most one quarter of the original incidences,
peeling at the starting averages fits both budgets and all four caps
and retains at least one quarter of the original mass. The output can
be taken distinct and nonempty at cutoff at least two when the original
average row length exceeds four.

The lost mass is at most the mass in overlong rows plus the cyclic
incidences at labels of above-cap degree. At the selected indexed
maximum, either one of these two masses exceeds an eighth of the original
mass or a frozen-cap cleaning witness exists. The two overload cases
still require an unrestricted argument.

[Indexed maximum](OnlineReachabilityPreservers/IncidenceExtremalCycleCleaning.lean#L103) · [Distinct nonempty maximum](OnlineReachabilityPreservers/IncidenceExtremalCycleCleaning.lean#L134) · [Indexed frozen caps](OnlineReachabilityPreservers/IncidenceExtremalCycleCleaning.lean#L175) · [Distinct nonempty frozen caps](OnlineReachabilityPreservers/IncidenceExtremalCycleCleaning.lean#L209) · [Overload mass bound](OnlineReachabilityPreservers/IncidenceExtremalCycleCleaning.lean#L248) · [Overload or cleaning at a maximum](OnlineReachabilityPreservers/IncidenceExtremalCycleCleaning.lean#L301).

### Directed detours for conflicting insertion bounds

A blocked comparison in an admissible family has a certificate that
records whether it supplies the river or one of the arcs of the bridge.
If conflicting bounds on inserting \(x\) prescribe opposite placements
with endpoints \(v\) before \(u\) in the old row, their river certificates
give directed detours \(v\) to \(x\) and \(x\) to \(u\) on other rows.

When the detours' total number of arcs plus one fits the cutoff, they
must share a supporting row in full mode. With disjoint supporting
rows, taking the first intersection along the first detour and keeping
the rest of the second gives an original bridge. If the first detour
already visits \(u\), its prefix to \(u\) can be used instead.
In half mode this prefix leaves an exception when its final arc is
later than the original row. The visit cannot be the first or final
step of the first detour, so the exception can arise only from cutoff
five onward under the combined length bound.

The checked cutoff-five example has two river certificates on disjoint
supporting rows. The first passes through \(u\) on a later row before
continuing to \(x\). Both certificates block the corresponding
placements, and the original family is half-free at every cutoff.
The general blocked-insertion result also records the arc-certificate,
equal-endpoint and excessive combined length cases.

[Certificate roles](OnlineReachabilityPreservers/IncidenceDirectedComparisonSplicing.lean#L43) · [Detour splicing](OnlineReachabilityPreservers/IncidenceDirectedComparisonSplicing.lean#L248) · [Blocked insertion](OnlineReachabilityPreservers/IncidenceDirectedComparisonSplicing.lean#L321) · [Cutoff-five exception](OnlineReachabilityPreservers/IncidenceDirectedComparisonSplicing.lean#L419).

### The order on a shared detour row

At a first shared supporting row, if the first detour has not met any
label of the second through the departure label of its common arc,
the row must put the second detour's arrival label before the first
detour's departure label whenever the shortcut would fit the cutoff.
The shortcut uses the first detour's prefix before the common arc,
one arc on the common row, the second detour's suffix after its common
arc, and the original river. In half mode the second detour's final
arc must precede the original river. The shortcut preserves that
chronological condition.

A visit to the upper endpoint along the first detour also gives a
forbidden comparison from that endpoint to the missing label. The
suffix of the first detour witnesses it while keeping the same final
arc. Together with the other forbidden comparison this gives a
conflict with equal endpoints. When choosing a conflicting pair, this
allows the late-terminal alternative to be replaced by equality.

For a fixed strict pair with two river certificates, suppose the
combined number of detour arcs plus one fits the cutoff and the upper
endpoint has no forbidden reverse comparison. The backward ordering
holds without a label-disjointness assumption. The first vertex contact
cannot occur before or at the departure label of the first shared arc.
Otherwise splicing at that contact would give a prohibited bridge.
These statements constrain short river certificates. The arc and
overlong detour cases still need separate analysis.

[Shortcut on the first common row](OnlineReachabilityPreservers/IncidenceDirectedComparisonSplicing.lean#L483) · [Conflicting bounds with disjoint detour labels](OnlineReachabilityPreservers/IncidenceDirectedComparisonSplicing.lean#L566) · [Choosing a conflict pair](OnlineReachabilityPreservers/IncidenceDirectedComparisonSplicing.lean#L614) · [Backward row without label disjointness](OnlineReachabilityPreservers/IncidenceDirectedComparisonSplicing.lean#L696).

### Short directed cycles from conflicting river detours

Take two river detours for strict conflicting bounds in a row. The old
row orders the lower endpoint before the upper endpoint. When the sum
of the two detour lengths plus one fits the cutoff, there is a directed
closed walk of length at most \(k-2\) on their original labels and
supporting rows. If the first detour visits the upper endpoint, its
suffix and the second detour close the walk. Otherwise the earliest
shared row gives the backward comparison that closes it. In half mode
the second detour's final arc must precede the original river.

A shortest nonempty closed comparison walk within prescribed label and
row supports has distinct labels apart from its closing endpoint and
distinct supporting rows. An interior repeated label gives a shorter
closed subwalk. If two steps use the same row, its local order gives a
shortcut around one of the two complementary portions of the walk.
This yields a directed cycle using only labels and rows of the two
detours, with no supporting row equal to the row being edited.

Through cutoff five the cycle is either a pair of opposite comparisons
on different rows or a directed row triangle. The latter has the same
type as the triangles used in existing repair results. This conclusion
covers strict conflicts with two river certificates whose lengths fit
the combined bound.

[Closed walk within the detours](OnlineReachabilityPreservers/IncidenceDirectedReturnCycles.lean#L167) · [Shortest cycle with supported labels and rows](OnlineReachabilityPreservers/IncidenceDirectedReturnCycles.lean#L329) · [Short cycle from conflicting rivers](OnlineReachabilityPreservers/IncidenceDirectedReturnCycles.lean#L399) · [Opposite pair or directed triangle](OnlineReachabilityPreservers/IncidenceDirectedReturnCycles.lean#L445).

### Consecutive splitting without short directed cycles

A bridge of size at most the cutoff on convex disjoint row pieces
either projects to an old bridge or gives a directed comparison
cycle of no greater size. The cycle uses only labels and parent rows
belonging to the proposed bridge. A comparison on those parent rows
that runs backward between two labels of the proposed arc chain closes
a directed walk there. If all comparisons on those rows between those
labels run forward, the chain positions give a common order
for this witness. Convexity keeps all arc parents distinct from the
river parent, and shortening preserves the final arc's parent.

If the original comparisons have no directed cycle through the
cutoff, convex disjoint pieces in parent arrival order preserve
admissibility. This applies to the consecutive blocks at a fixed
row width. Projecting the strict comparisons in vertex copies also
preserves the absence of short directed cycles and forbids a short
return between copies of a label. The vertex split therefore
preserves both bridge modes under this same hypothesis.

Splitting vertices and then rows at the original upper caps, followed
by frozen peeling, fits the original budgets and all four caps and
retains at least one sixteenth of the original incidence mass. The
indexed statement assumes positive budgets and mass at least each
budget. The distinct nonempty version uses cutoff at least two and
the established transfer from indexed cleaning, which constructs a
separate witness when the starting mean row length is at most four.

[Bridge or original cycle](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L18) · [Safe consecutive row split](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L326) · [Projection of directed cycles](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L337) · [Indexed frozen cleaning](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L419) · [Distinct nonempty frozen cleaning](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L451).

### Splitting with a cycle bound two below the cutoff

The old exclusion of parallel comparisons improves the obstruction
bound by two. Two projected arcs on the same parent row either admit
a forward shortcut between their first and last endpoints or supply
a shorter cycle using the interval between the arcs. The first and
last projected arcs cannot have the same parent under the short
cycle hypothesis. The forward shortcut on that parent would give
an old parallel comparison between the river endpoints. If an
interior arc and the river have the same parent, the
disjoint convex pieces also give a shorter cycle or contradict their
disjointness.

It follows that the two splitting operations preserve admissibility
when all directed cycles through size \(k-2\) are excluded in the
original comparisons. At cutoff five it suffices to exclude opposite
comparison pairs and directed row triangles. Cycles of greater
length are permitted by this criterion.

The indexed and distinct nonempty frozen cleaning results keep
the original budgets and all four caps and retain at least one
sixteenth of the mass in this regime. The version after an earlier
incidence deletion applies in either mode when the surviving rows
satisfy the same directed-cycle condition. If the surviving mass is \(K\) and the original mass is \(M\), the bound
\(8(r+2)M \le 9rK\) suffices for retention \(M/r\), while every cap is
still measured against \(M\).

[Cycle bound two below the proposed bridge](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L91) · [Safe convex split through the shorter cycle cutoff](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L250) · [Original caps after an earlier loss](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L370) · [Indexed frozen witness](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L404) · [Distinct nonempty frozen witness](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L432) · [Opposite pairs and directed triangles](OnlineReachabilityPreservers/IncidenceShortCycleSplitPreservation.lean#L466).

### Splitting through cutoff five with opposite comparisons across pieces excluded

The row-split condition excludes an opposite pair when one comparison
joins labels in two pieces of its row and the reverse comparison lies
within an actual piece of another row. For rows indexed by arrival, excluding
this configuration is equivalent to the existing conflict graph having
no edges. Opposite pairs with both comparisons internal to pieces are
permitted, as are directed triangles. The proof covers arbitrary
disjoint ordered sublists as well as consecutive width blocks.

The projection uses the existing size-five split proof. Any bridge on
the pieces would project to a bridge with the same length and labels and
with each arc and river assigned to its parent row. The original exclusion
of parallel comparisons and the crossed-comparison condition ensure that
these parent rows are distinct. Keeping pieces in parent arrival order
preserves the required final-arc chronology in half mode. An incidence
deletion covering the edges of the crossed-comparison graph suffices for
this projection in both bridge modes through cutoff five.

For frozen cleaning, the criterion concerns the actual width blocks after
vertex splitting. In half mode the vertex split separately needs the
absence of a return of length at most \(k-3\) between distinct copies of the
same label. Full exclusion is preserved by vertex splitting. With surviving mass \(K\) and original mass
\(M\), the original budgets and all four caps are attained with mass
at least \(M/r\) under \(8(r+2)M \le 9rK\). The earlier indexed and distinct nonempty
results follow from excluding all opposite comparisons, with retention
\(M/16\) at the original mass. The unrestricted original-average result
still requires control of the mass lost in meeting the split conditions.

[Exact conflict graph](OnlineReachabilityPreservers/HalfFiveOppositeOnlySplit.lean#L21) · [Projection preserving every row and label](OnlineReachabilityPreservers/HalfFiveOppositeOnlySplit.lean#L45) · [Cut-conflict deletion](OnlineReachabilityPreservers/HalfFiveOppositeOnlySplit.lean#L98) · [Consecutive width blocks](OnlineReachabilityPreservers/HalfFiveOppositeOnlySplit.lean#L134) · [Cleaning with the copied-piece condition](OnlineReachabilityPreservers/HalfFiveOppositeOnlySplit.lean#L296) · [Opposite-free cleaning after an earlier loss](OnlineReachabilityPreservers/HalfFiveOppositeOnlySplit.lean#L224) · [Indexed opposite-free cleaning](OnlineReachabilityPreservers/HalfFiveOppositeOnlySplit.lean#L261) · [Distinct nonempty opposite-free cleaning](OnlineReachabilityPreservers/HalfFiveOppositeOnlySplit.lean#L275)

### Repairing short crossed comparisons at the original width

After the vertex split, take consecutive row blocks of width
\(L=\lfloor4M/p\rfloor\). For every opposite pair in which one
comparison crosses a cut and its reverse stays inside one block,
assume the ranks of the crossed endpoints differ by at most \(s\).
Its later endpoint lies among the first \(s\) positions of its block.
The existing boundary mask deletes those positions from every
noninitial block. This removes every crossed conflict and preserves
the input bridge exclusion through cutoff five, including the
required arrival order in half mode.

Charge each deletion to its row, its preceding cut, and its offset
from the cut. Thus a row of length \(a\) contributes at most
\(s\lfloor a/L\rfloor\) deletions. When \(16s\le L\), at most \(M/16\)
incidences are deleted. With the short-return condition on the
vertex split in half mode, the surviving rows can be fitted to both
original budgets. The resulting witness has all four original-average
caps and mass at least \(M/37\). The span condition is a sufficient
hypothesis for this repair. The unrestricted cleaning proof still
requires a bound or a different repair for long crossed comparisons.

[Boundary deletion](OnlineReachabilityPreservers/FullReturnBoundaryCover.lean#L14) · [Preservation through cutoff five](OnlineReachabilityPreservers/HalfFiveRightRankBands.lean#L22) · [Per-row deletion bound](OnlineReachabilityPreservers/FullReturnBoundaryCover.lean#L30) · [Scaled deletion budget](OnlineReachabilityPreservers/FullReturnBoundaryCover.lean#L132) · [Cleaning at the original averages](OnlineReachabilityPreservers/HalfFiveRightRankBands.lean#L72) · [Fitting retained sublists to the original budgets](OnlineReachabilityPreservers/LocalFrozenCleaning.lean#L1032)

### Half-six repair at degree and path boundaries

At degree width \(D\), rank each occurrence of a vertex among its
incident rows in arrival order. A short return between different copies
of that vertex can change the chronology of a projected bridge. If the
return's two end occurrences differ by at most \(s_D\) ranks, the later
one lies among the first \(s_D\) positions of a noninitial degree block.
Delete those initial positions. For half-six exclusion the relevant
returns have at most three steps. The number of deletions is at most
\(s_D\sum_v\lfloor\deg(v)/D\rfloor\).

Keep the original path block indices after these deletions. At path width
\(L\), use the row boundary mask for a span of \(s_L\). It is enough to
bound the rank spans of the crossed opposites and the crossed two-step
returns whose interval is used by a full three-bridge in the copied
parent rows. Lift the surviving comparisons to the repaired parents
to preserve half-six exclusion.

If \(32s_D\le D\) and \(32s_L\le L\), each mask costs at most \(M/32\),
so their union leaves at least \(15M/16\) incidences before fitting.
With the original-average widths \(D=\lfloor4M/n\rfloor\) and
\(L=\lfloor4M/p\rfloor\), the fitted system has mass at least \(M/37\)
and all four original-average caps within both original budgets.
The two rank-span bounds are hypotheses of this cleaning result.

[Degree-band preservation](OnlineReachabilityPreservers/DegreeReturnRankBands.lean#L106) · [Degree-band count](OnlineReachabilityPreservers/DegreeReturnRankBands.lean#L123) · [Crossed interval span](OnlineReachabilityPreservers/HalfSixRankBandRepair.lean#L21) · [Preservation with both deletions](OnlineReachabilityPreservers/HalfSixRankBandRepair.lean#L129) · [Mass after both deletions](OnlineReachabilityPreservers/HalfSixRankBandRepair.lean#L141) · [Half-six cleaning at the original averages](OnlineReachabilityPreservers/HalfSixRankBandRepair.lean#L180)

For half cutoff six with unique row intersections, the degree-rank test
can focus on terminal patterns whose joins survive the vertex split.
The original terminal is the first and last label of the directed
cycle. Its two copies are also the river endpoint and last prefix
endpoint of the triangle. It suffices that one of the four pairs
of incidences across the two copies is within the degree band span
in the original occurrence order. The mask then removes the
chosen incidence of the later copy. The row-side span conditions and
the mass bound for the two masks still apply. This criterion concerns
half-six split safety for the specified widths.
[Extraction after deleting incidences](OnlineReachabilityPreservers/HalfSixTerminalBlockTest.lean#L95)
· [Terminal rank test](OnlineReachabilityPreservers/DegreeReturnRankBands.lean#L194)
· [Degree-band safety](OnlineReachabilityPreservers/DegreeReturnRankBands.lean#L201)
· [Two-axis safety](OnlineReachabilityPreservers/HalfSixRankBandRepair.lean#L212).

### Rank-band cleaning at the witness's own averages

Let \(M\) be the input mass. In the dense case, choose a rectangle of
the opposite-pruned input using at most a quarter of each original
budget. The dense case is \(M>392\max(n,p)\). One rectangle of mass
\(m\) with \(M\le73m\) suffices. Use its
widths \(D=\lfloor2m/n\rfloor\) and \(L=\lfloor2m/p\rfloor\).
For half-six, the terminal and interval spans must each be at most
one thirty-second of their respective widths. Opposite pruning gives unique intersections
and rules out crossed one-step returns in the copied parents. In full
mode at cutoff \(k\ge7\), vertex copying already preserves exclusion.
The tested crossed returns have at most \(k-5\) steps and must span at
most one sixteenth of the path width.

The masks retain at least \(15m/16\) incidences. The support bound at
these widths makes the two lower-cap peeling charges total at most
\(3m/4\). This leaves at least \(3m/16\) while fitting both original
budgets and attaining all four caps at the witness's own averages.
The indexed guarantee is \(M/392\), including the linear-mass case.
The distinct nonempty guarantee is \(M/7056\). The dense-case span
tests remain sufficient hypotheses on the chosen rectangle.

[Peeling after repair](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L18) · [Fitting a selected quarter](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L70) · [Indexed half-six witness](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L212) · [Indexed full witness](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L260) · [Distinct nonempty half-six witness](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L331) · [Distinct nonempty full witness](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L346)

For half-six cleaning, the selected quarter may instead pass the
focused terminal rank test at its degree width. Opposite pruning
already gives the unique intersections needed by that test. The row
interval test, one thirty-second span budgets, and condition \(M\le73m\)
on the selected quarter are the same. The indexed and distinct
nonempty witnesses retain at least \(M/392\) and \(M/7056\)
respectively within the original budgets and at their own averages.
Existence of a qualifying quarter for arbitrary dense inputs remains open.
[Focused quarter condition](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L136)
· [Indexed half-six witness](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L159)
· [Distinct nonempty half-six witness](OnlineReachabilityPreservers/RankBandOutputAverageCleaning.lean#L312).



### Starting-average cleaning using occupied widths

After splitting at the original-average widths, count only vertex
copies and path pieces that contain an incidence. An original support
of size \(d\) contributes at most \(\lceil d/D\rceil\) occupied
blocks at width \(D\). Summing this bound shows that the occupied
supports fit within \(5n/4\) vertices and \(5p/4\) rows. Both
bounds hold after further incidence deletions. If those deletions
preserve the cutoff and the remaining mass is \(K\), the fitter
keeps at least \(M/r\) at both original budgets and all four
starting-average caps whenever \(25(r+2)M\le32rK\).

Both original-width splits preserve half and full exclusion through
cutoff three on simple rows. With their mass intact, the new fit
retains at least \(M/8\). At cutoffs two and three this also gives
distinct nonempty outputs. In particular, half and full exclusion
coincide at cutoff two, so Lemma 39 with its printed half benchmark
holds at that cutoff for every feasible pair of positive exact
counts. The starting-average comparison between different half and
full exclusions beginning at cutoff three remains open in general.
[Occupied supports](OnlineReachabilityPreservers/OccupiedWidthFrozenCleaning.lean#L178)
· [Fit after deletions](OnlineReachabilityPreservers/OccupiedWidthFrozenCleaning.lean#L213)
· [Short cutoff fit](OnlineReachabilityPreservers/OccupiedWidthFrozenCleaning.lean#L274)
· [Distinct nonempty witnesses](OnlineReachabilityPreservers/OccupiedWidthFrozenCleaning.lean#L301)
· [Literal Lemma 39 at cutoff two](OnlineReachabilityPreservers/OccupiedWidthFrozenCleaning.lean#L321).


The occupied counts are exact sums of ceilings at any positive widths.
The bound \(5/4\) is asymptotically sharp on both supports simultaneously,
even for distinct nonempty systems excluding full bridges through any
prescribed finite cutoff. For each \(D\ge5\), use a regular core of
degree and length \(D+1\) and pad with disjoint singleton rows. The
chosen width on both original budgets is exactly \(D\), and each
occupied support is \(5/4-1/D\) times its budget.
[Exact split counts](OnlineReachabilityPreservers/OccupiedWidthFrozenCleaning.lean#L107)
· [Singleton padding](OnlineReachabilityPreservers/FrozenClippingMarginAudit.lean#L422)
· [Simultaneous support bounds](OnlineReachabilityPreservers/OccupiedWidthSupportSharpness.lean#L16).


### Reordering the supports cannot always give full exclusion

The ordered rows `[[0,1],[1,3],[2,3,0],[1,2]]` have unique
pairwise intersections and exclude every half bridge. Any ordering
of the same supports contains a full bridge of size three. The
three two-vertex rows join the hub \(1\) to the three labels on
the longer row. Two of the spokes point in the same direction
relative to the hub. The comparison between their tips on the
longer row completes a three-bridge.

For this example, the largest mass attainable by fully bridge-free
orders on sub-supports of the original rows is eight, down from
nine. Deleting label \(2\) from the long row attains eight and
excludes full bridges at every size. This rules out a conversion
that only reorders the original supports. Lemma 39 allows a full
witness using different supports.
[Opposite directions at the hub](OnlineReachabilityPreservers/FullThreeSupportReorderingAudit.lean#L22)
· [Original half exclusion](OnlineReachabilityPreservers/FullThreeSupportReorderingAudit.lean#L94)
· [Obstruction on unchanged supports](OnlineReachabilityPreservers/FullThreeSupportReorderingAudit.lean#L100)
· [Exact mass with deletions](OnlineReachabilityPreservers/FullThreeSupportReorderingAudit.lean#L125).

For a fan with \(s\ge2\) incoming spokes and a final row listing their
tips in arrival order, the original system has \(3s\) incidences and
excludes every half bridge. Any full-three-free reordering of subsets of
those same supports has mass at most \(2s+2\). At most two intact
spokes may keep their tips on the final row, because each pair of such
spokes must point in opposite directions at the hub. Reversing the first
spoke and keeping just the first two tips on the final row attains the
bound with distinct pairs that exclude every full bridge. The retained
fraction approaches \(2/3\). This bound applies only to witnesses
constrained to those supports.
[Original mass and distinctness](OnlineReachabilityPreservers/HalfOnlySpokeFan.lean#L28)
· [Half exclusion at every cutoff](OnlineReachabilityPreservers/HalfOnlySpokeFan.lean#L95)
· [Upper bound with deletions](OnlineReachabilityPreservers/HalfOnlySpokeFan.lean#L142)
· [All-size witness attaining the bound](OnlineReachabilityPreservers/HalfOnlySpokeFan.lean#L225).

A separate obstruction to deleting and reordering incidences comes
from the starting-average caps. For any finite bridge cutoff and
\(t\ge5\), build a regular full-bridge-free core of width \(t^2\)
on \(b\) paths and vertices, and add \(tb\) disjoint singleton paths
and vertices. Both original averages are exactly \(t\).
Retaining subsets of original path supports and applying only the
upper length cap leaves at most a fraction \(5/(t+1)\) of the
original mass. Applying the lower length cap to retained paths
excludes every padded singleton and improves the bound to \(4/(t+1)\).
The same bounds follow from the degree caps when retained vertex
degrees are bounded by their original degrees. Taking regular
prefixes in the core attains the stronger retention bound with
distinct nonempty full-bridge-free paths and all four original caps.
This is a restriction on cleaning arbitrary inputs while retaining
original supports or original vertex labels and incidence counts.
The example has no extremality hypothesis.
[Exact bounds and attaining prefixes](OnlineReachabilityPreservers/FrozenSupportRetentionAudit.lean#L42).

For these padded examples, cutting each regular core row into \(t\)
consecutive rank intervals of length \(t\) and copying the vertex labels
by the same interval keeps every core incidence. The layers have disjoint
labels, and each layer restricts the original rows, so any bridge would
project to an original bridge. Regular prefix degrees make every
layer degree exactly \(t\). The output uses \(tb\) paths and vertices, meets
all four original-average caps, and retains \(t/(t+1)\) of the original
mass. The construction relies on regular prefix degrees.
[Disjoint layers](OnlineReachabilityPreservers/RepeatedRegularPaths.lean#L20)
· [Regular rank intervals](OnlineReachabilityPreservers/SynchronizedRankLayers.lean#L17)
· [Padded-core witness within the original budgets](OnlineReachabilityPreservers/SynchronizedRankLayers.lean#L108).

Balanced incidence layers also exist without a regular-prefix assumption
when the input is biregular. For every positive number \(c\) of layers
dividing both original degrees, partition the incidences at each endpoint
into slots of size \(c\). The slot incidence system is \(c\)-regular on
both sides. Hall's theorem supplies a perfect matching, and removing it
reduces every slot degree by one. The resulting matchings color each
original incidence once. Every color at each original endpoint contains
exactly that endpoint's original degree divided by \(c\).
[Perfect matching](OnlineReachabilityPreservers/RegularIncidenceMatchings.lean#L13)
· [Matching factorization](OnlineReachabilityPreservers/RegularIncidenceMatchings.lean#L64)
· [Balanced coloring](OnlineReachabilityPreservers/RegularIncidenceMatchings.lean#L178).

Taking each color in the original order partitions each path into
sublists and assigns every original incidence to exactly one layer.
Copying vertices by color puts these layers on disjoint labels and keeps
the original path arrival order within each layer, so both kinds of
bridge exclusion survive at the original cutoff. For a regular
rectangular subsystem on \(n\) labels and \(p\) rows with degrees \(cd\)
and lengths \(c\ell\), the new budgets are \(cn\) and \(cp\). Each local
count becomes \(d\) or \(\ell\), and every original incidence is retained.
With cutoff and divided lengths at least two, all output rows are distinct
and nonempty. If these budgets and degrees fit the original limits, the
same construction gives the four starting-average caps. It assumes a
biregular subsystem with divisible degrees.
[Partition into sublists](OnlineReachabilityPreservers/BalancedIncidenceLayerPaths.lean#L145)
· [Mass-preserving path layers](OnlineReachabilityPreservers/BalancedIncidenceLayerPaths.lean#L315)
· [Starting-average caps](OnlineReachabilityPreservers/BalancedIncidenceLayerPaths.lean#L366).

Arbitrary finite simple incidence systems also admit an equitable
partition into any positive number \(c\) of colors. Group the ordered
incidences at each endpoint into slots of size \(c\), with at most one
shorter final slot. The slot graph has maximum degree \(c\).
Complete it to a regular graph using reflected cyclic copies and
additional edges between opposite-side copies of each endpoint.
Restrict the matching colors to the original slot edges. Projecting back, every full
slot contributes one incidence of each color, and the shorter slot
contributes at most one. Thus an endpoint of degree \(m\) sees either
\(\lfloor m/c\rfloor\) or \(\lceil m/c\rceil\) incidences in every color.
[Proper coloring at bounded degree](OnlineReachabilityPreservers/BoundedIncidenceColoring.lean#L92)
· [Equitable coloring at arbitrary degrees](OnlineReachabilityPreservers/BoundedIncidenceColoring.lean#L276).

Filtering rows in their original order turns those colors into layers
that retain every incidence and preserve the supplied half or full
exclusion at its given cutoff. Copy labels and rows by color. For an original endpoint of degree or length
\(m\), exactly \(\min(c,m)\) copies are occupied. When \(m\ge c\), every
color has a positive count. When \(m<c\), each occupied color has one
incidence, and the colors account for all \(m\). The exact numbers of
occupied vertices and paths are therefore the sums of these local
minima. The formulas expose both budgets for equitable splitting.
[Equitable path sublists and per-endpoint counts](OnlineReachabilityPreservers/BalancedIncidenceLayerPaths.lean#L195)
· [Exact occupied support counts and bridge exclusion](OnlineReachabilityPreservers/BalancedIncidenceLayerPaths.lean#L263).

If the two sums of occupied counts fit the original budgets, remove
the unused labels and empty rows. This preserves incidence mass,
degrees of retained vertices, lengths of retained rows, and the
supplied bridge exclusion. For each original positive count \(m\),
the positive copies have local counts in
\([\max(1,\lfloor m/c\rfloor),\lceil m/c\rceil]\). If these intervals
fit the starting-average caps, the compacted output meets those four
caps and retains the entire selected mass. For cutoff at least two
and starting average length strictly above four, every retained row has
length at least two and the rows are distinct. The occupied count
and interval conditions are hypotheses for this cleaning.
[Exact degree after discarding unused support](OnlineReachabilityPreservers/EquitableFrozenLayers.lean#L13)
· [Cleaning under the occupied count and cap conditions](OnlineReachabilityPreservers/EquitableFrozenLayers.lean#L64).

For positive original budgets at most \(M\), the rounded upper caps
alone suffice if the occupied support counts are within four thirds
of the original budgets and the selected mass
\(K\) has enough room for peeling. For reference mass \(M\) and
retention parameter \(r\), the sufficient inequality is
\(8(r+2)M\le9rK\), with \(K\le M\). Rectangle restriction and
peeling then meet both original budgets and all four original caps
while retaining at least \(M/r\). At \(K=M\) one may take \(r=16\).
[Cleaning with support expansion and peeling](OnlineReachabilityPreservers/EquitableFrozenLayers.lean#L141).

Vertices of different layers may use the same labels. Map each layer
injectively into the common label set and make the incidence graph
between layers and their mapped supports. A bridge can change layers
only at a label occurring in a nontrivial row of both. For each such
pair, it suffices that one of its layer vertices lie on no support cycle
of length at most twice the cutoff. This also permits short support
cycles through layers that contribute only singleton rows. Global
girth above twice the cutoff implies the condition. Projection within
a layer preserves row arrival order and either supplied exclusion, and
the embeddings preserve simple rows and incidence mass.
[Preservation under vertex embeddings](OnlineReachabilityPreservers/LayerSupportGluing.lean#L13)
· [Gluing at shared labels of nontrivial rows](OnlineReachabilityPreservers/LayerSupportGluing.lean#L76)
· [Girth criterion](OnlineReachabilityPreservers/LayerSupportGluing.lean#L152).

For a fixed original label, assign a new tag to each layer's copy.
Copies with the same new tag share one vertex. Its degree is the sum
of the incoming copies' degrees, and the number of occupied vertices
is the sum over original labels of the number of distinct tags they
use. Row pieces remain separate, so their occupied count stays the
sum of nonempty rows across layers. Under the incidence-girth guard,
these counts can be used directly in the rectangle and peeling
criterion with the original budgets and averages. The choice of
tags and the resulting numerical bounds are inputs to this result.
[Exact merged vertex degree](OnlineReachabilityPreservers/CoalescedLayerCounts.lean#L34)
· [Exact occupied vertex count](OnlineReachabilityPreservers/CoalescedLayerCounts.lean#L74)
· [Unchanged occupied row count](OnlineReachabilityPreservers/CoalescedLayerCounts.lean#L115)
· [Girth for the actual merged supports](OnlineReachabilityPreservers/CoalescedLayerCounts.lean#L149)
· [Budget and cap criterion for merged layers](OnlineReachabilityPreservers/CoalescedLayerCounts.lean#L209).

A forest of selected layer-label incidences supplies a concrete rule
for choosing tags. For each original label, merge just its selected
copies and leave the others separate. Any cycle in the resulting
support graph would omit the unselected copies, since they have at
most one neighbor. It would then project injectively to a cycle in the
selected forest. If a label has \(m\) occupied copies and \(s\) of them
were selected, the output occupies \(m-(s-1)_+\) copies. Each merged
degree is bounded by the sum of the selected degrees, and each
unmerged vertex keeps its own degree. These formulas give an
explicit cleaning criterion for a supplied forest.
[Why selecting a forest preserves exclusion](OnlineReachabilityPreservers/ForestLayerMerging.lean#L152)
· [Exact savings from selected copies](OnlineReachabilityPreservers/ForestLayerMerging.lean#L206)
· [Frozen caps and budgets under the forest criterion](OnlineReachabilityPreservers/ForestLayerMerging.lean#L249).

Choose eligible labels and form the graph of their occupied copies.
A spanning forest of this graph gives a choice of copies with the
same connected components, including at least one selected copy of
every eligible occupied label. Forest mergers across \(c\ge 1\) layer
tags save at most \(c-1\) occupied vertex copies. The bound counts
selected occupied incidences after dropping labels with no selected
copies. If the vertex budget requires a larger reduction, this
forest criterion alone cannot attain it.
[Select eligible copies by a spanning forest](OnlineReachabilityPreservers/SpanningLayerForest.lean#L26)
· [Bound the total savings](OnlineReachabilityPreservers/SpanningLayerForest.lean#L77)
· [Resulting lower bound on occupied labels](OnlineReachabilityPreservers/SpanningLayerForest.lean#L166).

The support graph used to guard a merger needs only labels from
rows with at least two vertices. Empty and singleton rows have
no ordered pairs, so the proof can omit them when checking bridges
and keep them in the output. In the forest construction the guard
must include every selected copy used in a row of length at least
two. Extra choices for copies used only in singleton rows can
reduce occupied support without adding edges to the guard forest.
[Gluing with the reduced support](OnlineReachabilityPreservers/LongRowLayerSupport.lean#L47)
· [Girth version](OnlineReachabilityPreservers/LongRowLayerSupport.lean#L80)
· [Forest version](OnlineReachabilityPreservers/LongRowLayerSupport.lean#L96)
· [Projection into a forest containing occupied choices](OnlineReachabilityPreservers/ForestLayerMerging.lean#L47).

Choose every occupied layer copy used only in singleton rows,
together with the long-row copies selected by the forest. For each
label with \(a\) occupied copies, \(g\) chosen long-row copies and
\(s\) singleton-only copies, the resulting occupied count is
\(a-(g+s-1)_+\). For fixed choices, the numerical conditions still
check each ordinary and merged degree. If the resulting occupied
supports lie within four thirds of the original budgets and the
local upper caps and mass inequality hold, rectangle fitting and
peeling give both original budgets and all four caps.
[Choose singleton-only copies](OnlineReachabilityPreservers/SingletonLayerMerging.lean#L38)
· [Preserve either bridge mode](OnlineReachabilityPreservers/SingletonLayerMerging.lean#L46)
· [Count the occupied copies](OnlineReachabilityPreservers/SingletonLayerMerging.lean#L69)
· [Fit the original budgets and caps](OnlineReachabilityPreservers/SingletonLayerMerging.lean#L91).

Within a layer, assign each whole row to its incidence component.
Rows sharing a label lie in the same component, so the occupied
row and label counts are preserved exactly. The component layers
keep the supplied bridge exclusion and the full incidence mass.
This refinement can be performed in every outer layer, with an
index recording both the original layer and the component.
[Partition by incidence components](OnlineReachabilityPreservers/IncidenceComponentLayers.lean#L16)
· [Refine all layers](OnlineReachabilityPreservers/IncidenceComponentLayers.lean#L85).

If each component layer selects at most one label for a merger,
the graph of selected incidences is a forest of stars. In an
example with two outer layers and \(m\) center labels, each center
has one length-two row in each layer and a private second label
on each row. The original two-layer forest can save at most one
occupied copy. With the component tags, all center pairs can be
merged simultaneously. The resulting family uses \(3m\) occupied
labels from the original \(4m\) copies, retains all \(4m\)
incidences, and excludes both bridge modes at every cutoff.
[One selected label per component](OnlineReachabilityPreservers/StarLayerForest.lean#L14)
· [Identify the original components](OnlineReachabilityPreservers/StarLayerForest.lean#L190)
· [Original two-layer limit](OnlineReachabilityPreservers/StarLayerForest.lean#L240)
· [Exact refined copy count](OnlineReachabilityPreservers/StarLayerForest.lean#L140)
· [Bridge exclusion](OnlineReachabilityPreservers/StarLayerForest.lean#L254)
· [Exact retained mass](OnlineReachabilityPreservers/StarLayerForest.lean#L280).

The selected forest also gives an exact global savings count.
Keep just the incidences that are both selected and occupied.
The number of saved copies is the number of layer tags minus
the number of components containing a layer tag. Equivalently,
count all the components and add back the isolated label vertices.
The same savings are bounded by one fewer than the number of
tags carrying an occupied selection, with zero savings if that
set is empty.
[Count forest edges by components](OnlineReachabilityPreservers/ForestEdgeComponentCount.lean#L13)
· [Count edges by selected copies](OnlineReachabilityPreservers/ForestEdgeComponentCount.lean#L48)
· [Exact savings identity](OnlineReachabilityPreservers/ForestEdgeComponentCount.lean#L89)
· [Bound savings by occupied selected tags](OnlineReachabilityPreservers/ForestEdgeComponentCount.lean#L138).

For a given eligible set of copies at each label, any selected
forest can be extended to a spanning forest of the eligible graph.
All such spanning forests give the same savings, which is maximal
among forests contained in those eligible sets.
If each eligible set consists of occupied copies and its total
load fits the original upper degree cap, every selected subset
fits that cap as well. The predicted savings, the row count, the
ordinary upper caps and the retained mass give the inputs to
rectangle fitting and peeling for either bridge mode.
[Extend a forest within the eligible graph](OnlineReachabilityPreservers/OptimalForestLayerChoices.lean#L45)
· [Exact savings before choosing a forest](OnlineReachabilityPreservers/OptimalForestLayerChoices.lean#L93)
· [Optimality among eligible forests](OnlineReachabilityPreservers/OptimalForestLayerChoices.lean#L123)
· [Fit the original budgets and caps](OnlineReachabilityPreservers/OptimalForestLayerChoices.lean#L156).

A fixed selected forest can be trimmed independently at each
label. For copies of load \(b\) or \(b+1\), with \(a\) copies
of load \(b\), the least total load of \(t\) selected copies is
\(tb+(t-a)_+\). The largest feasible count can therefore be
attained simultaneously at all labels within that forest. The
smaller selections are still a forest, and their exact support
saving gives a fitting criterion with the original degree cap.
[Trim by a count cap](OnlineReachabilityPreservers/CappedForestTrimming.lean#L27)
· [Least load for a fixed count](OnlineReachabilityPreservers/CappedForestTrimming.lean#L65)
· [Largest count within the chosen forest](OnlineReachabilityPreservers/CappedForestTrimming.lean#L120)
· [Fit the original caps and budgets](OnlineReachabilityPreservers/CappedForestTrimming.lean#L151).

An equitable incidence coloring can be refined into its separate
incidence components before the copy mergers. An occupied copy
keeps its full color-class degree at that label because all rows
of that color containing the label are in the same component.
Thus the positive degrees retain the floor and ceiling of the
divided original degree. The refinement also preserves each row
sublist, bridge exclusion, incidence mass, and the two exact
occupied copy counts given by sums of local minima.
[Equitable refinement with exact profiles](OnlineReachabilityPreservers/EquitableComponentLayers.lean#L37).

### Arrival order of shared later terminal rows

At a fixed terminal, one pattern's last prefix row can be another
pattern's first cycle row. The original family can exclude half
bridges through five only if the incoming triangle's river arrives
no later than the outgoing cycle's final row. In the opposite arrival
order, join the two comparisons within the shared row. The other
three arcs and the triangle's river form a half bridge of size five.
Unique pairwise intersections ensure all required labels and rows
are distinct.

Along any chain of these dependencies the rivers increase in arrival
order, which excludes closed chains. For a chain of surviving patterns
whose older incidences all lie in one degree block of width \(D\), there are at most \(D-1\)
edges in the chain. Its rivers and the first cycle's final row are
distinct incidences in that block. This gives a restriction on
the possible terminal obstructions at half cutoff six.
[Shared row](OnlineReachabilityPreservers/HalfSixLateRowOrder.lean#L19)
· [Strict order](OnlineReachabilityPreservers/HalfSixLateRowOrder.lean#L129)
· [No closed chain](OnlineReachabilityPreservers/HalfSixLateRowOrder.lean#L142)
· [Bound within one block](OnlineReachabilityPreservers/HalfSixLateRowOrder.lean#L160).


### Covering the remaining later terminal incidences

For each terminal pattern that survives the raw degree split, consider
the two original incidences where its later copy appears. When both
occurrence remainders are at least the span, put those two incidences
in the same pair. An earlier or nonterminal incidence of the pattern
may already be deleted by the band. For simple rows with unique intersections, deleting one
incidence from each such pair protects half-six exclusion at the
chosen degree width. The copied-row mask uses the original ranks and
block boundaries. Its size is at most the sum of the band size and
the size of the cover.

The endpoints of a maximum disjoint packing of these pairs form
a cover. A packing bound \(B\) therefore gives an additional
deletion cost at most \(2B\). A uniform packing bound sufficient
for unrestricted cleaning remains open.
[Remaining pairs](OnlineReachabilityPreservers/HalfSixResidualTerminalPairs.lean#L23)
· [Cost after copying](OnlineReachabilityPreservers/HalfSixResidualTerminalPairs.lean#L61)
· [Half-six exclusion after deletion](OnlineReachabilityPreservers/HalfSixResidualTerminalPairs.lean#L91)
· [Packing bound](OnlineReachabilityPreservers/HalfSixResidualTerminalPairs.lean#L131).


### Chain lengths and clique covers after degree bands

In a chain of surviving patterns, all the later incidences are in
one copy of the terminal. The rows in the chain are distinct. If
both later incidences of each pattern avoid a band of span \(s\)
inside width \(D\), the chain uses at most \(D-s\) rows.

The undirected graph of the remaining incidence pairs can still be a
clique. The construction joins copies of one path family at a single
vertex and interleaves the early arrivals. The original rows have
unique pairwise intersections and exclude half bridges at every
cutoff. At the chosen degree width \(2t\), the residual graph is
exactly the clique on the \(t-s\) later rows outside span \(s\)
when \(s\le t\). On a clique of \(q\) such rows any cover has at
least \(q-1\) incidences, and a disjoint packing has at most
\(\lfloor q/2\rfloor\) pairs. For odd \(q\ge3\) the factor two in
the packing-to-cover bound is attained.
[Later block capacity](OnlineReachabilityPreservers/HalfSixLateRowOrder.lean#L201)
· [Exact residual clique](OnlineReachabilityPreservers/HalfSixResidualTerminalClique.lean#L421)
· [Cover and packing bounds](OnlineReachabilityPreservers/HalfSixResidualTerminalClique.lean#L479).

### The crossed-return radius for full exclusion

For each full cutoff \(k\ge7\), put \(d=k-7\). The example uses \(k-1\)
nonempty parent rows, including a row
\((d+3,d+4,0,1)\), the river \((0,d+6)\), and two-label rows that supply
all the other steps of the increasing chain from 0 to \(d+6\).
Before splitting, that chain would have to use the four-label row
twice. The original rows exclude full bridges of every size.

Split the four-label row into its first and last pairs. The chain now
uses distinct pieces and creates a full bridge of size \(k\). A return
across the split must get from the last pair to the first. Starting at 0
would jump to the river's far endpoint, whereas starting at 1 requires
at least \(d+2=k-5\) steps to reach the first pair. The split therefore
passes every crossed-return test through \(k-6\). This exhibits a
failure of the shorter test for consecutive splitting. The general
existence of a cleaned witness is a separate claim.

[Counterexample for every full cutoff from seven](OnlineReachabilityPreservers/FullReturnRadiusSharpness.lean#L510) · [Sufficient radius in the full projection proof](OnlineReachabilityPreservers/CyclicSplits.lean#L1033)

### Half-five cleaning with concentrated vertex mass

For simple half-five-free input of mass \(M\) with positive budgets
at most \(M\), suppose five sixths of the incidences use a set of
at most half the original vertices. Restrict to that set and repair
opposite partners. The aligned path split and trim leave at least
\(41M/100\) in the dense case. On the selected vertices, each
original vertex contributes at most one incomplete degree copy.
The complete copies each carry at least \(\lfloor4M/n\rfloor-1\)
incidences. All relevant copies fit the original vertex budget, and
charging the copy slots over the selected vertices permits the lower-cap peel without a
degree trim.

The witness preserves half-five exclusion, both original budgets
and all four original-average caps, with mass at least \(M/200\).
There is a distinct nonempty version. The criterion allows
opposite overlaps of arbitrary size.
[Count complete and incomplete degree copies](OnlineReachabilityPreservers/HalfFiveConcentratedVertices.lean#L16)
· [Indexed vertex concentration criterion](OnlineReachabilityPreservers/HalfFiveConcentratedVertices.lean#L220)
· [Distinct nonempty vertex concentration witness](OnlineReachabilityPreservers/HalfFiveConcentratedVertices.lean#L295).

### Half-five cleaning with concentrated mass on both supports

For simple half-five-free input with positive original budgets at
most \(M\), suppose a rectangle on at most half the original
vertices and half the original paths contains at least \(3M/5\)
incidences. Apply the partner repair inside that rectangle. The
selected row count leaves enough room for every aligned path piece,
and the selected vertex count leaves enough room for all degree
copies. Charging both counts in the lower-cap peel gives a witness
of mass at least \(M/400\). The witness stays within both original
budgets and meets all four original-average caps. Both the indexed
and distinct nonempty results allow any size of opposite overlap.
[Indexed rectangle concentration criterion](OnlineReachabilityPreservers/HalfFiveConcentratedVertices.lean#L449)
· [Distinct nonempty rectangle concentration witness](OnlineReachabilityPreservers/HalfFiveConcentratedVertices.lean#L466).

The rectangle may also be uneven. Each selected support may use up
to three quarters of its own budget, provided the two fractions sum
to at most one. The same \(3M/5\) mass threshold gives the same
\(M/400\) guarantee and all four original-average caps. Retain
exactly \(\lceil5M/16\rceil\) incidences of the partner repair before
splitting so every subsequent path piece and degree copy fits.
[Indexed uneven rectangle criterion](OnlineReachabilityPreservers/HalfFiveConcentratedVertices.lean#L317)
· [Distinct nonempty uneven rectangle witness](OnlineReachabilityPreservers/HalfFiveConcentratedVertices.lean#L427).

**Charge the path pieces actually used.** For simple half-five-free
input with positive original budgets at most \(M\), at most two thirds
of the original paths may contain at least \(19M/20\) incidences.
Partner repair on those paths supplies \(\lceil57M/115\rceil\)
incidences for the aligned split. Its actual \(q\) pieces fit the
original row budget. After fitting the degree copies, their combined
lower-cap charge is at most \(5M/12+K/8\) for repaired mass \(K\).
The indexed and distinct nonempty witnesses keep both original budgets,
all four original-average caps, and at least \(M/2000\). No bound on
the size of an opposite overlap is needed.

[Charge fitted paths and degree copies](OnlineReachabilityPreservers/HalfFiveFittedRowRepair.lean#L152)
· [Fit with the actual row charge](OnlineReachabilityPreservers/HalfFiveConcentratedRows.lean#L178)
· [Indexed concentration](OnlineReachabilityPreservers/HalfFiveConcentratedRows.lean#L215)
· [Distinct nonempty concentration](OnlineReachabilityPreservers/HalfFiveConcentratedRows.lean#L261).
