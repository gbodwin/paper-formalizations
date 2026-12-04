# Improved Online Reachability Preservers

Lean formalization of [Bodwin–Le, arXiv:2410.20471v1](https://arxiv.org/abs/2410.20471v1).

## Checked results

- [`forwardPath_spec`](OnlineReachabilityPreservers/Growth.lean) proves the
  forward path specification, including priority for previously purchased edges.
  The reachability computation is exact. Each path search uses at most `n` steps.
- [`compressed_total`, `no_earlier_first_arc`, and `no_earlier_last_arc`](OnlineReachabilityPreservers/Bridges.lean)
  cover the counting identity and ordered bridge exclusions in Lemma 10.
  An unreachable request can be represented by a singleton terminal with no purchase.
- [`theorem11_sinks` and `theorem11_sources`](OnlineReachabilityPreservers/Restricted.lean)
  prove a DAG bound of `n + sqrt(2npσ)`. Each collision of purchased edge
  tails is charged to its earlier round and later sink.
- [`theorem9_lift`, `theorem2_sources`, and `theorem2_sinks`](OnlineReachabilityPreservers/DagReduction.lean)
  extend to arbitrary finite directed graphs. The Lean functions take the input graph
  and the revealed prefix. The proof uses `S` only to bound the actual output by
  `3n + sqrt(2npσ)`, with `σ = |S|`. The functions retain all previously bought
  edges and preserve original reachability for every demand in the prefix.
- [Theorem 3](OnlineReachabilityPreservers/StrongAdversary.lean) verifies the
  edge-insertion adversary's lower bound for exact counts `n ≥ 2` and
  `1 ≤ p ≤ n²`. A fixed trace reveals lattice lines in slope order. Serving
  a line's request forces every edge on that line, and earlier purchases
  remain in the final preserver. The proof includes the linear term, integer
  parameter rounding, and padding to exactly `p` distinct requests.
- [`theorem15_known_budget`](OnlineReachabilityPreservers/KnownBudget.lean) verifies
  the known-budget path assignment and the factor-two union bound.
  [`theorem16_index_sensitive`](OnlineReachabilityPreservers/IndexSensitive.lean)
  verifies dyadic assignment using the two growth inequalities in footnote 4.
  The search examines `i.log2 + 2` levels at zero-based index `i`.
- [`theorem5_sinks_known_p`, `theorem5_sources_known_p`, `theorem5_sinks_indexed`, and `theorem5_sources_indexed`](OnlineReachabilityPreservers/RestrictedNonAdaptive.lean)
  verify the endpoint-restricted size and path guarantees of Theorem 5 on
  general digraphs. Write `F = n + floor(sqrt(2npσ))`. The guarantees are
  `2n + 2F` with known `p` and `2n + 48F` with the arrival index, where `p`
  is the prefix length in the indexed bound. The preserver is precisely the
  union of the assigned simple paths, and the assignments give prefix monotonicity.
- [`theorem5_pairwise_rounded` and `theorem5_pairwise_limiting_rate`](OnlineReachabilityPreservers/PairwiseNonAdaptive.lean)
  prove both pairwise rates for both assignment models. The executable rules
  find a certified integer budget by simulating the expensive-pair phase.
  The real-valued rates bound the budget in the proof. The indexed rule uses
  dyadic quotas starting at `Nat.sqrt n + 1` and is correct at every prefix.
- [The Steiner hit phase](OnlineReachabilityPreservers/SteinerHubs.lean)
  proves the exact uniform sample failure count for a fixed pair and an
  inverse-power failure bound over all thick pairs. The complete evaluator
  uses a draw count computed by integer arithmetic. It serves both hub legs
  in original edges with prefix monotonicity and checks the logarithmic
  competitive contribution at the thresholds of Theorem 21.
- [The thin-demand fractional cover](OnlineReachabilityPreservers/SteinerThinCover.lean)
  checks capacity doubling on the local directed cuts. Every request's cuts
  remain covered, and the capacity sum is bounded by
  `1 + OPT * (1 + floor(log₂ |E|))` after normalization when `|E| > 0`.
  [The rounded preserver](OnlineReachabilityPreservers/SteinerThinRound.lean)
  uses a single independent integer threshold per edge. It is correct at
  every prefix, uses a graph purchase on failure, and has the expected
  logarithmic-factor thin-demand edge bound on a fixed distinct trace.
  The [cut separator](OnlineReachabilityPreservers/SteinerCutFlow.lean)
  uses at most `|E|` unit augmentations. When it stops early the residual
  reachable set supplies a violating cut. Lean checks the augmentation and
  doubling counts.
- [The Steiner phase composition](OnlineReachabilityPreservers/SteinerAssembly.lean)
  starts empty, serves every revealed demand, and preserves every purchased
  edge. The [full online algorithm](OnlineReachabilityPreservers/SteinerComplete.lean)
  uses a seed-independent cutoff on distinct non-self requests and
  proves \(O(n^{3/5+\varepsilon})\) expected competitiveness on every
  fixed feasible demand sequence, against any offline solution.
  Every realization serves all prefixes. On original unary inputs, the
  [combined native guarantee](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixInputSize.lean#L173) includes the graph-to-budget run, one shared
  fair tape, input framing, and all native prefix replays. Its
  [original-input work bound](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixInputSize.lean#L111) is polynomial in the original
  vertex, arc-row and arrival counts at the chosen fixed height.
- [The late-phase exponent bound](OnlineReachabilityPreservers/SteinerRate.lean)
  uses integer thresholds for \(n^{6/5}\) and \(n^{3/5}\). It absorbs both
  logarithmic losses and the bad-hub cost into \(O(n^{3/5+\varepsilon})\)
  times the offline solution size, with the early purchases kept explicit.
- [The rooted-tree comparison](OnlineReachabilityPreservers/SteinerJunction.lean)
  checks an offline junction cover of cost at most
  `3 * (floor(sqrt p) + 1) * OPT` for unit-cost demands. Heavy edges supply
  roots that cover many requests. Light edges are charged by their path loads.
  Merging pieces at the same root preserves their service without increasing
  cost. The [height-reduction count](OnlineReachabilityPreservers/SteinerHeightIntervals.lean)
  bounds the number of child blocks whose parent straddles either boundary
  of a terminal interval. The [ordered routes](OnlineReachabilityPreservers/SteinerRootOrder.lean)
  show that the terminals using any original arc form such an interval.
  The [shortened routes](OnlineReachabilityPreservers/SteinerHeightBlocks.lean)
  concatenate back to the original routes and charge each original arc at
  most twice the branch count per level.
  The [inward metric tree](OnlineReachabilityPreservers/SteinerHeightTree.lean)
  is built from the graph, a root, and a depth limit. Expanded links
  preserve directed reachability at no more than their metric weight.
  The [forward embedding](OnlineReachabilityPreservers/SteinerHeightEmbedding.lean)
  places each original terminal at a template leaf. For at most \(k\)
  terminals and positive depth \(h\), the embedded cost is at most
  \(4h k^{1/h}\) times the original tree size. The
  [paired forest](OnlineReachabilityPreservers/SteinerHeightForest.lean)
  joins both sides at each root and gives a weighted offline comparator.
  Any selected group paths expand to the original demands at no more
  than the selected metric weight. The
  [forest network](OnlineReachabilityPreservers/SteinerForestNetwork.lean)
  applies the online cut run to these templates with the two current
  groups' directed attachments. It proves full flow for each demand
  and compares the fractional cost to any feasible original solution.
  [Integral rounding](OnlineReachabilityPreservers/SteinerEarlyRound.lean)
  uses independent finite thresholds, reuses the same seeds across
  prefixes, and retains all earlier purchases. The
  [explicit mean cost](OnlineReachabilityPreservers/SteinerOnlineRounding.lean)
  gives the finite early competitive estimate, with the rate conversion
  checked in [SteinerCompetitive](OnlineReachabilityPreservers/SteinerCompetitive.lean).
- [The weighted fractional cover](OnlineReachabilityPreservers/SteinerWeightedCover.lean)
  raises rational capacities as batches of cuts arrive. It verifies coverage
  and bounds both the update count and the cost against any fixed set that
  hits every cut. The competitive factor is logarithmic in the total
  positive integer edge weight. This implementation takes explicitly listed
  cuts, and its update count depends on the numeric weights.
  [Integer capacity rounding](OnlineReachabilityPreservers/SteinerRoundedCapacities.lean)
  adds at most one to the normalized objective. The
  [capacity separator](OnlineReachabilityPreservers/SteinerCutFlow.lean)
  takes a nonnegative integer cutoff. For distinct terminals it returns a
  violating cut or certifies a flow of the requested value. A certified
  integral flow decomposes into simple unit routes within the original
  arc capacities.
  The [weighted network run](OnlineReachabilityPreservers/SteinerWeightedNetwork.lean)
  uses the separator on each request's own free attachments. It preserves
  earlier flow certificates and bounds rounded fractional cost against a
  fixed integral solution.
- [Search-work certificates](OnlineReachabilityPreservers/SearchWork.lean)
  count the arc inspections in reverse search, the candidate tests in
  a greedy walk, and separator calls in the weighted forest. The
  [offline](OnlineReachabilityPreservers/OfflineIndependence.lean) and
  [quota](OnlineReachabilityPreservers/KnownBudget.lean) certificates
  count the reachability and path-rule calls in pruning and budget
  certification. The [seed representation](OnlineReachabilityPreservers/SteinerSeedCoordinates.lean)
  identifies early samples with independent finite grid choices and
  bounds the number of coordinates. The [Steiner prefix counter](OnlineReachabilityPreservers/SteinerCompleteReplay.lean)
  and [preassigned path counter](OnlineReachabilityPreservers/AssignmentSearchWork.lean)
  compose polynomial bounds for the measured searches. The
  [bit budget](OnlineReachabilityPreservers/SteinerSamplingWork.lean) bounds
  the expected number of fair bits for independent seed coordinates.
- The [Steiner bit decoder](OnlineReachabilityPreservers/SteinerBitSeed.lean)
  reads the early grid choices, hub draws, and thin rounding choices from
  consecutive pieces of one finite bit list. It returns the unread suffix
  and the rejection count of each draw. The [raw-prefix proof and replay](OnlineReachabilityPreservers/SteinerBitReplay.lean)
  factor each fixed-count fair-bit event, prove that successful consumed
  inputs are prefix-free, and pass the decoded seeds to the verified weighted
  prefix evaluator. [Summing the raw events](OnlineReachabilityPreservers/SteinerBitLaw.lean)
  recovers the uniform seed law and the expected competitive bound on fixed
  feasible traces. The [graph-based replay](OnlineReachabilityPreservers/SteinerBitOrders.lean)
  constructs the finite index orders for the early coordinates, vertices,
  and arcs. Under the [product fair-bit law](OnlineReachabilityPreservers/SteinerBitMeasure.lean),
  a finite prefix suffices almost surely. Lean checks the uniform seed law,
  the expected edge count, and the polynomial bound on expected bits read at
  fixed height. The [fixed-budget implementation](OnlineReachabilityPreservers/SteinerBitBudget.lean)
  reads from a single polynomial-length uniformly random bit word. Its budget
  uses a graph-specific upper bound on the expected number of bits consumed.
  If decoding exhausts the word, the algorithm buys the input graph on the first
  non-self request. This preserves every feasible prefix and adds at most one
  edge in expectation, retaining the same competitive exponent. A replay theorem
  returns these same prefix graphs and bounds its measured searches and table
  operations. The cached replay shares one distance table and forest plan
  across budget calculation, decoding, and evaluation. The
  [bit cursor](OnlineReachabilityPreservers/SteinerBitCursor.lean) reads only
  the requested positions of its finite bit function. The
  [seed decoder](OnlineReachabilityPreservers/SteinerBitSeed.lean) preserves
  the decoded seed, rejection counts, and unread suffix. The replay accounts for
  preparation even on the fallback branch, which scans requests in one pass.
  The [arithmetic history index](OnlineReachabilityPreservers/SteinerBitOrders.lean)
  gives the same seed coordinate order by ranking bounded histories one label
  at a time. Vertex and arc ranks use binary search in their sorted arrays,
  with at most one key comparison per bit of the array length. Full time
  certification remains open. The [paired forest construction](OnlineReachabilityPreservers/SteinerTemplatePreparationWork.lean)
  generates the roots and bounded histories once for indexed vertices.
  From a supplied distance table it produces the exact duplicate-free arc
  list with polynomial source-level work for each fixed height.
  The [list-backed preparation and replay](OnlineReachabilityPreservers/SteinerFinReplayWork.lean)
  builds that hop table from the input arcs, reuses one vertex enumeration,
  and preserves every fixed-budget prefix graph and the decoder work.
  Its polynomial includes the explicit table and forest construction
  and the previously measured searches and table reads.
  The [weighted evaluator](OnlineReachabilityPreservers/SteinerFinWeightedReplayWork.lean)
  also charges the pass that prices the forest arcs and computes the scale
  and fuel. The checked prefixes and prior work tallies agree.
  The [indexed replay](OnlineReachabilityPreservers/SteinerFinIndexedReplayWork.lean)
  builds the canonical arc array once and uses arithmetic vertex and
  early-coordinate ranks on `Fin n`. Lean bounds the construction,
  proves a word-work bound for individual rank computations, and preserves
  all earlier replay records.
  The [streaming trace replay](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean)
  prepares the phase cutoffs and hub set once, reuses previous results
  for repeats and self requests, and charges the phase splits and fallback
  pass while preserving every earlier record.
  The same replay can count early seed reads while keeping its previous
  graphs and search and weight-read tallies. The bound charges one unit
  for each gate read and each ancestor sample read after an open gate.
  After successful decoding, the replay pairs each arc with its
  threshold using two indexed reads. The late phase reuses those
  rows across prefixes, and the earlier graphs and search tallies agree.
  The rank-aware replay also charges the arithmetic rank of each early
  seed read and sums this work through forest rounding and the prefixes.
  The [one-pass threshold builder](OnlineReachabilityPreservers/SteinerThinReplay.lean)
  accounts for cache construction in the same word model. Its tally is
  \(11m+4\) for \(m\) arcs, including the indexed reads and list assembly.
  The [incremental thin evaluator](OnlineReachabilityPreservers/SteinerThinReplay.lean#L800)
  keeps one load table throughout each nonempty thin run within an
  evaluated late prefix. It advances the table for each thin request and
  reuses the rounded graph from the final check when all checks pass.
  The graph and search tally agree with those of the earlier evaluator.
  On a feasible trace, the [complete replay](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L902)
  returns every ordinary fixed-budget prefix graph and includes polynomial
  allowances for the measured work of both phases at each fixed height.
  The [indexed thin separator](OnlineReachabilityPreservers/SeparatorWork.lean#L668)
  keeps one signed flow table per cut search and preserves the selected
  cut and search tally. Its [full replay bound](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L920)
  adds initialization and updates on both orientations of each augmenting
  arc. The [replay with stored capacities](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L966)
  also prepares each active capacity once per cut search and charges both
  indexed reads at every pair in the residual scans. The [residual route replay](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1011)
  uses those lists to find the same shortest routes and the final reachable
  source side, with the existing search tally preserved. On feasible
  traces the fixed-height bound includes the work of those list searches.
  The [replay with prepared intervals](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1073)
  shares one duplicate-free arc list across the trace. Each thin request
  in an evaluated thin run prepares its interval once and reuses it for
  the cut searches and updates. The fixed-height bound includes those
  interval computations. A separate [thin replay](OnlineReachabilityPreservers/SteinerThinReplay.lean#L1069)
  also charges each service test using the arc list retained by rounding.
  It returns the same graph and ordinary inspection count for every
  trace, and the [feasible-trace bound](OnlineReachabilityPreservers/SteinerThinReplay.lean#L1097)
  includes the additional list work. For every thin threshold τ, the
  standalone evaluator takes the same indexed sample on each revealed
  prefix. It supplies the expected edge bound, irrevocable feasibility
  and a polynomial bound on recorded word work at each prefix. Its input
  includes duplicate-free arc rows and the corresponding finite arc index.
  [Exact standalone evaluator](OnlineReachabilityPreservers/SteinerThinStandaloneWork.lean#L21)
  · [Theorem 19 rate and prefix work](OnlineReachabilityPreservers/SteinerThinStandaloneWork.lean#L61).
  The arbitrary-arrival evaluator classifies each request by its interval
  size and admits the first occurrence of each non-self thin request.
  When a comparison subgraph serves every thin request in the trace,
  the graph at each prefix preserves all its thin requests, including
  repeats and self-pairs. The total word bound charges
  classification and repeat scans using the original arrival count.
  [Exact admission](OnlineReachabilityPreservers/SteinerThinOriginalTraceWork.lean#L62)
  · [Admission and service work](OnlineReachabilityPreservers/SteinerThinOriginalTraceWork.lean#L146)
  · [Theorem 19 on arbitrary arrivals](OnlineReachabilityPreservers/SteinerThinOriginalTraceWork.lean#L175).

  Theorem 19 also holds on a feasible trace where each non-self pair
  has at most τ vertices on vertex-simple routes in the original graph.
  The cut analysis uses this smaller support. The executable evaluator
  discards self-pairs and uses the same interval-based covering and rounding.
  Its fixed sample serves every prefix with polynomial recorded word work,
  including repeated arrivals. The proof charges the rounding failure event
  at each distinct pair's first arrival.
  [Coverage of simple-route cuts](OnlineReachabilityPreservers/SteinerThinSimplePathSupport.lean#L82)
  · [Failure probability](OnlineReachabilityPreservers/SteinerThinSimplePathSupport.lean#L118)
  · [Exact word evaluator and bound](OnlineReachabilityPreservers/SteinerThinSimpleTraceWork.lean#L40)
  · [Theorem 19 for simple routes](OnlineReachabilityPreservers/SteinerThinSimpleTraceWork.lean#L75).

  The same evaluator satisfies a size bound of the same asymptotic order
  with failure probability at most two over the square of the positive
  vertex count, for each fixed feasible trace under the simple-route
  promise. The exponential moment counts independent rounded edges. The proof also charges the separate
  event that the algorithm buys the full input graph.
  [Independent rounded-edge bound](OnlineReachabilityPreservers/SteinerThinCostTail.lean#L20)
  · [Actual output and fallback bound](OnlineReachabilityPreservers/SteinerThinSimplePathSupport.lean#L409)
  · [Theorem 19 size bound with high probability](OnlineReachabilityPreservers/SteinerThinSimpleTraceWork.lean#L130).

  The same Theorem 19 guarantees follow from a fixed fair-bit array of at
  most \(2|E|^2\) bits. Reading each edge's block as a residue modulo \(|E|\)
  increases the mean and each event probability by at most a factor of \(e\)
  relative to independent uniform thresholds. Under the same simple-route
  promise, the evaluator records word work for the residue scans and service
  on each supplied prefix. It caps the cutoff at the vertex count and handles
  the edgeless case.
  [Fair-bit law](OnlineReachabilityPreservers/SteinerThinModuloSampling.lean#L143)
  · [Residue decoder and work](OnlineReachabilityPreservers/SteinerThinFairBitDecoderWork.lean#L39)
  · [Theorem 19 with fair bits](OnlineReachabilityPreservers/SteinerThinSimpleFairBits.lean#L53).

  The native block decoder reads a supplied big-endian word, computes its
  residue modulo the unary arc count and writes that residue in low-first
  binary. It preserves the arc count and retains the quotient separately.
  At the prescribed fair-bit width its transition bound is polynomial in
  the positive arc count.
  [Native residue output](OnlineReachabilityPreservers/SteinerUnaryThinModuloBlock.lean#L356)
  · [Polynomial clock at the fair-bit width](OnlineReachabilityPreservers/SteinerUnaryThinModuloBlock.lean#L375).

  A native width worker keeps the unary arc count and produces two tallies
  for each binary digit of its truncated predecessor. It returns the exact
  fixed block width in a linear number of transitions.
  [Native block-width computation](OnlineReachabilityPreservers/SteinerUnaryThinModuloWidth.lean#L228).

  The native seed framer passes the computed width and arc count to the
  fixed word reader. It decodes complete blocks from a supplied raw bit
  stream and returns the unread suffix. A short stream gives the reader's
  empty result.
  [Joined native seed reader](OnlineReachabilityPreservers/SteinerUnaryThinSeedWordFrame.lean#L329)
  · [Exact blocks and suffix](OnlineReachabilityPreservers/SteinerUnaryThinSeedWordFrame.lean#L354).

  The next-block worker moves one marked word onto the live modulo input.
  The joined worker reads it in big-endian order and returns the remainder
  in low-first binary, with the quotient and divisor on separate tapes.
  It leaves the unread queue intact and takes polynomial time at the
  prescribed width.
  [Exact next-block transfer](OnlineReachabilityPreservers/SteinerUnaryThinSeedNextBlock.lean#L91)
  · [Joined block and residue](OnlineReachabilityPreservers/SteinerUnaryThinSeedBlockResidue.lean#L200)
  · [Clock at the fair-bit width](OnlineReachabilityPreservers/SteinerUnaryThinSeedBlockResidue.lean#L208)
  · [Exact return tapes](OnlineReachabilityPreservers/SteinerUnaryThinSeedBlockResidue.lean#L245).

  A native loop decodes every marked block and appends its residue to a
  reverse archive. It restores the divisor, clears the quotient and bit
  tapes after every block, and retains the separator and unread suffix.
  The full fair array produces the exact chronological rank encoding in
  reverse tape order in a cubic number of transitions in the arc count.
  [Native loop](OnlineReachabilityPreservers/SteinerUnaryThinSeedResidues.lean#L374)
  · [Archived rank encoding](OnlineReachabilityPreservers/SteinerUnaryThinSeedResidues.lean#L156)
  · [Complete fair array](OnlineReachabilityPreservers/SteinerUnaryThinSeedResidues.lean#L396).

  The joined native machine measures the width from the unary arc count,
  reads the raw bits and computes the rank archive on the same tapes.
  It preserves the unread suffix after a complete array and keeps the
  prior archive when the supplied bit stream is short.
  [Raw bits to exact ranks](OnlineReachabilityPreservers/SteinerUnaryThinSeedRanks.lean#L205)
  · [Short input](OnlineReachabilityPreservers/SteinerUnaryThinSeedRanks.lean#L225)
  · [Return tape layout](OnlineReachabilityPreservers/SteinerUnaryThinSeedRanks.lean#L110).

  The native pairing worker reads the ordered arc word and the reverse
  rank archive. It combines the two endpoints and the low-first rank for
  each arc in the exact service format. The resulting reverse archive
  precedes any existing archive, and the transition bound charges only
  the supplied arc and rank words.
  [Native sample records](OnlineReachabilityPreservers/SteinerUnaryThinSeedArcPairs.lean#L240)
  · [Clock at bounded widths](OnlineReachabilityPreservers/SteinerUnaryThinSeedArcPairs.lean#L278).

  The joined native machine uses the supplied ordered arc word and raw bit
  stream to create the exact service sample archive. Rank symbols pass
  directly between the workers. The time allowance is cubic in the
  supplied row count, with an additional term proportional to the
  vertex count times the row count.
  Insufficient bits leave both the arc queue and prior sample archive intact.
  [Raw seed and ordered arcs](OnlineReachabilityPreservers/SteinerUnaryThinSeedPackets.lean#L270)
  · [Short seed](OnlineReachabilityPreservers/SteinerUnaryThinSeedPackets.lean#L321)
  · [Return tape layout](OnlineReachabilityPreservers/SteinerUnaryThinSeedPackets.lean#L155).

  Starting from the original encoded graph, the native machine computes
  the ordered list of distinct arcs and its count before reading the seed.
  It returns exactly the canonical rounding sample archive. The original
  graph and the reversed canonical arc word remain available on their
  own tapes. The complete run has a polynomial clock in the size of the
  original graph, and the seed uses one fixed-width block per distinct arc.
  [Raw graph and seed](OnlineReachabilityPreservers/SteinerUnaryThinCanonicalSeedPackets.lean#L320)
  · [Exact seed length](OnlineReachabilityPreservers/SteinerUnaryThinCanonicalSeedPackets.lean#L295)
  · [Polynomial clock in graph length](OnlineReachabilityPreservers/SteinerUnaryThinCanonicalSeedPackets.lean#L372)
  · [Short seed](OnlineReachabilityPreservers/SteinerUnaryThinCanonicalSeedPackets.lean#L349).

  The original-input interval-thin selector takes the raw graph, unary
  vertex count, cutoff, arrivals and raw seed on the same native
  machine. The sample preparation and selector share
  the original graph and the reversed sample archive on two tapes.
  The exact run returns the selected graph and the service state.
  A short seed stops before service and keeps the arrivals available.
  [Joined native selector](OnlineReachabilityPreservers/SteinerUnaryThinFairSelection.lean#L269)
  · [Exact output tape](OnlineReachabilityPreservers/SteinerUnaryThinFairSelection.lean#L321)
  · [Short-seed run](OnlineReachabilityPreservers/SteinerUnaryThinFairSelection.lean#L333).

  One polynomial in the original input lengths bounds the complete
  native run, including the sample records it generates. On a fixed
  mixed trace whose interval-thin requests are all served by a
  comparison subgraph, one fair array of at most \(2|E|^2\) bits
  preserves those requests on every prefix with irrevocable purchases.
  The expected-size and exceedance bounds use that comparison subgraph.
  [Original-length clock](OnlineReachabilityPreservers/SteinerThinNativeFairInterval.lean#L73)
  · [Polynomial run and exact output](OnlineReachabilityPreservers/SteinerThinNativeFairInterval.lean#L96)
  · [Fair-bit guarantee on mixed traces](OnlineReachabilityPreservers/SteinerThinNativeFairInterval.lean#L120).

  Changing between any two positive rounding factors has an exact threshold encoding.
  Multiplying a threshold by the factor ratio and taking the integer floor
  preserves the strict comparison at every load. The serialized reply
  records, rounded arc order, miss flags and final load table agree.
  [Exact threshold comparison](OnlineReachabilityPreservers/SteinerThinRescaledThresholds.lean#L10)
  · [Full record and table equivalence](OnlineReachabilityPreservers/SteinerThinRescaledThresholds.lean#L73).

  The native scalar worker reads a low-first rank and two saved unary
  factors. It computes the product, divides it by the original factor,
  and returns the canonical binary quotient. A zero divisor returns
  zero. Both factor tapes are restored. The transition bound is polynomial in the bit width and
  the supplied bounds on the rank and factor magnitudes.
  [Native rank re-encoding](OnlineReachabilityPreservers/SteinerUnaryThinScaledRank.lean#L431)
  · [Exact return tapes](OnlineReachabilityPreservers/SteinerUnaryThinScaledRank.lean#L449)
  · [Bounded-rank clock](OnlineReachabilityPreservers/SteinerUnaryThinScaledRank.lean#L457).

  The native factor worker computes the clipped-cutoff factor in unary.
  The paired worker also converts the vertex count to its binary
  admission cutoff and computes the factor at that cutoff. The original
  cutoff and unary count stay available, and both factors occupy
  separate tapes.
  [Unary factor](OnlineReachabilityPreservers/SteinerUnaryThinFactorTallies.lean#L195)
  · [Factor at the dimension cutoff](OnlineReachabilityPreservers/SteinerUnaryThinFactorTallies.lean#L213)
  · [Both factors and exact admission word](OnlineReachabilityPreservers/SteinerUnaryThinRoundingFactorPair.lean#L247).

  The marked-rank worker processes one threshold and keeps the unread packet
  suffix intact. A loop restores the chronological order of a supplied reverse
  archive, preserves every pair of directed endpoints, and places the re-encoded
  packets in reverse tape order. Its transition bound uses the serialized input
  length, endpoint and rank widths, and the supplied rank and factor bounds.
  [One marked rank](OnlineReachabilityPreservers/SteinerUnaryThinScaledRankRecord.lean#L252)
  · [One-rank clock](OnlineReachabilityPreservers/SteinerUnaryThinScaledRankRecord.lean#L269)
  · [Complete packet archive](OnlineReachabilityPreservers/SteinerUnaryThinScaledSamplePackets.lean#L304).

  The [joined factor and archive preparation](OnlineReachabilityPreservers/SteinerUnaryThinScaledPacketPreparation.lean#L230)
  derives both factors from the original cutoff and unary vertex count, then
  rewrites the ranks.
  The [original fair-threshold run](OnlineReachabilityPreservers/SteinerUnaryThinFairThresholds.lean#L263)
  feeds it the canonical sample archive generated directly from the original
  graph and fair seed. It leaves the unread seed suffix and graph available
  and outputs the binary admission dimension and revised archive. The
  [original-input polynomial](OnlineReachabilityPreservers/SteinerUnaryThinFairThresholds.lean#L347)
  covers both parts. A [short seed](OnlineReachabilityPreservers/SteinerUnaryThinFairThresholds.lean#L321)
  halts before the rescaling step and retains the prior archive.

  The native selector can serve a trace under the simple-route promise with
  one supplied threshold per distinct arc. Admission uses the vertex count
  and keeps each first non-self request. The re-encoded thresholds preserve
  rounding at the clipped user cutoff on that admitted list. When a
  comparison subgraph serves the fixed simple-route-thin trace, the exact
  output preserves every prefix with irrevocable purchases. The expected-size
  and high-probability bounds use independent uniform original thresholds
  before re-encoding.
  [Native run with re-encoded thresholds](OnlineReachabilityPreservers/SteinerUnaryThinServiceSimpleGraphs.lean#L31)
  · [Simple-route guarantee for the native output](OnlineReachabilityPreservers/SteinerUnaryThinServiceSimpleGraphs.lean#L74).

  The re-encoded sample stream and the complete selector input have a cubic
  length bound in the original graph, cutoff and arrival words and unary
  dimension. This composes with the native selector clock for execution on
  the prepared rows.
  [Re-encoded sample length](OnlineReachabilityPreservers/SteinerUnaryThinServiceSimpleClock.lean#L8)
  · [Native execution bound in the original lengths](OnlineReachabilityPreservers/SteinerUnaryThinServiceSimpleClock.lean#L84).

  The native selected graph satisfies the same fair-bit bounds when the
  supplied bit array determines the re-encoded threshold rows. One
  array governs every prefix, with at most \(2|E|^2\) bits.
  [Native output under the finite fair-bit law](OnlineReachabilityPreservers/SteinerThinNativeSimpleFairBits.lean#L19).

  The [original-input simple-route run](OnlineReachabilityPreservers/SteinerUnaryThinFairSimpleSelection.lean#L362)
  begins with the raw graph, unary vertex count, binary cutoff, chronological
  request queue and one array of fair bits. It generates the thresholds and
  admits each first non-self request at the vertex-count cutoff. The exact
  rank scaling preserves the rounding comparison at the clipped user cutoff.
  [Theorem 19 for the complete native run](OnlineReachabilityPreservers/SteinerThinNativeRawFairSimple.lean#L72)
  gives the bit budget, exact output, irrevocability, expected size and
  exceedance probability on a fixed simple-route-thin trace. The comparison
  subgraph \(Z\) must serve every request in the trace.
  It allows cyclic graphs, repeated requests and self-pairs. The
  [native prefix output and clock](OnlineReachabilityPreservers/SteinerThinNativeRawFairSimple.lean#L52)
  use only original input lengths. The
  [cumulative polynomial](OnlineReachabilityPreservers/SteinerThinNativeRawFairPrefixes.lean#L41)
  covers one run for each revealed prefix with the same fair array. The
  [expected bound in the paper's rate](OnlineReachabilityPreservers/SteinerThinNativeRawFairSimple.lean#L109)
  is at most \(16e\tau(\lfloor\log_2\max(1,n)\rfloor+1)^2|Z|\), including zero
  edge cost at cutoff zero. A [short seed](OnlineReachabilityPreservers/SteinerUnaryThinFairSimpleSelection.lean#L435)
  stops before service and retains the graph and pending queue.

  The native classifier tests one arrival from the encoded graph and
  request, the all-vertex probe list and an empty sample. Clipping the
  supplied cutoff at the number of vertices preserves the decision and
  bounds the unary header. A native conversion accepts a low-first binary
  cutoff and the unary vertex count on separate tapes. It returns
  the clipped cutoff, restores the vertex count, and uses at most
  \((2n+4)b+2\) transitions for a cutoff word of \(b\) bits.
  The native classifier framer prepends the supplied graph, request,
  probes and clipped tallies to the existing suffix. It inserts the
  empty sample and preserves all four fields. Its clock is linear
  in the field lengths. The combined machine sends the native binary
  decoder’s clipped tallies directly to the framer. It returns the
  exact classifier input and keeps the supplied unary vertex count.
  Graph, request and probes are supplied on their encoded field tapes.
  The prepared native worker uses the supplied factor, initial zero
  table and sampled ranks. It returns the exact chronological archive
  in polynomial transitions in the vertex, arc, admitted request and
  factor bit counts. The prepared machine takes the trace frame, an
  encoded copy of the original graph for fallback and an opaque carry.
  It transfers the actual trace archive to the collector and passes
  the rounded rows and markers to the graph selector. Its output ports
  expose the selected graph, final table and unchanged carry. The clock
  covers the archive transfers, collection and fallback. After typed admission and
  with the prescribed factor, the graph has the same prefix feasibility,
  irrevocability and expected rate as the word evaluator on arbitrary
  raw arrivals.
  For one arrival, the native admission worker runs the clipped classifier
  and the novelty check on two encoded frames. It returns whether the
  request extends the admitted history, with both worker replies intact.
  The transition bound is polynomial in the dimension, supplied arc-row
  count and admitted history length. A single native program reads the
  binary cutoff, forms the exact classifier input and uses that tape
  for the admission test. It keeps both replies, the clipped cutoff
  and the supplied unary vertex count. Its clock also charges the
  cutoff bit width and frame construction. The graph query fields
  and admitted history frame are supplied. A native history framer
  forms the same novelty input from the encoded next request and
  chronological history, with both source words and the output suffix
  preserved. Its clock is linear in the two source lengths. The
  combined program runs this framer directly on the novelty-query
  tape and then tests the request. It reads the candidate and history
  on separate tapes and retains both words. The polynomial clock
  includes history framing, binary cutoff decoding and both tests.
  The encoded graph query fields are supplied. A separate native update
  reads the admission flag and prepends an admitted request to the
  newest-first history. A rejected request returns the saved history
  in two transitions. The exact update takes at most six times the
  vertex count plus five transitions for each typed request. A single
  native reveal now sends the admission flag and candidate directly
  to that update. Its output gives the exact newest-first admitted
  prefix. Both test replies are available and the polynomial clock
  includes the input framers, tests and history update. An arrival-word
  converter produces the directed graph-query row from the same bytes
  used by novelty. It preserves the input and also converts a list of
  rows in its existing order in time linear in the encoded length.
  The combined native reveal writes this row directly to the reachability
  query tape and returns the exact admission flag and updated history.
  Its input includes the encoded graph and vertex probes. The transition
  bound includes the row conversion. A further native composition
  generates the exact diagonal probe rows from the supplied unary vertex
  count. The reachability query uses the generated word in the same run.
  The clock adds quadratic work in the vertex count and preserves the count.
  A native queue reader extracts exactly one original row and preserves
  the unread queue. The history reset clears the other tapes and preserves
  the newest-first history without scanning it. Its clock adds two
  transitions to the number of cleared symbols. A native loader restores
  the cached graph, cutoff bits and vertex count in their original order.
  Its output tapes match the typed input tapes for the next reveal, with
  the request and previous history intact. The native admission loop
  uses one frame on the entire chronological queue. It keeps the first
  occurrence of each non-self pair whose reachability interval fits the
  cutoff. The exact output is the newest-first admitted history. A single
  natural polynomial bounds the transitions in the vertex count, raw
  arc-row count, cutoff bit width, encoded graph length and arrival count.
  A native formatter recodes the saved original words onto the existing
  row reverser's input tape. It returns chronological service rows with
  their original source and target order, and keeps the original history
  and the carried output suffix. One native run sends the saved history
  directly from admission to the formatter, with a quadratic addition
  to the admission clock. The rounding-factor worker clips the original
  binary cutoff at the vertex count, then forms the service factor from
  the clipped tally and the converted count. Both source words are
  preserved, and the clock is polynomial in the vertex count and the
  supplied cutoff bit width. One native run emits both the chronological
  service rows and the factor, preserving the input archive and the
  carried suffix. Clipping gives the same admitted trace as the original
  cutoff. A separate graph worker copies the archived graph directly
  into the native canonicalizer and returns the distinct directed arc
  rows in canonical rank order. The original raw graph stays available.
  The arc counter scans the serialized rows and restores them. It also
  returns the reversed word used by the service frame and one unary
  tally per directed arc row. A single run now links admission, factor
  calculation, graph canonicalization and arc counting. It returns the
  ordered admitted requests, the canonical arc word and its byte reversal,
  and the distinct-arc count. Its clock is polynomial in the original
  input lengths. The joined dense initializer uses the original unary
  vertex count and the computed distinct-arc count. It builds all ordered
  vertex-pair keys and exactly one separately delimited zero cell of
  width one more than the arc count for each ordered pair. The earlier
  output words and both original counts are retained. A native word
  worker converts the unary arc count to the binary ceiling and produces
  byte reversals of that ceiling, the factor, the dense keys and the
  initial table for the service tapes. It restores the original source
  words. One combined run now prepares the chronological service rows
  and all deterministic fields of the service frame from the raw graph,
  cutoff and arrival queue. The native replay passes these fields and the
  supplied typed threshold rows directly to the service worker. It consumes
  the admitted queue and returns the reversed service records and final
  load table. The full service replay also has one transition polynomial
  in the lengths of the five supplied tapes, including the threshold rows.
  The connected native selector copies the live record archive in
  chronological order and collects the rounded arcs and miss flags.
  The folded rounded word is returned when there are no misses. On a miss,
  the selector uses the preserved canonical input graph. A single transition
  polynomial in the original tape lengths covers the replay, archive copy,
  collection and selector. With one supplied threshold per original arc,
  the exact native output agrees with the interval-thin controller.
  Suppose a comparison subgraph serves every interval-thin request.
  Reusing the same thresholds on all prefixes preserves those requests,
  including repeats and self-pairs, with irrevocable purchases. The
  expected final size bound uses independent uniform thresholds.
  [One original-input classification](OnlineReachabilityPreservers/SteinerUnaryLateIntervalOriginalMachine.lean#L484)
  · [Classifier input bound](OnlineReachabilityPreservers/SteinerUnaryLateIntervalOriginalMachine.lean#L520)
  · [Native binary cutoff conversion](OnlineReachabilityPreservers/SteinerBinaryClippedThresholdMachine.lean#L282)
  · [Cutoff input-size bound](OnlineReachabilityPreservers/SteinerBinaryClippedThresholdMachine.lean#L298)
  · [Exact native classifier frame](OnlineReachabilityPreservers/SteinerUnaryThinClassifierFrameMachine.lean#L254)
  · [Binary cutoff and frame in one run](OnlineReachabilityPreservers/SteinerUnaryThinClassifierBinaryFrameMachine.lean#L272)
  · [Returned frame and cutoff tapes](OnlineReachabilityPreservers/SteinerUnaryThinClassifierBinaryFrameMachine.lean#L298)
  · [Joined admission worker](OnlineReachabilityPreservers/SteinerUnaryThinAdmissionMachine.lean#L339)
  · [Admission transition bound](OnlineReachabilityPreservers/SteinerUnaryThinAdmissionMachine.lean#L405)
  · [Exact next chronological request](OnlineReachabilityPreservers/SteinerUnaryThinAdmissionMachine.lean#L434)
  · [Binary cutoff through native admission](OnlineReachabilityPreservers/SteinerUnaryThinBinaryAdmissionMachine.lean#L242)
  · [Native novelty-frame clock](OnlineReachabilityPreservers/SteinerUnaryThinHistoryFrameMachine.lean#L145)
  · [Exact history query](OnlineReachabilityPreservers/SteinerUnaryThinHistoryFrameMachine.lean#L171)
  · [One admission from both raw input words](OnlineReachabilityPreservers/SteinerUnaryThinBinaryHistoryAdmissionMachine.lean#L195)
  · [Native admitted-history update](OnlineReachabilityPreservers/SteinerUnaryThinHistoryUpdateMachine.lean#L146)
  · [One reveal with the exact history update](OnlineReachabilityPreservers/SteinerUnaryThinAdmissionHistoryStepMachine.lean#L181)
  · [One row in the graph-query encoding](OnlineReachabilityPreservers/SteinerUnaryThinRequestEncodingMachine.lean#L178)
  · [Exact conversion of an arrival list](OnlineReachabilityPreservers/SteinerUnaryThinRequestEncodingMachine.lean#L142)
  · [One native reveal from the original word](OnlineReachabilityPreservers/SteinerUnaryThinRawArrivalStepMachine.lean#L336)
  · [One native reveal with generated probes](OnlineReachabilityPreservers/SteinerUnaryThinProbeArrivalMachine.lean#L245)
  · [Read the next original row](OnlineReachabilityPreservers/SteinerUnaryThinNextArrivalMachine.lean#L152)
  · [Empty queue](OnlineReachabilityPreservers/SteinerUnaryThinNextArrivalMachine.lean#L192)
  · [Reset preserving admitted history](OnlineReachabilityPreservers/SteinerUnaryThinHistoryResetMachine.lean#L118)
  · [Reset bound after a reveal](OnlineReachabilityPreservers/SteinerUnaryThinHistoryResetMachine.lean#L169)
  · [Reload the three cached fields](OnlineReachabilityPreservers/SteinerUnaryThinReloadFrameMachine.lean#L167)
  · [Exact native input tapes](OnlineReachabilityPreservers/SteinerUnaryThinProbeInputTapes.lean#L28)
  · [Reloaded input ready for admission](OnlineReachabilityPreservers/SteinerUnaryThinArchivedInput.lean#L73)
  · [One reveal with an unread suffix](OnlineReachabilityPreservers/SteinerUnaryThinChronologicalAdmission.lean#L366)
  · [Native admission over the complete trace](OnlineReachabilityPreservers/SteinerUnaryThinChronologicalAdmission.lean#L539)
  · [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryThinChronologicalAdmission.lean#L565)
  · [Chronological service rows from the original history](OnlineReachabilityPreservers/SteinerUnaryThinChronologicalRows.lean#L124)
  · [Combined raw admission and service row output](OnlineReachabilityPreservers/SteinerUnaryThinOrderedArrivals.lean#L149)
  · [Combined polynomial clock](OnlineReachabilityPreservers/SteinerUnaryThinOrderedArrivals.lean#L203)
  · [Rounding factor from the original cutoff and tally](OnlineReachabilityPreservers/SteinerUnaryThinRawFactor.lean#L293)
  · [Joint preparation of service rows and rounding factor](OnlineReachabilityPreservers/SteinerUnaryThinOrderedFactor.lean#L148)
  · [Exact admission under clipping](OnlineReachabilityPreservers/SteinerUnaryThinOrderedFactor.lean#L214)
  · [Joint polynomial clock](OnlineReachabilityPreservers/SteinerUnaryThinOrderedFactor.lean#L232)
  · [Canonical service arc rows from the raw graph](OnlineReachabilityPreservers/SteinerUnaryThinRawArcRows.lean#L179)
  · [Arc row count and reversed word](OnlineReachabilityPreservers/SteinerUnaryThinArcRowCount.lean#L187)
  · [Native preparation of service rows, factor, and graph](OnlineReachabilityPreservers/SteinerUnaryThinGraphPreparation.lean#L192)
  · [Graph preparation polynomial](OnlineReachabilityPreservers/SteinerUnaryThinGraphPreparation.lean#L274)
  · [Dense service fields from the computed counts](OnlineReachabilityPreservers/SteinerUnaryThinDensePreparation.lean#L175)
  · [Dense preparation polynomial](OnlineReachabilityPreservers/SteinerUnaryThinDensePreparation.lean#L244)
  · [Exact table worker output tapes](OnlineReachabilityPreservers/SteinerUnaryThinDenseInputsMachine.lean#L265)
  · [Native ceiling and reversed service words](OnlineReachabilityPreservers/SteinerUnaryThinServiceWords.lean#L210)
  · [Combined deterministic service preparation](OnlineReachabilityPreservers/SteinerUnaryThinServicePreparation.lean#L187)
  · [Combined service preparation polynomial](OnlineReachabilityPreservers/SteinerUnaryThinServicePreparation.lean#L266)
  · [Native service replay from the original input with supplied threshold rows](OnlineReachabilityPreservers/SteinerUnaryThinServiceReplay.lean#L325)
  · [Quartic size of the service trace frame](OnlineReachabilityPreservers/SteinerUnaryThinServiceReplayClock.lean#L74)
  · [Native replay polynomial in the original tape lengths](OnlineReachabilityPreservers/SteinerUnaryThinServiceReplayClock.lean#L195)
  · [Original-input replay with native graph selection](OnlineReachabilityPreservers/SteinerUnaryThinServiceSelection.lean#L356)
  · [Full selection run polynomial in the input tape lengths](OnlineReachabilityPreservers/SteinerUnaryThinServiceSelectionClock.lean#L60)
  · [Exact native output tape](OnlineReachabilityPreservers/SteinerUnaryThinServiceOriginalGraphs.lean#L28)
  · [Canonical-sample native original-input run](OnlineReachabilityPreservers/SteinerUnaryThinServiceOriginalGraphs.lean#L39)
  · [Interval-thin original-input guarantees](OnlineReachabilityPreservers/SteinerUnaryThinServiceOriginalGraphs.lean#L68)
  · [Native prepared service clock](OnlineReachabilityPreservers/SteinerUnaryThinTraceForFactor.lean#L253)
  · [Native collector](OnlineReachabilityPreservers/SteinerUnaryThinTraceForFactor.lean#L86)
  · [Native selector](OnlineReachabilityPreservers/SteinerUnaryThinTraceForFactor.lean#L109)
  · [Connected prepared execution](OnlineReachabilityPreservers/SteinerUnaryThinPreparedPipelineMachine.lean#L540)
  · [Returned tape contents](OnlineReachabilityPreservers/SteinerUnaryThinPreparedPipelineMachine.lean#L523)
  · [Prepared outputs on arbitrary arrivals](OnlineReachabilityPreservers/SteinerUnaryThinPreparedArrivals.lean#L36).

  The late replay uses the arc list for
  arrival classification, both ordered hub-leg lists, and the test for
  a thick miss. Its fixed-height bound charges these scans and trace-list
  operations on feasible traces. The older graph and search records and
  the evaluation count agree for all inputs.
  [Replay with late classification work](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1154).
  The list-backed hub replay shares an explicit vertex list with both
  orientations of the hub routing. It charges their reachability searches,
  merging the hub arcs, the service query at each hit, and merging the
  resulting hub and thin graphs. On feasible traces it returns the same
  prefix graphs and evaluation count in both seed branches. It uses a
  measured late word count alongside the earlier early search charge, and
  includes the earlier arc-inspection count for the rounded thin service
  tests.
  [Replay with list-backed hub routing](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1506).
  The outer union now filters the late graph against the early arc set
  and appends the disjoint remainder. The count includes each membership
  scan and the append. The replay keeps the same graph and search records
  and evaluation count, and its fixed-height feasible-prefix bound includes
  the new union. Remaining thin service, container, and bit operations
  lie outside this particular tally. The original unary entry has a
  [native transition bound](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixInputSize.lean#L66).
  [Replay with the outer union charged](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1525).
  The weighted network evaluator now has a separate implementation that
  takes a complete list of ordered pairs and stores accepted cuts in a
  list. It charges the scans for free and paid arcs, the charge reads,
  the rounded capacity arithmetic, and the paid outgoing cut. It returns
  the same charge values and ordered cuts as the earlier weighted run.
  [Weighted charge history](OnlineReachabilityPreservers/SteinerWeightedChargeWork.lean).
  The early forest evaluator builds the complete duplicate-free key list
  once from its roots, sides, histories, and network labels. It uses the
  measured weighted solver at each metric prefix. The scale, original
  setup tallies, and rounded graph agree with the earlier evaluator. The
  ordinary search tally is no larger, and a separate fixed-height budget
  bounds the new weighted solver and the seed reads.
  [Forest pair keys](OnlineReachabilityPreservers/SteinerForestPairKeysWork.lean#L284)
  · [Weighted early evaluator](OnlineReachabilityPreservers/SteinerFinWeightedReplayWork.lean#L286).
  The complete prefix replay uses this early evaluator alongside the
  list-backed late phase and the metered outer union. Every prefix graph
  and the evaluation count agree with the earlier replay. The combined
  recorded work has a fixed-height polynomial bound on feasible traces.
  [Replay comparison](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1635)
  · [Bounded full-prefix replay](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1667).
  A measured forest-rounding evaluator can consume those charge reads.
  It counts the forest membership scans, weights and charges read by
  ancestor tests, and the capacity arithmetic. It returns the same
  rounded forest as the earlier rounding and separately bounds the seed
  reads.
  [Charge magnitude after the weighted run](OnlineReachabilityPreservers/SteinerWeightedChargeWork.lean#L629)
  · [Rounding with measured charge reads](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L1468).
  The standalone cutoff evaluator computes powers by doubling and clips
  a strictly rounded capacity with at most as many halvings as the tier
  number. Its word bound includes the supplied reads and cutoff arithmetic. It can
  reuse the powers across cutoffs in the same rounding tier.
  [Capped dyadic capacity](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L112)
  · [Cutoff arithmetic](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L203).
  A separate evaluator constructs the actual ancestor prefixes,
  scans them for each minimum, and builds the parent history. Given
  the two powers, its cutoff agrees with the reference and its word
  bound includes those operations.
  [Exact ancestor rows](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L276)
  · [Cutoff with measured ancestors](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L429).
  The forest trials use these stored-history computations in every
  tier that passes its gate. Each check shares its two powers across
  thresholds and charges the parent arcs used for capacity lookups.
  The threshold work and seed reads have separate bounds. The trials choose the same links as the prior evaluator.
  [Measured tier arithmetic](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L1503).
  The complete replay uses this charge reader in the early rounding
  phase. Its prefix graphs and evaluation count agree with the earlier
  replay. The measured polynomial includes these reads and the capacity
  rounding.
  [Early rounding preparation](OnlineReachabilityPreservers/SteinerFinWeightedReplayWork.lean#L397)
  · [Complete replay with charge reads](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1737).
  Given a complete list of distinct forest vertices, a measured attachment
  builder scans the two leaf groups together and counts both unions with
  the free arcs. It returns the same weighted requests in the same order.
  [Metered forest requests](OnlineReachabilityPreservers/SteinerForestAttachmentsWork.lean#L210).
  The complete replay takes the forest rows from its existing key
  enumeration and uses them for all evaluated early metric prefixes.
  Its prefix graphs and evaluation counts agree with the history replay,
  and the feasible-prefix polynomial includes the attachment work.
  [Shared forest rows and keys](OnlineReachabilityPreservers/SteinerForestPairKeysWork.lean#L236)
  · [Complete replay with attachment work](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1806).
  The weighted separator and forest rounding also meter both terminal
  labels and the stored-distance lookup when they query a weight. The
  original weight values, prefix graphs, and evaluation count are exact.
  The feasible-prefix work bound includes these queries.
  [Measured weight query](OnlineReachabilityPreservers/SteinerForestLabelWork.lean#L73)
  · [Complete replay with measured metric reads](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1867).
  A separate routine expands bought forest links from supplied template
  rows and the original arc list. It meters the membership scans, both
  labels of each expanded link, the exact original route selection, and
  the arc unions. When the supplied rows contain the bought links it
  returns the full expanded graph.
  [Measured expansion](OnlineReachabilityPreservers/SteinerForestExpansionWork.lean#L192).
  The complete replay reuses the original arcs and forest template for
  all early prefix expansions and the final expansion when validation
  succeeds. The same checks produce the same fallback decision, graphs,
  and replay evaluation count. Its feasible-prefix work bound includes
  the expansion.
  [Early expansion and validation](OnlineReachabilityPreservers/SteinerEarlyReplay.lean#L629)
  · [Complete replay with measured expansion](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1928).
  The measured early validation scans the supplied arcs for the expanded
  graph, runs the reverse reachability search, and tests the source. The
  feasible-prefix work bound covers these steps on every nonempty early prefix
  check, preserving the same graph and evaluation count.
  [Measured demand check](OnlineReachabilityPreservers/SteinerIntervalWork.lean#L298)
  · [Complete replay with measured early validation](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L1989).
  Early assembly extends the reversed request history and recovers each
  nonempty prefix with its final request. It records the checks and merges
  the bought links once all checks pass. The graph and ordinary search tally
  agree with those from the prefix table, and the feasible trace bound now
  includes this assembly inside the complete replay.
  [Measured prefix assembly](OnlineReachabilityPreservers/SteinerEarlyReplay.lean#L802)
  · [Complete replay with measured prefix assembly](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2050).
  Every reached early metric now uses the measured gates, ancestor
  cutoffs, and parent-arc keys from the forest trials. This uses the same
  weighted separator run and preserves the prefix graphs and evaluation
  count on every trace. The feasible-prefix polynomial includes the new
  charges.
  [Prepared arithmetic](OnlineReachabilityPreservers/SteinerFinWeightedReplayWork.lean#L805)
  · [Complete replay with measured rounding](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2111).
  A standalone list-backed rounding evaluator builds the trial and tier
  indices once, scans the stored links, and keeps each selected link once.
  With the full forest link list, it returns the same graph and bounds
  the assembly and seed reads.
  [Measured trial and tier rows](OnlineReachabilityPreservers/SteinerRoundingWork.lean#L1750).
  The complete replay shares the same list with the expansion step.
  Its prefix graphs and evaluation counts agree on every trace, and the
  feasible-prefix bound includes trial and tier enumeration and forest
  link selection.
  [Complete replay with list-backed trials](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2172).
  A standalone weighted residual search uses the stored capacity rows and
  an explicit vertex count. It measures the flow reads from the retained
  augmenting paths, the residual row scans, the route searches, and the
  final source-side search. It returns the same cut decision and vertex set.
  [Measured weighted residual search](OnlineReachabilityPreservers/SteinerWeightedChargeWork.lean#L872).
  The weighted cover now has an evaluator that supplies the same vertex
  count to every residual search. Using the complete key list, it returns
  the reference charges and accepted cuts in order. The proof bounds the
  run and the cost and magnitude of each charge read.
  [Weighted cover with residual rows](OnlineReachabilityPreservers/SteinerWeightedChargeWork.lean#L1018).
  The complete replay counts the forest vertex rows once and supplies
  the exact weighted-network depth to each early metric. The same
  accepted cuts give the same charge values and lookup costs, and all
  prefix graphs and evaluation counts agree with the earlier replay.
  The feasible-prefix bound includes the depth setup and weighted
  residual searches. The trial-count calculation still enumerates the
  original vertices at each reached metric. This enumeration, later
  service steps, and bit and native costs remain outside the bound.
  [Complete replay with measured weighted search](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2233).
  The [late evaluator](OnlineReachabilityPreservers/SteinerHubRouteWork.lean#L528)
  also uses the measured thin service tests. The [complete replay](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2330)
  combines this with the measured weighted search and preserves every
  previous record and evaluation count. Its [feasible-prefix bound](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2389)
  includes the added service work. The [measured trial-count replay](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2421)
  computes the early metric's count once by halving the supplied original
  vertex count. It retains the same prefix records and adds only the
  trial-count setup tally, bounded by \(7n+12\). Other arithmetic and
  bit and native execution costs remain outside this bound.
  The [thin arithmetic replay](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2520)
  also measures the update cap and the shared part of the rounding
  factor once. Each late call adds its cutoff to that stored offset.
  The [feasible-prefix bound](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2578)
  includes this setup and per-call work and keeps all prefix records
  and evaluation counts.
  A [binary setup evaluator](OnlineReachabilityPreservers/SteinerThinBitArithmeticWork.lean#L64)
  computes the same two thin parameters from canonical binary input
  lists. Its recorded bit-list work is polynomial in the two input
  lengths. The [binary trial-count evaluator](OnlineReachabilityPreservers/SteinerEarlyBitArithmeticWork.lean#L68)
  computes the early trial count with a polynomial bit-list tally as well.
  The [binary initializer](OnlineReachabilityPreservers/SteinerThinBitInitializationWork.lean#L85)
  builds the actual zero load table from binary dimensions. Its bound counts
  the cells, the numeric payload width, and the input word lengths.
  The [binary indexed load access](OnlineReachabilityPreservers/SteinerBinaryIndexedWork.lean#L112)
  agrees with thin load table reads and replacements. Its bound is polynomial
  in the address word lengths and the number of supplied cells. The
  [fixed-width binary cut evaluator](OnlineReachabilityPreservers/SteinerThinBitLoadWork.lean#L207)
  also charges the payload increments and gives the same loads after a
  duplicate-free cut when the values fit. The [binary thin rounding comparison](OnlineReachabilityPreservers/SteinerThinBitRoundingWork.lean#L79)
  shifts the sampled threshold right and compares it with the factor. Its
  tally is polynomial in the supplied word lengths even for very large shift
  values. The [binary threshold scan](OnlineReachabilityPreservers/SteinerThinBitScanWork.lean#L144)
  combines these tests with exact encoded load reads. It returns the same
  rounded arc set as the word-work evaluator on duplicate-free encoded rows.
  The [binary-label reachability evaluator](OnlineReachabilityPreservers/SteinerBinaryReachWork.lean#L186)
  agrees with the list demand test given injective bounded-width labels.
  It charges comparisons bit by bit and preserves the order of visited
  vertex lists. The [binary trial evaluator](OnlineReachabilityPreservers/SteinerThinBitServiceWork.lean#L79)
  uses the passing labels directly and agrees with the existing thin replay's
  miss flag on valid encoded inputs. On a supplied sequence of distinct-arc
  cuts and queries, the [binary trace evaluator](OnlineReachabilityPreservers/SteinerThinBitCutTraceWork.lean#L164)
  starts from zero and agrees on every miss flag and the ending indexed loads.
  The terminal multiplicity bound keeps all earlier updates within the
  payload width. A [planned step bound](OnlineReachabilityPreservers/SteinerThinBitCapacityPlanWork.lean#L44)
  lets the evaluator reserve a sufficient width before examining the cut trace.
  Given the encoded original and residual arcs, [outgoing-cut extraction](OnlineReachabilityPreservers/SteinerBinaryResidualCutWork.lean#L138)
  finds the residual source side and returns its outgoing original arcs in order.
  The [binary flow cut](OnlineReachabilityPreservers/SteinerBinaryFlowCutWork.lean#L151)
  also produces the residual arcs from a complete supplied table of unsigned
  capacities and signed flow entries. The tally includes both the arithmetic
  and label comparisons. The [binary unit update](OnlineReachabilityPreservers/SteinerBinaryFlowAugmentWork.lean#L155)
  applies a supplied path to the signed table and keeps each capacity word.
  The [terminal cut comparison](OnlineReachabilityPreservers/SteinerCutFlow.lean#L567)
  lets a cut implementation choose any valid augmenting paths. A valid flow
  that attains the supply or stalls gives the same reference result.
  The [binary route search](OnlineReachabilityPreservers/SteinerBinaryPathWork.lean#L298)
  finds a shortest simple path in supplied encoded arcs up to a specified depth.
  It uses the supplied arc order to choose among shortest paths. From a
  complete supplied capacity table, the [binary separator](OnlineReachabilityPreservers/SteinerBinaryFlowRunWork.lean#L249)
  starts with zero flow, applies its own augmentations, and agrees with the
  reference separator on whether it finds a cut and on the cut's arc set.
  The tally is polynomial in the numeric supply, table size, and word widths.
  [Capacity clipping](OnlineReachabilityPreservers/SteinerClippedFlowCut.lean#L13)
  preserves the exact reference response when each nonnegative capacity is
  capped at the supply. The [binary clipped power](OnlineReachabilityPreservers/SteinerBinaryClippedPowerWork.lean#L89)
  evaluates a capped power of two within the supplied word widths.
  The [binary demand interval](OnlineReachabilityPreservers/SteinerBinaryIntervalWork.lean#L138)
  obtains the exact ordered interval arcs from the supplied encoded graph.
  The [binary capacity scan](OnlineReachabilityPreservers/SteinerBinaryThinCapacityWork.lean#L87)
  forms the clipped capacities from the encoded load table for supplied
  arc keys. The [binary thin cut](OnlineReachabilityPreservers/SteinerBinaryThinCutWork.lean#L141)
  computes the interval, capacities, and reference outgoing cut from the
  original encoded graph and current binary load cells. The [binary thin loop](OnlineReachabilityPreservers/SteinerBinaryThinLoopWork.lean#L148)
  prepares the interval once and carries out each load update on the same
  represented table for one feasible demand with supplied fuel. The [binary fractional cover](OnlineReachabilityPreservers/SteinerBinaryThinCoverWork.lean#L155)
  initializes the zero table at a sufficient width and carries its state
  across all arrivals. The total number of updates is bounded by the
  reference load potential. The [binary rounded demand step](OnlineReachabilityPreservers/SteinerBinaryThinDemandWork.lean#L77)
  finishes the fractional updates for one arrival before it scans the
  supplied threshold rows and tests reachability in the resulting graph.
  With the rows for a fixed sample, the [binary thin run](OnlineReachabilityPreservers/SteinerBinaryThinRoundRunWork.lean#L198)
  starts at zero and returns the exact thin graph. An empty list gives an
  empty graph, any missed prefix selects the original graph, and otherwise
  the last rounded graph is returned. The [indexed sample entry](OnlineReachabilityPreservers/SteinerBinaryThinSampleWork.lean#L197)
  constructs these rows using the decoder's shared arc index and its stored
  thresholds. The [finite-input entry](OnlineReachabilityPreservers/SteinerBinaryFinInputWork.lean#L174)
  encodes the graph and requests and generates all ordered pairs from the
  supplied vertex list. The [typed output](OnlineReachabilityPreservers/SteinerBinaryFinOutputWork.lean#L155)
  decodes the selected arcs and assembles the reference thin graph. Its
  work bound uses the length of the original arc list. The [late evaluator](OnlineReachabilityPreservers/SteinerBinaryLateWork.lean#L27)
  combines that graph with the existing hub routes and preserves the thick
  full-graph fallback. Its bound adds the hub word work and the binary thin
  work. The [prepared late controls](OnlineReachabilityPreservers/SteinerBinaryLateControlsWork.lean#L88)
  compute the count words, rounding factor, and fuel for that evaluator.
  The [seeded replay with binary late rounds](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2796)
  runs that evaluator with the decoded thin sample at each prefix and
  keeps the measured early evaluator. It proves the exact reference graph
  at every feasible prefix, including the budget-exhaustion fallback.
  Its [whole-run tally](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2808)
  includes preparation, seed decoding, indexing, and the mixed work
  at every replayed prefix. The [native original-prefix program](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixMachine.lean#L270)
  has a polynomial transition bound for one revealed prefix and its supplied finite tape.
  In the early weighted cover, the [binary charge update](OnlineReachabilityPreservers/SteinerBinaryWeightedLoadWork.lean#L44)
  maintains the remainder, doubling factor, and exact weighted numerator
  for one paid edge, with a bound in the input word widths. The [binary weighted capacity](OnlineReachabilityPreservers/SteinerBinaryWeightedCapacityWork.lean#L129)
  rounds that numerator by the cost and caps the capacity at the supplied
  flow amount. The [weighted separator](OnlineReachabilityPreservers/SteinerBinaryWeightedCutWork.lean#L155)
  builds the capacities from the current pair states and request-local free
  arcs. It returns the same optional paid cut as the reference. The [table update](OnlineReachabilityPreservers/SteinerBinaryWeightedUpdateWork.lean#L138)
  advances the states selected by a supplied cut and preserves the ordered
  keys and labels. The [weighted loop](OnlineReachabilityPreservers/SteinerBinaryWeightedLoopWork.lean#L62)
  generates and applies those cuts successively for one demand. It returns
  the represented reference charges and the same chronological cuts.
  The [weighted trace](OnlineReachabilityPreservers/SteinerBinaryWeightedTraceWork.lean#L78)
  carries the updated table through every demand with its own free arcs.
  It returns the full reference cut history and final paid charges.
  The [binary initializer](OnlineReachabilityPreservers/SteinerBinaryWeightedInitWork.lean#L44)
  uses the supplied key and cost readers to build zero-charge rows. It
  derives the [reference scale and fuel](OnlineReachabilityPreservers/SteinerBinaryWeightedInitWork.lean#L170)
  from the total paid cost. The [weighted run from zero](OnlineReachabilityPreservers/SteinerBinaryWeightedRunWork.lean#L97)
  combines these steps and encodes typed requests with their own free arcs.
  Its work bound includes preparation and the full chronological cover.
  The [metric forest labels](OnlineReachabilityPreservers/SteinerBinaryForestLabelsWork.lean#L64)
  distinguish every network vertex and supply the exact network size.
  The rank uses the network tag, original root, side, and bounded history.
  The [binary fractional forest run](OnlineReachabilityPreservers/SteinerBinaryForestFractionalWork.lean#L154)
  builds the pair keys and each request's leaf attachments. With the
  prepared paid and free forest classes and the exact hop reader, it
  returns the reference fractional state and chronological cuts.
  The [weighted capacity reader](OnlineReachabilityPreservers/SteinerBinaryWeightedUnitsWork.lean#L87)
  searches those binary labels and returns the exact clipped capacity.
  The [ancestor cutoff lemma](OnlineReachabilityPreservers/SteinerBinaryWeightedUnitsWork.lean#L130)
  proves that clipping above a tier's cap preserves its rounding tests.
  The [forest rounding evaluator](OnlineReachabilityPreservers/SteinerBinaryForestRoundingWork.lean#L101)
  reads the supplied binary paid states and zero-cost forest arcs.
  With fixed trial samples it returns the reference rounded forest and
  counts the row work and seed reads separately.
  The [combined forest run](OnlineReachabilityPreservers/SteinerBinaryForestRunWork.lean#L46)
  feeds the final rows of the binary fractional trace into this evaluator.
  It gives the exact reference rounded forest and bounds both recorded
  tallies for the supplied typed forest data, hop reader, and trial samples.
  A [single weighted plan pass](OnlineReachabilityPreservers/SteinerWeightedPlanWork.lean#L116)
  keeps the original plan and the typed zero-cost rows. The
  [prepared early evaluator](OnlineReachabilityPreservers/SteinerFinWeightedReplayWork.lean#L1179)
  uses those rows, the finite hop table, and the measured trial count for
  binary forest calls. It returns the reference early prefix graph for the
  supplied trials, including the full-graph fallback on validation failure.
  The [seeded replay with both binary solvers](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L2935)
  uses the same decoded sample for the early and late phases. On feasible
  traces it returns the reference fixed-budget graph at each prefix and
  preserves the number of evaluated prefixes, including on seed exhaustion.
  The [combined work theorem](OnlineReachabilityPreservers/SteinerFinTraceReplayWork.lean#L3087)
  bounds every recorded field of this replay. It includes the shared
  preparation, seed decoding, prefix dispatch, and both solver phases
  in the mixed word and binary-list model.
  The [input-size bound](OnlineReachabilityPreservers/SteinerBinaryReplaySizeWork.lean#L26)
  depends only on the vertex and arc counts, raw arc list length, forest
  height, and demand count. The same theorem checks the reference graph
  at every feasible prefix and the exact evaluation count.
  At fixed forest height a [single polynomial](OnlineReachabilityPreservers/SteinerBinaryReplayAsymptotics.lean#L171)
  bounds the sum of the recorded work and the prescribed number of fair bits.
  The [executable competitive bound](OnlineReachabilityPreservers/SteinerBinaryReplayCompetitive.lean#L56)
  applies Theorem 21 to the final graph returned by this replay. Uniform
  fixed-length seeds give the claimed expected edge bound on every fixed
  feasible trace, against any offline subgraph that serves it.
  The [metered final result](OnlineReachabilityPreservers/SteinerBinaryReplayResultWork.lean#L68)
  also charges for counting the input arcs and scanning the retained
  records to return the final graph. Its recorded work and fair-bit supply
  obey a [fixed-height polynomial](OnlineReachabilityPreservers/SteinerBinaryReplayAsymptotics.lean#L194).
  The [arrival interface](OnlineReachabilityPreservers/SteinerBinaryArrivals.lean#L39)
  sees only the new request and its stored history, and reuses the same bit
  word for every prefix solve. Its [exact total](OnlineReachabilityPreservers/SteinerBinaryArrivals.lean#L92)
  charges every replay and the history reversal at each arrival.
  One [Theorem 21 statement](OnlineReachabilityPreservers/SteinerBinaryArrivals.lean#L188)
  gives feasibility, irrevocability, polynomial recorded work including the
  bit supply, and the expected edge bound on a fixed feasible trace.
  The [sampled arrival theorem](OnlineReachabilityPreservers/SteinerBinaryArrivals.lean#L329)
  starts from a stream of independent fair bits. It computes the exact bit
  budget from the input graph, draws that many bits into one array before
  any demand, and reuses the array throughout the run. Its fixed-height
  recorded work includes those initialization steps. The competitive
  expectation holds against any offline subgraph serving the fixed trace.
  The [raw arc-list entry point](OnlineReachabilityPreservers/SteinerRawArcRows.lean)
  constructs the graph before sampling, even when an arc occurs more than
  once. Its polynomial recorded-work bound includes that construction.
  The ingestion tally counts equality of finite vertex labels as a primitive.
- [The acyclic cleaning construction](OnlineReachabilityPreservers/BalancedRegularization.lean)
  retains at least a sixteenth of the incidence mass within the original vertex
  and path budgets. In the dense regime it proves the lower and upper caps
  from Lemmas 23 and 39 and preserves both bridge exclusions at every size.
  The [extremal conclusion](OnlineReachabilityPreservers/CommonOrderExtremal.lean)
  applies this at any positive vertex and path budgets in a common vertex order.
  For each bridge cutoff up to size three, the [locally ordered extremum](OnlineReachabilityPreservers/LocalOrderExtremal.lean)
  gives the same caps and mass guarantee at the corresponding maximum over all simple lists.
- At every half cutoff through five and full cutoff through six, a
  witness at the unrestricted indexed maximum retains at least \(M/392\),
  fits both budgets, and satisfies all four factor-four caps around its
  own averages. For cutoffs of at least two in the same ranges, the
  feasible literal maximum over distinct nonempty paths has a literal
  witness of mass at least \(M/7056\) with the same budgets and caps.
  [Indexed and literal output-average cleaning](OnlineReachabilityPreservers/OutputAverageShortCleaning.lean).
- At half cutoff six, full exclusion through size three suffices for
  the same output-average guarantees. Opposite-intersection pruning
  makes the two width splits safe after restricting both supports.
  When the input already has unique intersections, the splits also
  give all four starting-average caps and retain at least \(M/16\).
  [Indexed output averages](OnlineReachabilityPreservers/HalfSixProjection.lean#L130)
  · [Literal output averages](OnlineReachabilityPreservers/HalfSixProjection.lean#L154)
  · [Indexed starting averages](OnlineReachabilityPreservers/HalfSixProjection.lean#L113)
  · [Literal starting averages](OnlineReachabilityPreservers/HalfSixProjection.lean#L173).
- In either bridge mode at cutoff \(k\), assume the simple input excludes
  those bridges and its bipartite incidence graph has girth greater
  than \(k\). Both width splits preserve the exclusion. A projected
  bridge gives a closed trail of at most \(2k\) edges, and a repeated
  incidence-graph vertex would leave two circuits each longer than
  \(k\). For mass \(M\) at least both positive budgets, the frozen
  witnesses retain at least \(M/16\). The witnesses
  with caps at their own averages retain \(M/392\) indexed or
  \(M/7056\) literal. Both budgets hold in all four results. The
  literal versions take distinct nonempty simple paths and \(k\ge2\).
  [Projection](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L533)
  · [Width splits](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L712)
  · [Indexed starting caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L781)
  · [Literal starting caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L828)
  · [Indexed output caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L867)
  · [Literal output caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L894).
- The same four incidence-graph results allow short cycles. They
  require that no two edge-disjoint cycles through a common row or
  vertex label have combined length at most \(2k\). This condition
  is equivalent to distinct vertices before closure on every closed
  trail of length at most \(2k\).
  [Cycle-pair condition](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L27)
  · [Trail equivalence](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L148)
  · [Width splits](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L703)
  · [Indexed starting caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L767)
  · [Literal starting caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L814)
  · [Indexed output caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L841)
  · [Literal output caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L878).
  The combined length is needed. A simple input with no half-bridges
  has edge-disjoint incidence cycles of lengths four and eight. Any two
  cycles individually of length at most six share an edge, yet the
  original-width split creates a half-six bridge.
  [Original exclusion](OnlineReachabilityPreservers/IncidenceCyclePairAudit.lean#L37)
  · [Split bridge](OnlineReachabilityPreservers/IncidenceCyclePairAudit.lean#L76)
  · [Cycle pair](OnlineReachabilityPreservers/IncidenceCyclePairAudit.lean#L134)
  · [Separate length check](OnlineReachabilityPreservers/IncidenceCyclePairAudit.lean#L206).
- The starting-average result needs the cycle-pair condition only
  at original labels with more than one occupied copy. For the
  consecutive width splits, test rows longer than the original path
  width and vertices whose degrees exceed the original degree width.
  For simple inputs satisfying the selected exclusion at cutoff
  \(k\), the witness retains \(M/16\) with both positive budgets and
  all four starting caps when \(M\) is at least both budgets. The
  literal version takes and gives distinct nonempty rows for \(k\ge2\).
  [Projection on occupied labels](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L489)
  · [Width tests](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L641)
  · [Indexed starting caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L746)
  · [Literal starting caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L792).
- A projection that identifies no occupied incidences sends a bridge to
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
  · [Bridge projection](OnlineReachabilityPreservers/MarkedCyclePairCleaning.lean#L118)
  · [Degree and row splits](OnlineReachabilityPreservers/MarkedCyclePairCleaning.lean#L246)
  · [Starting-average caps](OnlineReachabilityPreservers/MarkedCyclePairCleaning.lean#L259)
  · [Output-average caps](OnlineReachabilityPreservers/MarkedCyclePairCleaning.lean#L279).
- For the row test after degree copying, it suffices to impose the
  marked pair condition in the original graph. Mapping a cycle may identify vertices.
  Orient each short cycle with its root-incident marked edge first, so
  shortening the resulting circuit retains that edge. Edge injectivity
  keeps the two cycles disjoint, and their total length does not increase.
  The test still uses the incidences of the actual copied row pieces.
  [Marks under injective projection](OnlineReachabilityPreservers/MarkedCyclePairTransport.lean#L10)
  · [Marks under edge-injective projection](OnlineReachabilityPreservers/MarkedCyclePairTransport.lean#L90)
  · [Original graph test after degree copying](OnlineReachabilityPreservers/MarkedCyclePairTransport.lean#L110).
- The marked incidences may be packed into the first block at each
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
- There is a joint deletion when some marked support exceeds its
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
- Whole connected components of a finite incidence constraint graph
  can be packed consecutively, keeping all labels of each component
  in one bin. At capacity \(W\) and maximum component size \(b\le W\),
  each bin after the first has at least \(W-b+1\) labels. For original
  width \(W=\lfloor4M/n\rfloor\) with \(n>0\) and \(4b\le W\), the bound
  on the number of extra bins sums within the one-third budget allowance.
  [Width and number of component bins](OnlineReachabilityPreservers/IncidenceComponentPacking.lean#L208)
  · [A component stays in one bin](OnlineReachabilityPreservers/IncidenceComponentPacking.lean#L256)
  · [Quarter-width budget allowance](OnlineReachabilityPreservers/IncidenceComponentPacking.lean#L126).
- Apply component packing to the graph of marked pairs on the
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
- If supplied simple admissible rows retain mass \(K\le M\), the
  same component tests can use the widths determined by \(M\). Both
  original budgets and all four caps at the reference averages hold
  with retained mass at least \(M/R\) when \(8(R+2)M\le9RK\).
  [Vertex copy budget at the reference width](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L365)
  · [Retained-mass component cleaning](OnlineReachabilityPreservers/MarkedComponentCleaning.lean#L602).
- For a simple admissible input of mass \(M\), let \(E\) sum the excess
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
- A row or vertex that already fits its width can stay in one bin.
  The refined charge counts component excess only at endpoints that
  exceed their width. It is at most the original charge \(E\), and
  the same bound \(M/32\) holds under the corresponding loss test.
  [Single-bin case](OnlineReachabilityPreservers/IncidenceComponentPacking.lean#L296)
  · [Charge comparison](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L346)
  · [Shared deletion mask at overlong endpoints](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L367)
  · [Indexed cleaning at the starting averages](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L460)
  · [Distinct nonempty cleaning](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L476).
- Local separator deletions can split marked components before packing.
  Each induced component must fit the original full width if the endpoint already fits,
  or one quarter of that width rounded down otherwise.
  The union of the local deletions is an occupied mask with size at most their total.
  If eighteen times that total is at most \(M\), the same \(M/32\) guarantee holds
  within both budgets, at the starting averages and the original cutoff.
  [Shared mask from local separators](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L147)
  · [Cleaning from a supplied occupied mask](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L405)
  · [Indexed separator cleaning](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L560)
  · [Distinct nonempty separator cleaning](OnlineReachabilityPreservers/MarkedComponentErasure.lean#L579).
- An occupied mask can also break a marked pair by deleting an incidence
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
- For caps measured at the output averages, let \(K\) be the mass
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
- On a quarter-sized rectangle of mass \(m\), use widths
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
  [Packing budget and peeling charge](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L12)
  · [Quarter-rectangle cleaning](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L177)
  · [Indexed retained-rectangle cleaning](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L265)
  · [Distinct nonempty retained-rectangle cleaning](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L324).
- The rectangle test follows from a test on the retained system of mass \(K\).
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
- Exact rounded quarter budgets give a rectangle of mass at least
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
- For full bridges, ordinary degree copying preserves the cutoff, and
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
- Take a quarter rectangle of simple full-free paths with mass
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
  [Peeling charge](OnlineReachabilityPreservers/MarkedComponentQuarterOutput.lean#L57)
  · [Additive quarter bound](OnlineReachabilityPreservers/FullMarkedExactQuarterOutput.lean#L121)
  · [Copied row-component charge](OnlineReachabilityPreservers/FullMarkedQuarterCharge.lean#L19)
  · [Exact quarter selection](OnlineReachabilityPreservers/FullMarkedQuarterCharge.lean#L87)
  · [Indexed output-average cleaning](OnlineReachabilityPreservers/FullMarkedQuarterCharge.lean#L105)
  · [Distinct nonempty output-average cleaning](OnlineReachabilityPreservers/FullMarkedQuarterCharge.lean#L124).
- The copied-row charge can be large even for a dense, regular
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
- Full exclusion is preserved under injective reindexing of the rows.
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
- For the regular reverse-pair example, one order has copied-row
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
- Other fitting quarter rectangles have large copied-row charge in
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
- A simple family excluding half bridges of size two has at most two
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
- First give each quarter vertex up to two colors without erasing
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
- For full bridges, a separate ranking of the vertices for each row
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
- For simple inputs there is an exact finite-cutoff test for preserving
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
- When distinct rows meet at most once, a repeated row in a shortest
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
- For a prescribed consecutive partition of simple full-seven-free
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
- The exact six-step mask test also gives cleaning at the original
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
- A sufficient test records only the four endpoint incidences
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
- A count on the original rows can supply the cutoff-seven repair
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
- Consecutive cuts can also be shifted independently on each long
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
- For specified pieces the mask only needs to count ordered cyclic row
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
- For an ordered cyclic pair, unique intersections give one shared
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
- The preceding cutoff-seven budgets are sufficient conditions. A dense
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
- A different repair counts original incidences shared by several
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
- On the dense family with \(N\) supports above, the same mask of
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
- An initial original-incidence mask can also leave some split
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
- The cuts can also be chosen after fixing the initial mask. A split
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
- The final trim can use the actual cut count. If \(C\) cuts give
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
- Each eligible internal boundary is cut at exactly one of the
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
- The surviving pairs can also use only the closing endpoints of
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
- At shifted width \(L\), each of a split triangle’s two comparisons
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
- For each surviving directed triangle, distinguish its closing row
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
- For an ordered row pair, consider surviving triangles whose closing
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
- With unique intersections, each ordered pair with a surviving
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
- The repair can also wait until the shifted cuts are chosen. After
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
- For each surviving split triangle, erasing either endpoint of its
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
- The earlier or later side of a closing row can depend on that row’s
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
- After fixing a possible closing phase, choose a side separately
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
- For each possible closing row and phase, take a set of labels meeting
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
- A split triangle used by a six-step repeat must extend forward from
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
- The initial mask can erase the extension vertices while leaving all six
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
- The closest surviving forward and backward extensions suffice to test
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
- At each closing phase, choose an endpoint separately for each triangle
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
- For a chosen row pair \((i,j)\), each assigned triangle has a comparison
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
- Fix phases on a closing row and a supporting row shared by the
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
- Use the rounded exact activation count for each pair in the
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
- Count the union of all eligible triangle events assigned to a contact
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
- Fix one original-rank cut on a closing row and take any family of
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
- At a single original closing contact, assume simple original rows,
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
- The fraction of phase assignments that activate a masked contact
  is one minus the product of the individual pairs' avoidance fractions.
  Each factor uses the exact count for its shared supporting row,
  divided by the number of assignments at the fixed closing phase.
  Inactive pairs contribute a factor of one. This formula uses
  simplicity, unique pairwise intersections, and full exclusion through
  three to separate the supports of different pairs.
  [Grouped fractions](OnlineReachabilityPreservers/FullSevenContactProduct.lean#L39)
  · [Exact pair product](OnlineReachabilityPreservers/FullSevenContactProduct.lean#L215)
  · [Apply to masked patterns](OnlineReachabilityPreservers/FullSevenContactProduct.lean#L259).
- For simple original rows with unique pairwise intersections and full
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
- At each closing-row phase, keep only surviving triangles with both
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
- At cutoff \(k\), join two vertex labels when a simple incidence
  cycle of length at most \(2k\) contains both. Group each simple row by
  the resulting components, retaining the relative order inside
  each component. Every candidate bridge through the cutoff lies
  inside one component, so both modes of bridge exclusion are
  preserved at their selected cutoff. Each regrouped row is a
  permutation of the original, preserving all incidence counts.
  [Preserve bridge exclusion](OnlineReachabilityPreservers/IncidenceCycleStableReorder.lean#L31)
  · [Preserve every row's incidence list up to permutation](OnlineReachabilityPreservers/IncidenceCycleStableReorder.lean#L114)
  · [Canonical short-cycle grouping](OnlineReachabilityPreservers/IncidenceCycleStableReorder.lean#L174).
- Assign each vertex to an owner and record which rows meet each owner.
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
- A rectangular high-girth support can group several copies of a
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
- Layering the 37-petal example gives a dense, distinct half-five-free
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
- The same dense input has an explicit cleaning. Retain each owner's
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
- A separate dense, distinct example rules out every shift of the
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
- For cleaning at the original averages in full mode, ordinary degree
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
- For full bridges the row charge can also be measured after ordinary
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
- For full bridges, perform degree copying first. It preserves the
  input cutoff without a cycle-pair test. Test only the overlong rows
  in the resulting incidence graph. Simple full-free input through
  cutoff \(k\), with \(M\) at least both positive budgets, then gives
  both budgets, the four original caps, and at least \(M/16\).
  A test at the overlong original rows also suffices. The literal
  versions use distinct nonempty paths and \(k\ge2\).
  [Copied width splits](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L967)
  · [Indexed copied-row test](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1009)
  · [Literal copied-row test](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1027)
  · [Indexed original-row test](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1048)
  · [Literal original-row test](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1065).
- For caps at the witness's own averages, the cycle-pair test applies
  to original rows of length above sixteen and, in half mode, original
  vertices of degree above sixteen. For simple input excluding the
  selected bridges, with mass at least both positive budgets, the
  witness keeps the cutoff and both budgets. The indexed version
  retains at least \(M/392\). The literal version takes and gives
  distinct nonempty paths for \(k\ge2\) and retains \(M/7056\).
  [Dense rectangle rule](OnlineReachabilityPreservers/LocalAverageCleaning.lean#L315)
  · [Indexed output caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1085)
  · [Literal output caps](OnlineReachabilityPreservers/IncidenceGirthCleaning.lean#L1145).
- Delete each copied row label from the incidence graph in turn and
  group its neighbors by connected component in the remaining graph.
  If each group fits the original path width, pack whole groups into
  subpaths of that width. With admissible degree copies and mass at least
  both positive budgets, this preserves the chosen bridge cutoff and
  gives both budgets and all four starting-average caps. Retention is
  at least \(M/4\) indexed or \(M/8\) for the literal version at \(k\ge2\).
  The literal theorem also assumes exclusion in the original distinct
  nonempty simple family.
  Full bridge exclusion makes degree copying admissible automatically.
  A bound on the component sizes before copying also suffices.
  [Component projection](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L113)
  · [Whole-group packing](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L253)
  · [Indexed witness](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L310)
  · [Original component sizes in full mode](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L342)
  · [Literal witness](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L363).
- At starting budgets \(n=p=9\), a ten-incidence family excludes all
  full bridges. Its overlong six-vertex row has two edge-disjoint
  four-cycles in the degree-copied incidence graph. The actual
  width-four consecutive split creates a full four-bridge. Packing the
  two reverse-pair groups together and the two other vertices in a
  separate piece preserves either exclusion at every cutoff. The component
  bound also gives both original budgets and all four starting-average
  caps with at least \(M/4\) at every full cutoff.
  [Original exclusion](OnlineReachabilityPreservers/IncidenceComponentAudit.lean#L107)
  · [Consecutive split](OnlineReachabilityPreservers/IncidenceComponentAudit.lean#L159)
  · [Cycles after degree copying](OnlineReachabilityPreservers/IncidenceComponentAudit.lean#L189)
  · [Grouped exclusion](OnlineReachabilityPreservers/IncidenceComponentAudit.lean#L114)
  · [Frozen witness](OnlineReachabilityPreservers/IncidenceComponentAudit.lean#L223).
- The same component rule can split both kinds of labels. For simple
  admissible input with mass at least both positive budgets, check
  each vertex's incident-row groups against the original degree width
  and each row's neighbor groups against the original length width.
  Both checks use the original graph. The constructed degree copies
  preserve the input cutoff, including in half mode. The indexed
  witness meets all four starting-average caps and both budgets with
  at least \(M/4\). The literal form takes and gives distinct nonempty
  simple paths at cutoff at least two and retains at least \(M/8\).
  [Grouped vertex copies](OnlineReachabilityPreservers/IncidenceDegreeComponentCleaning.lean#L43)
  · [Indexed witness](OnlineReachabilityPreservers/IncidenceDegreeComponentCleaning.lean#L225)
  · [Literal witness](OnlineReachabilityPreservers/IncidenceDegreeComponentCleaning.lean#L243).
- The example where standard degree copying creates a half-six bridge
  has all deleted-label neighbor groups of size at most two. At the
  original degree width four, grouped copies preserve all incidence
  mass and admissibility at any chosen half cutoff. The indexed frozen
  cleaner also uses the original path width eight and keeps both budgets
  and all four starting-average caps with retention at least \(M/4\).
  [Group-size certificate](OnlineReachabilityPreservers/IncidenceDegreeComponentAudit.lean#L59)
  · [Grouped degree copies](OnlineReachabilityPreservers/IncidenceDegreeComponentAudit.lean#L82)
  · [Frozen half witness](OnlineReachabilityPreservers/IncidenceDegreeComponentAudit.lean#L95).
- The component tests can use a restriction that keeps at least two
  thirds of the incidence mass. Test the restricted groups at the
  original widths. For admissible simple input with mass at least both
  positive budgets, this gives a witness at the selected cutoff with
  the original budgets, all four starting-average caps, and retention
  at least \(M/18\). The literal version takes and gives distinct
  nonempty simple paths at cutoff at least two.
  [Fixed-mass grouping](OnlineReachabilityPreservers/IncidenceDegreeComponentCleaning.lean#L176)
  · [Indexed restriction](OnlineReachabilityPreservers/IncidenceComponentRestriction.lean#L13)
  · [Literal restriction](OnlineReachabilityPreservers/IncidenceComponentRestriction.lean#L39).
- The finite-cutoff projection can test shorter connections. For
  exclusion through size \(k\), keep two incidences of a split label
  together if their original neighbors are joined by a walk of at most
  \(k-2\) edges in the graph with the label deleted. A projection with
  this property that preserves incidences and comparisons preserves the cutoff.
  Half mode also uses the parent arrival order.
  [First-return bound](OnlineReachabilityPreservers/IncidenceComponentCleaning.lean#L29)
  · [Half-length connection](OnlineReachabilityPreservers/ShortIncidenceProjection.lean#L13)
  · [Cutoff-preserving projection](OnlineReachabilityPreservers/ShortIncidenceProjection.lean#L56).
- Pack a copied row's neighbors by connected groups of these short
  links. Each group must fit the original path width. With simple input
  of mass at least both positive budgets and admissible degree copies,
  this gives both budgets and all four starting-average caps through
  the original cutoff. Retention is at least \(M/4\) indexed or \(M/8\)
  literal. The literal test also uses original admissibility and takes
  and gives distinct nonempty simple rows at cutoff at least two.
  For full exclusion the group sizes can be checked before degree copying.
  [Short-link groups](OnlineReachabilityPreservers/ShortIncidenceRowPacking.lean#L36)
  · [Packing](OnlineReachabilityPreservers/ShortIncidenceRowPacking.lean#L109)
  · [Indexed witness](OnlineReachabilityPreservers/ShortIncidenceRowPacking.lean#L166)
  · [Original groups in full mode](OnlineReachabilityPreservers/ShortIncidenceRowPacking.lean#L198)
  · [Literal witness](OnlineReachabilityPreservers/ShortIncidenceRowPacking.lean#L220).
- The same radius-\(k-2\) grouping can construct the degree copies.
  Check both group-size bounds on the original incidence graph, using
  the original degree and path widths. For simple admissible input with
  mass at least both positive budgets, this gives both budgets and all
  four starting-average caps through the selected cutoff in either mode.
  Retention is at least \(M/4\) indexed or \(M/8\) with distinct nonempty
  simple input and output at cutoff at least two.
  [Grouped degree copies](OnlineReachabilityPreservers/ShortIncidenceDegreePacking.lean#L21)
  · [Indexed witness](OnlineReachabilityPreservers/ShortIncidenceDegreePacking.lean#L139)
  · [Literal witness](OnlineReachabilityPreservers/ShortIncidenceDegreePacking.lean#L157).
- The component tests can be evaluated from the input lists. Enumerate
  both directions of each incidence and remove arcs touching the deleted
  label. The finite searches compute the exact groups for both the
  bounded-link and whole-component criteria.
  [Search and walk equivalence](OnlineReachabilityPreservers/IncidenceConnectionSearch.lean#L60)
  · [Short-link groups](OnlineReachabilityPreservers/IncidenceConnectionSearch.lean#L117)
  · [Whole components](OnlineReachabilityPreservers/IncidenceConnectionSearch.lean#L129).
- In the nine-vertex, eighteen-row example, the long row has a whole
  deletion group of size six at original path width four. Each
  radius-two group has size at most three. The original rows exclude
  full bridges through four, and both bounded tests fit at the
  original widths. The indexed frozen witness retains at least \(M/4\)
  with both budgets and all four starting-average caps.
  [Whole group](OnlineReachabilityPreservers/ShortIncidenceRowAudit.lean#L50)
  · [Short groups](OnlineReachabilityPreservers/ShortIncidenceRowAudit.lean#L61)
  · [Frozen witness](OnlineReachabilityPreservers/ShortIncidenceRowAudit.lean#L88).
- At half cutoff six with full-three exclusion and arbitrary
  intersections, fix lower coefficients \(a,b\in[0,1/4]\) with
  \(a+b\le7/15\). A witness meets these lower caps, both original upper
  caps and both budgets, and retains at least \(M/930\). If opposite
  pruning retains at least \(13M/24\), both lower coefficients can be
  \(1/4\), with retention \(M/288\).
  [Indexed lower fractions](OnlineReachabilityPreservers/HalfSixStartingLowerCaps.lean#L30)
  · [Literal lower fractions](OnlineReachabilityPreservers/HalfSixStartingLowerCaps.lean#L49)
  · [Indexed exact caps](OnlineReachabilityPreservers/HalfSixStartingLowerCaps.lean#L71)
  · [Literal exact caps](OnlineReachabilityPreservers/HalfSixStartingLowerCaps.lean#L98).
- A simple, distinct, nonempty half family at cutoff \(k\ge2\) and with
  \(n\le M\le8\max(n,p)\) has one literal witness excluding full bridges
  at every size. It has mass between \(M/8\) and \(M\), within both budgets
  and all four starting-average caps. This applies at the feasible exact
  half maximum when \(\min(n,p)\le8\), \(n(n-1)\le28p\), or both
  \(k\ge3\) and \(p(p-1)\le40n\).
  [Low-mass literal witness](OnlineReachabilityPreservers/LiteralFrozenFullLowMass.lean#L13)
  · [Unbalanced literal maximum](OnlineReachabilityPreservers/LiteralFrozenFullLowMass.lean#L51).
- At a full cutoff covering the smaller budget, the unrestricted indexed
  maximum has a witness that excludes full bridges at every size, retains
  at least \(M/523\), and meets both original budgets and all four
  output-average caps. For simple input excluding full bridges through a
  cutoff of at least three, with mass at least both positive budgets, the
  same conclusion at that cutoff holds when every input precedence
  component excludes full bridges at every size.
  [Output-average cleaning of full components](OnlineReachabilityPreservers/IncreasingFullAverageCleaning.lean).
- In the literal model, the same full-component condition gives a
  distinct nonempty witness retaining at least \(M/9414\), with both
  budgets and all four output-average caps. A full cutoff covering the
  smaller budget gives an all-size witness at the feasible literal
  maximum.
  [Literal output-average cleaning at full cutoffs](OnlineReachabilityPreservers/OutputAverageDistinctCleaning.lean).
- If paths longer than the original upper length cap carry at least two
  thirds of the incidence mass (M), pruning that subfamily and trimming
  its vertex blocks retain at least (M/216). The witness meets both
  original budgets and all four frozen caps through half cutoff four or
  full cutoff six. [Cleaning the overlong subfamily](OnlineReachabilityPreservers/FrozenOverlongPaths.lean#L191).
- If such rows carry at most seven fifteenths of the mass, keeping the
  length-capped subfamily yields the original budgets and frozen caps
  with mass at least (M/104). The theorem preserves full exclusion at
  any cutoff and half exclusion through size four.
  [Cleaning the length-capped subfamily](OnlineReachabilityPreservers/FrozenLengthCappedPaths.lean#L154).
- The same bound holds if clipping every row at the cap deletes at most
  (7M/15) incidences. Combining clipping with the sharper charge for
  overlong rows yields a witness of mass at least (M/2000) when those rows
  carry at least (7M/12), through half cutoff four or full cutoff six.
  [Clipping and the overlong case](OnlineReachabilityPreservers/FrozenLengthCappedPaths.lean#L232).
- At half cutoff five, [the two width splits](OnlineReachabilityPreservers/HalfFiveProjection.lean)
  preserve exclusion when each pair of paths shares at most one vertex. The
  resulting cleaning witness retains at least \(M/16\). For arbitrary
  intersections, [the degree repair](OnlineReachabilityPreservers/HalfFiveCleaning.lean)
  gives \(M/5000\) when the total path-length excess above
  \(\lfloor4M/p\rfloor\) is at most \(7M/50\). Both conclusions require
  positive budgets and input mass \(M\) at least both budgets. Both witnesses
  keep the original budgets and all four original-average caps.
- Two more half-five cases use only the overlong paths. At least \(2M/3\)
  incidences on those paths give a witness of mass at least \(M/216\).
  At least \(7M/12\) suffices for retention \(M/2000\) when the total
  length excess is at least \(7M/15\).
  [Pruning and peeling the overlong paths](OnlineReachabilityPreservers/FrozenOverlongPaths.lean#L274).
- At half cutoff five, a witness retains at least \(M/640\) within both
  budgets and all four starting-average caps if at least \(57M/320\)
  incidences belong to both an overlength row and an overdegree vertex.
  A general version charges only for the row and vertex supports of the
  chosen rectangle.
  [Rectangle charge](OnlineReachabilityPreservers/HalfFiveDenseRectangle.lean#L42)
  · [Overfull support intersection](OnlineReachabilityPreservers/HalfFiveDenseRectangle.lean#L213).
- Fix lower coefficients \(a,b\in[0,1/4]\) with \(a+b\le7/15\).
  For every simple half-five input of mass \(M\) at least both positive
  budgets, a witness retains at least \(M/930\) within both budgets. It
  satisfies the two factor-four starting-average upper caps and the
  lower caps \(aM/n\) and \(bM/p\).
  This allows two coefficients \(7/30\), or \(1/4\) and \(13/60\).
  Both indexed and literal versions hold. The unrestricted exact lower
  coefficients \(a=b=1/4\) remain open at half cutoff five.
  [Indexed witness](OnlineReachabilityPreservers/HalfFiveStartingLowerCaps.lean#L30)
  · [Literal witness](OnlineReachabilityPreservers/HalfFiveStartingLowerCaps.lean#L49).
- Integer degrees and lengths recover all four exact starting caps for
  simple half-five input with the same positive budgets and mass assumptions
  whenever
  \(15[n\lfloor(M-1)/(4n)\rfloor+p\lfloor(M-1)/(4p)\rfloor]<7M\).
  This includes equal starting averages of 16. The indexed and literal
  witnesses retain at least \(M/930\) within both budgets.
  [Indexed exact caps](OnlineReachabilityPreservers/HalfFiveRoundedLowerCaps.lean#L85)
  · [Literal exact caps](OnlineReachabilityPreservers/HalfFiveRoundedLowerCaps.lean#L104).

- For each unordered row pair, count every unordered pair of common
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
  [Component path](OnlineReachabilityPreservers/DegreeTwoBlockOrder.lean#L70)
  · [Block cuts](OnlineReachabilityPreservers/DegreeTwoBlockOrder.lean#L159).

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
- At half cutoff five, simple nonempty input of mean row length at
  most sixteen gives a witness of mass at least \(M/288\) with both
  original budgets and all four original-average caps. The starting
  budgets are positive and \(M\ge n\). Distinct nonempty input gives a
  distinct nonempty witness.
  [Indexed witness](OnlineReachabilityPreservers/FrozenHalfFiveMeanLength.lean#L151)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/FrozenHalfFiveMeanLength.lean#L164).
- Counting nonempty rows separately from the full row budget gives
  another original-average half-five criterion. It allows empty row
  labels in indexed input. For distinct nonempty input, it covers mean
  row lengths from seventeen through twenty, both original budgets,
  all four original caps and retention \(M/288\).
  [Indexed charge test](OnlineReachabilityPreservers/FrozenHalfFiveMeanLength.lean#L181)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/FrozenHalfFiveMeanLength.lean#L195).
- When the original-width splits preserve the half cutoff after
  opposite pruning, a crop score above the integer lower-cap charges
  yields retention \(M/8\) by repeating a surviving block on disjoint
  labels. At half cutoff five this gives a quadratic test for simple
  nonempty input with positive budgets and \(M\ge n\). The simpler
  linear test within each interval of constant integer length charge
  covers mean row lengths \([82/5,20]\) and \([21,24]\) for distinct
  nonempty input, with both original budgets and all four original caps.
  [Positive crop margin](OnlineReachabilityPreservers/HalfFivePositiveCrop.lean#L13)
  · [Half-five quadratic test](OnlineReachabilityPreservers/HalfFivePositiveCrop.lean#L73)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfFivePositiveCrop.lean#L125).
- Rounding the pruning bound at each vertex also gives a half-five
  witness if at least \(3M/40\) vertices have odd original degree.
  The witness retains at least \(M/8\) with both original budgets
  and all four original bounds. With positive indexed budgets at
  most \(M\), a second test uses the exact integer peeling charges,
  the number of nonempty input rows, and the number of vertices
  whose original degree plus pruned start count is odd.
  [Pruning with vertex parity](OnlineReachabilityPreservers/HalfFivePruningParity.lean#L38)
  · [Exact half-five charge test](OnlineReachabilityPreservers/HalfFivePruningParity.lean#L173)
  · [Distinct nonempty odd-degree witness](OnlineReachabilityPreservers/HalfFivePruningParity.lean#L189).
- With half exclusion through at least size three, later reverse
  partners are unique. Follow them to their terminal rows and round
  separately in each group at a vertex. The sum of odd counts is at
  least the vertex parity count. At half cutoff five, simple input
  with positive budgets at most \(M\) that passes the strict integer
  charge test has a witness with both original budgets, all four
  original caps, and at least \(M/8\) incidences.
  [Pruning within partner groups](OnlineReachabilityPreservers/OppositePruningComponents.lean#L156)
  · [Indexed charge test](OnlineReachabilityPreservers/OppositePruningComponents.lean#L227)
  · [Distinct nonempty charge test](OnlineReachabilityPreservers/OppositePruningComponents.lean#L244).
- For simple input with half exclusion through at least size three,
  a vertex cover of reverse-partner comparisons at each vertex bounds
  the number of pruned incidences. At half cutoff five, input with
  positive budgets at most \(M\) gets the \(M/8\) guarantee
  and all four original caps if the cover bound passes the strict
  integer charge test.
  [Cover and matching equality](OnlineReachabilityPreservers/OppositePruningMatching.lean#L79)
  · [Indexed cover test](OnlineReachabilityPreservers/OppositePruningMatching.lean#L117)
  · [Distinct nonempty cover test](OnlineReachabilityPreservers/OppositePruningMatching.lean#L137).
- For each fixed finite cutoff, sufficiently large original budgets
  and both original averages at most 128 give a full-bridge-free
  witness through that cutoff. The distinct nonempty simple input
  excludes half-bridges through two and has mass \(M\ge n\). The witness
  has distinct nonempty simple rows, both original budgets, all four
  original-average caps and at least \(M/8\) incidences.
  [Regular finite family](OnlineReachabilityPreservers/RegularBridgeFreePaths.lean#L147)
  · [Bounded-average witness](OnlineReachabilityPreservers/RepeatedRegularPaths.lean#L219).
- At a prescribed finite cutoff, there is also a full-bridge-free
  family with any prescribed common vertex degree and any common row
  length at least two. The vertex and row counts are respectively
  the row length and the degree times one positive integer.
  [Prescribed degree and length](OnlineReachabilityPreservers/BiregularBridgeFreePaths.lean#L141).
- For any fixed bound on the two original averages, the same
  original-budget conclusion holds once both budgets are sufficiently
  large for the bound and the cutoff. In the dense case, choose the
  common vertex degree and row length separately and repeat the
  resulting block. The witness meets all four original caps and
  retains at least \(M/8\).
  [Block packing](OnlineReachabilityPreservers/RepeatedRegularPaths.lean#L131)
  · [Arbitrary fixed average bound](OnlineReachabilityPreservers/BoundedMeansFullCleaning.lean#L40).
- The two original averages can also grow with the budgets. For
  positive budgets \(n,p\), target mass \(M\) and cutoff \(k\ge2\), let
  \(D=\max(\lfloor M/n\rfloor,\lfloor M/p\rfloor)\). When
  \(M\ge8\max(n,p)\) and \(8(D+1)^{2k-1}\le\max(n,p)\), these
  parameters alone give a full-free witness of mass at least \(M/4\)
  within both budgets and all four original-average caps.
  [Degree-capped construction](OnlineReachabilityPreservers/HighGirthDegreePacking.lean#L230)
  · [Original caps](OnlineReachabilityPreservers/HighGirthOriginalCaps.lean#L74).
- Counting the two degree limits separately widens this range. Set
  \(d=\lfloor M/n\rfloor\), \(w=\lfloor M/p\rfloor\) and
  \(B=(dw+1)^{k-1}\). With \(M\ge8\max(n,p)\), either
  \(8wB\le n\) or \(8dB\le p\) suffices for the same \(M/4\)
  guarantee and all four original-average caps. The initial step
  uses the degree on its starting side. Each subsequent pair of
  steps uses one degree from each side.
  [Alternating walk bound](OnlineReachabilityPreservers/HighGirthAlternatingWalks.lean#L67)
  · [Original caps with separate degree limits](OnlineReachabilityPreservers/HighGirthOriginalCaps.lean#L93).
- Prime moment rows give a separate original-average cleaning
  condition. For positive budgets and \(M\ge8\max(n,p)\), take
  \(d=\lceil M/(4n)\rceil\), \(w=\lceil M/(4p)\rceil\) and
  \(B=(2\max(d,w))^{\min(k,w)-1}\). If \(wB\le n\) and \(dB\le p\)
  at cutoff \(k\ge2\), disjoint copies give distinct nonempty
  full-bridge-free rows with both budgets, all four starting caps
  and mass from \(M/8\) to \(M\). The base block has row length \(w\)
  and vertex degree \(d\), which disjoint copies preserve.
  For \(k\ge w\), one witness works at every cutoff, since a bridge needs
  strictly increasing distinct layers.
  [Prime moment rows with separate widths](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L557)
  · [Original caps for a specified prime](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L82)
  · [Explicit condition independent of the prime](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L118)
  · [Witness for every cutoff](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L132).
- The same condition needs only \(B=(2\max(d,w))^{\min(k,w,d)-1}\)
  when the number of slopes is counted as well. Grouping the moment
  equations by slope gives at most \(d\) coefficients. The finite-cutoff
  theorem retains the \(M/8\) guarantee, both budgets and all four
  starting caps. Taking the exponent \(\min(w,d)-1\) gives one witness
  that excludes every full bridge.
  [Bound the number of slopes](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L541)
  · [Finite-cutoff witness](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L155)
  · [Witness for every cutoff](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L171).
- Composite moduli also work if each positive slope difference is
  coprime to the modulus. For \(D=\max(d,w)\) and \(f=(d-1)!\),
  the two budget tests can use
  \(Q=\min(2D,1+f\lceil(D-1)/f\rceil)\) in place of \(2D\).
  This retains the same density hypotheses, original caps and
  \(M/8\) guarantee. For \(n=729\), \(p=243\), and \(M=8748\),
  the modulus nine fits both budgets exactly and gives a witness
  excluding every full bridge.
  [Residue-ring construction](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L507)
  · [Choose the modulus](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L243)
  · [Finite-cutoff witness](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L270)
  · [Witness for every cutoff](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L288).

- Over a field of order \(q=b^e\), each basis coordinate supports
  \(b-1\) forward layer increments. With \(b\) prime and \(e\ge1\),
  the same mass guarantee and original caps follow from \(d\le q\),
  \(w\le e(b-1)+1\), \(wq^{r-1}\le n\), and \(dq^{r-1}\le p\).
  Use rank \(r=\min(k,w,d)\) through cutoff \(k\), or \(r=\min(w,d)\)
  for all sizes. The four-element field fits both budgets exactly at
  \((n,p,M)=(48,64,768)\), with mass \(192\).
  [Prime-power field rows](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L625)
  · [Finite cutoff](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L336)
  · [All-size exclusion](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L355).
  The bound \(e(b-1)+1\) is sharp for the layer-separation condition.
  [Exact layer capacity](OnlineReachabilityPreservers/MomentLayerCapacity.lean#L123).
  Above that width, a complete indexed moment block with two distinct
  slopes contains a full bridge at every rank of at least two. When the
  rank is at least \(\min(w,d)\), this is the exact all-size threshold for
  the indexed block with \(w\) layers and \(d\ge2\) distinct slopes.
  [Bridge above capacity](OnlineReachabilityPreservers/MomentLayerCapacity.lean#L132)
  · [Exact threshold](OnlineReachabilityPreservers/MomentLayerCapacity.lean#L151).
  For exclusion through five, consecutive arcs of a bridge use
  different slopes. The cubic encoding \(x\mapsto(x,x^3)\) in
  characteristic two gives \(2^e\) layers over the field of order
  \(2^{2e}\). It gives both budgets, all four original caps and at
  least \(M/8\) when the two block dimensions fit.
  [Binary cubic moment block](OnlineReachabilityPreservers/BinaryCubicMomentRows.lean#L12)
  · [Frozen-cap witness](OnlineReachabilityPreservers/BinaryCubicMomentRows.lean#L28).

- Using the first \(s\) odd powers gives the same original-cap
  conclusion through any \(2\le k\le2s+1\), with \(2^e\) possible layers
  and \(2^{se}\) possible slopes. The two budget tests use the
  moment rank \(\min(k,w,d)\).
  [Odd-power moment block](OnlineReachabilityPreservers/BinaryOddMomentRows.lean#L79)
  · [Frozen caps](OnlineReachabilityPreservers/BinaryOddMomentRows.lean#L124).

  For complete blocks with at least two injectively indexed slopes,
  unit differences for every pair and sufficient moment rank, this
  finite layer test is an equivalence.
  In characteristic two it excludes zero sums on nonempty even
  sets of layer indices of size at most \(k\). When \(2s\le k\),
  the sums of the \(s\)-subsets are distinct, so \(\binom{w}{s}\le q\).
  [Finite equivalence](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L883)
  · [Even sets and packing](OnlineReachabilityPreservers/BinaryMomentLayerCapacity.lean).

- For positive even \(e\), the field of order \(2^e\) supports exactly
  \(e+2\) layers through cutoff \(e+1\), using zero, a basis over the
  two-element field and its sum. This is the sharp width for complete
  indexed blocks with at least two distinct slopes and sufficient rank.
  At cutoff seven, the 64-element field supports eight layers.
  With positive budgets, \(M\ge8\max(n,p)\), and both rounded
  lower widths and block dimensions fitting, the frozen witness
  meets the original caps and retains at least \(M/8\).
  [Sharp width](OnlineReachabilityPreservers/BinaryParityMomentRows.lean#L211)
  · [Frozen caps](OnlineReachabilityPreservers/BinaryParityMomentRows.lean#L275).

- For \(w\ge2\) layers, \(d\ge1\) slopes and prime \(q>wd^2\),
  the first two slope coordinates give an all-size full-free
  regular block on \(wq^2\) vertices and \(dq^2\) rows. Its slope
  variance along a bridge would be zero. With positive budgets
  and \(M\ge8\max(n,p)\), take \(w,d\) to be the original
  rounded lower widths. The tests \(wq^2\le n\) and \(dq^2\le p\)
  give all four starting caps and mass at least \(M/8\).
  [Regular block](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L1026)
  · [Polynomial fit test](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L410).
  One residue coordinate suffices using the encoding \(s+(wd+1)s^2\)
  and the explicit modulus \(q=1+w(d+(wd+1)d^2)\). With the same
  mass and rounded-width assumptions, \(wq\le n\) and \(dq\le p\)
  suffice for the four caps, both budgets, and all-size exclusion
  at mass at least \(M/8\).
  [One-coordinate regular block](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L1211)
  · [Exact original caps at the packed modulus](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L435).
  With positive budgets and \(M\ge8\max(n,p)\), the condition
  \(M^6\le128n^4p^3\) implies both fit tests.
  [Explicit density condition](OnlineReachabilityPreservers/PrimeMomentFrozenCleaning.lean#L489).
  A second one-coordinate construction chooses slopes on a sphere in
  an integer digit box. For \(w\ge2\) layers, \(d\) slopes, digit alphabet
  size \(a\), and dimension \(h\), it uses
  \(q=((w-1)(a-1)+1)^h\) when \(d(h(a-1)^2+1)\le a^h\).
  For positive budgets and \(M\ge8\max(n,p)\), take the two rounded
  original lower widths. The tests \(wq\le n\) and \(dq\le p\) give
  an all-size full witness with the original caps and at least \(M/8\) mass.
  [Digit-sphere block](OnlineReachabilityPreservers/BehrendSlopeRows.lean#L100)
  · [Original-average witness](OnlineReachabilityPreservers/BehrendSlopeRows.lean#L151).
  For fixed rounded width and any positive integer \(r\), a power-of-two
  alphabet gives a sufficient modulus on the scale \(d^{1+2/r}\).
  With mean length at most \(4W\), a single condition of the form
  \(C_{W,r}p^{r+2}\le n^{2r+2}\) suffices for the same witness.
  [Explicit power tests](OnlineReachabilityPreservers/BehrendSlopeRows.lean#L238)
  · [Bounded-mean budget condition](OnlineReachabilityPreservers/BehrendSlopeRows.lean#L266).


- For simple paths already excluding the chosen half or full bridges through
  any cutoff, refining the two incidence projections gives an indexed
  output-average witness with both original budgets
  and factor-256 degree and length bounds. It keeps at least
  \(M/[8(1+\lfloor\log_2 M\rfloor)^2]\) for positive mass \(M\).
  The distinct nonempty version gives the same four bounds with a
  denominator of \(9216(1+\lfloor\log_2 M\rfloor)^2\) when the cutoff
  is at least two, the budgets are positive and \(M\ge n\).
  [Indexed witness](OnlineReachabilityPreservers/UniformSubfamilyCleaning.lean#L260)
  · [Distinct witness](OnlineReachabilityPreservers/UniformSubfamilyCleaning.lean#L420).
  For a density-maximizing incidence rectangle with both means at least
  100, clipping and a second finite maximization give factor-\(15/4\)
  output-average bounds and retain at least \(67/125\) of the selected
  rectangle's mass.
  [Clipping](OnlineReachabilityPreservers/DensityRectangleCleaning.lean#L226)
  · [Relative caps in one rectangle](OnlineReachabilityPreservers/DensityRectangleCleaning.lean#L436).
  For an incidence set with both means at least 25,600 and both weak
  upper caps at factor 64, combining disjoint rectangles gives factor-four
  caps and retains at least a \(2^{-33}\) fraction. The weak projection
  refinement yields the same caps with logarithmic-square loss or an
  explicit upper bound on one input mean.
  [Pooling](OnlineReachabilityPreservers/DensityRectanglePacking.lean#L360)
  · [Incidence alternatives](OnlineReachabilityPreservers/DensityRectanglePacking.lean#L518).
  The path witnesses give factor-four bounds on both output averages
  through any cutoff in the indexed convention, with mass at least
  \(M/[102400(1+\lfloor\log_2 M\rfloor)^2]\) for positive \(M\).
  Weak refinement bounds every row and vertex fiber by 64 times its
  corresponding mean. If both refined means reach 25,600, repeating
  one extracted block gives the same bounds with coefficient 4,096.
  For distinct nonempty paths and a cutoff of at least two, the general
  coefficient is \(18\cdot102400\). Both results keep the original budgets
  and apply when the input maximizes mass in its own exclusion mode.
  [One weakly capped region](OnlineReachabilityPreservers/DensityRectanglePathCleaning.lean#L127)
  · [Indexed witness](OnlineReachabilityPreservers/DensityRectanglePathCleaning.lean#L220)
  · [Distinct witness](OnlineReachabilityPreservers/DensityRectanglePathCleaning.lean#L310).
  A factor-four block whose two means are at least \(1/C\) of the
  target means gives a witness retaining at least \(M/(2C)\) by
  disjoint copies, provided the block fits both budgets and has
  positive mass at most \(M\). A finite collection of factor-four
  blocks admissible at the same cutoff and in the same mode, with
  summed support sizes within both budgets and total mass in
  \([M/C,M]\), supplies such a block with mean factor
  \(4C\) and gives retention \(M/(8C)\). The copies preserve the
  original exclusion cutoff and preserve distinctness and nonemptiness
  when the input blocks have those properties.
  [Disjoint copies](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L84)
  · [Single fitting block](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L135)
  · [Criterion for a collection of blocks](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L207).
  At the original averages, any fitting block with positive mass at
  most \(M\) and all four bounds gives at least \(M/8\) by disjoint
  repetition. An indexed maximum supplies the mass ceiling for each
  fitting simple block admissible under the same exclusion mode and
  cutoff. The copies preserve that mode and cutoff.
  [Original-average repetition](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L243)
  · [Reduction at an indexed maximum](OnlineReachabilityPreservers/CompatibleOutputPathCopies.lean#L286).
  For positive reference budgets at most \(M\), start with a simple
  admissible family of mass at most \(M\) that meets the two original
  upper caps. Only the selected rectangle and the witness need to fit
  the budgets. A rectangle with vertex set \(A\) and row set \(B\) suffices
  when its mass strictly exceeds \(M|A|/(4n)+M|B|/(4p)\).
  Peeling and repetition give at least \(M/8\) within both budgets at
  the original caps and cutoff. The output is distinct and nonempty
  when \(M>4p\) and the cutoff is at least two.
  The rounded test charges \(\lfloor(M-1)/(4n)\rfloor\) per vertex and
  \(\lfloor(M-1)/(4p)\rfloor\) per row. For an indexed input on the given
  \(n\) vertex labels and \(p\) row labels, clipping by length and then
  by degree gives the same retention when the clipping loss plus the
  rounded peeling charge on all those labels is less than the input
  mass. This charge counts unused labels too. At cutoff three or higher,
  pair counting gives a sufficient test using just the two budgets and
  input mass, with the degree loss estimated after shortening the rows.
  [Real-valued peeling margin](OnlineReachabilityPreservers/FrozenCappedRectanglePositiveMargin.lean#L67)
  · [Rounded peeling margin](OnlineReachabilityPreservers/FrozenCappedRectanglePositiveMargin.lean#L16)
  · [Distinct output](OnlineReachabilityPreservers/FrozenCappedRectanglePositiveMargin.lean#L85)
  · [Clip lengths and degrees](OnlineReachabilityPreservers/FrozenCappedRectanglePositiveMargin.lean#L138)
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
  There exist distinct nonempty full-free inputs of arbitrarily large mass
  \(M\) for which selecting a subsequence of each row keeps at most
  \(2704c^2 M/(1+\lfloor\log_2 M\rfloor)^2\) under factor-\(c\)
  bounds for the two output averages. Empty subsequences discard rows.
  Both input vertex and row counts are at most \(M\).
  For the same inputs, a replacement made of disjoint regular blocks
  fits the original budgets and has exactly the original mass. It has
  distinct nonempty simple paths, excludes full bridges of every size,
  and meets all four factor-four bounds at both sets of averages.
  [Subsequence obstruction](OnlineReachabilityPreservers/FullBridgeSublistObstruction.lean#L680)
  · [Equal-mass replacement](OnlineReachabilityPreservers/FullBridgeSublistObstruction.lean#L421).

- At half cutoff five, or at half cutoff six with full-three
  exclusion, the integer charge can use the actual mass \(K\) after
  opposite pruning. Write \(C=n\lfloor(M-1)/(4n)\rfloor+
  p\lfloor(M-1)/(4p)\rfloor\). For \(r\ge8\), the test
  \(C+\lfloor(M-1)/r\rfloor<K-4K^2/(31M)\) gives retention
  \(M/r\), both original budgets and all four exact starting caps
  under either path convention. The coarser bound \(15C\le7M\)
  suffices at \(r=930\), including equality when both starting
  averages are 60.
  [Coarse charge](OnlineReachabilityPreservers/RoundedCropCaps.lean#L18)
  · [Indexed half-five](OnlineReachabilityPreservers/RoundedCropCaps.lean#L155)
  · [Literal half-five](OnlineReachabilityPreservers/RoundedCropCaps.lean#L171)
  · [Indexed half-six](OnlineReachabilityPreservers/RoundedCropCaps.lean#L190)
  · [Literal half-six](OnlineReachabilityPreservers/RoundedCropCaps.lean#L207).
- Half-five cleaning also keeps at least \(M/288\) if opposite-intersection
  pruning retains at least \(13M/24\). This holds when at least \(M/12\) paths
  are nonempty or there are at most \(11M/24\) opposite-neighbor links.
  [Pruning and trimming both supports](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L650).
- At the original path width, let \(E\) count distinct piece incidences
  where one comparison crosses its parent's cut and the reverse comparison
  lies within a piece of the other parent. Let \(U\) count the original
  degree excess above \(\lfloor4M/n\rfloor\).
  [Repairing the path cuts](OnlineReachabilityPreservers/HalfFivePathCleaning.lean)
  keeps \(M/5000\) at half cutoff five when \(20E\le3M\) or
  \(100U+50E\le43M\). The witness fits both original budgets and
  meets all four original-average caps.
- [One color deletion repairs both width splits](OnlineReachabilityPreservers/HalfFiveSharedWidthCleaning.lean)
  at half cutoff five. Take the union of the path-cut incidences and the
  incidences at vertices above the original degree width. If that union
  contains at most \(4M/5\) incidences, the witness keeps at least
  \(M/5000\) and satisfies both budgets and all four original caps.
  [Trimming the row pieces by their combined weight](OnlineReachabilityPreservers/HalfFiveWeightedWidthCleaning.lean)
  gives the same guarantees for a union of size at most \(22M/25\).
- On a selected set of fitting row pieces, one matching certifies the
  minimum number of occupied deletions that cover both path-cut conflicts
  and original reverse-partner edges at overfull vertices. Conflicts with
  a discarded row piece incur no additional charge. If the original-width
  row pieces retain at least \(13M/24\) after that deletion, the resulting
  half-five witness fits both budgets, meets all four original-average caps,
  and retains at least \(M/64\).
  [Exact matching certificate](OnlineReachabilityPreservers/HalfFiveSharedWidthMatching.lean#L60)
  · [Indexed witness](OnlineReachabilityPreservers/HalfFiveSharedWidthMatching.lean#L122)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfFiveSharedWidthMatching.lean#L200).
- Select the path pieces and fixed vertex copies within both original
  budgets before computing the matching. Only actual degree-crossing
  comparisons and the path-cut conflicts inside the selected incidences
  count toward the minimum deletion cost. The cleaning certificate charges
  peeling to the two selected support sizes and yields the stated retention
  with all four original-average caps.
  [Exact matching certificate](OnlineReachabilityPreservers/HalfFiveFittedWidthCuts.lean#L246)
  · [Indexed witness](OnlineReachabilityPreservers/HalfFiveFittedWidthCuts.lean#L447)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfFiveFittedWidthCuts.lean#L471).
- The matching charge can also require the other vertex of each reversal
  to have both of its incidences in the selected support. A degree crossing
  additionally requires that the two occurrences use the same fixed copy
  of that vertex. Every previous fitted-width certificate still applies.
  [Supported cover safety](OnlineReachabilityPreservers/HalfFiveSupportedWidthCuts.lean#L78)
  · [Certificate inclusion](OnlineReachabilityPreservers/HalfFiveSupportedWidthCuts.lean#L169)
  · [Indexed witness](OnlineReachabilityPreservers/HalfFiveSupportedWidthCuts.lean#L183)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfFiveSupportedWidthCuts.lean#L208).
- Each supported return witness can be broken by deleting any one of its four
  incidences. If there are \(K\) selected incidences and \(E\) four-cell
  constraints, a minimum hitting set of size \(S\) satisfies
  \(6S\le K+2E\) and \(15S\le3K+4E\). It is also bounded by the
  supported corner matching. The witness uses the same actual support
  charges and the four original-average caps.
  [Safety of four-incidence hitting](OnlineReachabilityPreservers/HalfFiveWidthReturnHitting.lean#L84)
  · [Minimum and both upper bounds](OnlineReachabilityPreservers/HalfFiveWidthReturnHitting.lean#L148)
  · [Indexed witness](OnlineReachabilityPreservers/HalfFiveWidthReturnHitting.lean#L204)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfFiveWidthReturnHitting.lean#L237).
- When the mass is at least \(8\max(n,p)\), trimming the original-width
  path pieces and then the degree copies keeps at least \(27M/31\)
  before repairing the crossings. If fitting path pieces retain \(29M/31\)
  and support at most \(7M/10\) four-cell constraints before the vertex
  crop, the repaired witness keeps \(M/100\) and meets both budgets and
  the original-average caps. The smaller-mass branch needs no return-count
  hypothesis.
  [Both supports fit](OnlineReachabilityPreservers/HalfFiveFittedDenseCrop.lean#L137)
  · [Indexed witness](OnlineReachabilityPreservers/HalfFiveFittedDenseCrop.lean#L185)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfFiveFittedDenseCrop.lean#L234).
- Oppositely traversed length-120 rows give 1,600 distinct supported
  returns at width 80 if three specified pieces are retained. For
  row-disjoint pairs, each pair missing those returns under this test
  can be charged to an omitted piece of mass at least 40. With \(m\)
  such pairs, mass \(440m\) and \(22m\) indexed rows, the fixed-cut
  return-count condition fails.
  [Four-cell family](OnlineReachabilityPreservers/HalfFiveReversePairWidthAudit.lean#L102)
  · [Counting across pairs](OnlineReachabilityPreservers/HalfFiveReversePairWidthAudit.lean#L284)
  · [Fixed-cut bound fails](OnlineReachabilityPreservers/HalfFiveReversePairWidthAudit.lean#L372).
- There are dense full-five-free inputs with \(n=2N\), \(p=22N\) and
  \(M=440N\) that fail the width-80 return-count condition. A mirrored
  split of the long opposite rows gives \(4N\) subpaths of length 60,
  keeps \(240N=6M/11\) incidences, and gives every vertex degree 120.
  The witness satisfies the original-average caps and excludes all
  full bridges through size five.
  [Dense obstruction with a mirrored repair](OnlineReachabilityPreservers/HalfFiveReversePairDenseAudit.lean#L50).
- Choosing the same cutting orientation for each row and its reverse
  aligns their pieces while preserving the original order within
  each piece. If every opposite comparison comes from complete
  reverse rows, the path split preserves half-five exclusion.
  It retains the ordinary block lengths, so fitting the row budget
  in the dense case keeps at least \(29M/31\).
  [Orientation under reversal](OnlineReachabilityPreservers/HalfFiveCanonicalPathCuts.lean#L17)
  · [Path cut preserves half-five exclusion](OnlineReachabilityPreservers/HalfFiveCanonicalPathCuts.lean#L98)
  · [Dense row-budget fit](OnlineReachabilityPreservers/HalfFiveCanonicalPathCuts.lean#L107).
- In a simple half-five-free input where every opposite comparison
  comes from complete reverse rows, group the paired pieces before
  splitting vertices. The construction
  fits both original budgets and all four original-average caps,
  retaining at least \(M/8\) at half cutoff five when the original
  mass is at least both positive budgets. It also applies to distinct
  nonempty rows and returns a witness with distinct nonempty rows.
  [Vertex grouping preserves half-five exclusion](OnlineReachabilityPreservers/HalfFiveReverseClassCleaning.lean#L153)
  · [Indexed witness](OnlineReachabilityPreservers/HalfFiveReverseClassCleaning.lean#L231)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfFiveReverseClassCleaning.lean#L282).
- The same \(M/8\) guarantee and all four original-average caps hold
  for simple half-five-free inputs with at most one opposite partner
  per row. The two partners can share only part of either row.
  Their shared vertices determine aligned width cuts while each piece
  keeps its original order.
  [Aligned cut preserves half-five exclusion](OnlineReachabilityPreservers/HalfFiveReorderedPathCuts.lean#L85)
  · [Indexed witness](OnlineReachabilityPreservers/HalfFiveMatchedPartnerCleaning.lean#L168)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfFiveMatchedPartnerCleaning.lean#L230).
- Suppose simple half-five-free pieces already fit the original path
  budget and upper length cap, with mass between \(5M/6\) and \(M\).
  Each path may have at most one opposite partner at any given
  vertex, with the partner allowed to vary across vertices. Vertex splitting and peeling give the original
  budgets and all four original-average caps with at least \(M/8\).
  [Vertex copies preserve half-five exclusion](OnlineReachabilityPreservers/HalfFiveLocalVertexGroups.lean#L52)
  · [Cleaning from fitted rows](OnlineReachabilityPreservers/HalfFiveLocalVertexGroups.lean#L356).
- The path fit can also be constructed from a simple half-five-free
  input with vertex-by-vertex opposite partners if the number of
  common vertices for each opposite pair is at most the original upper
  length cap.
  The construction groups those vertices without changing their path
  order and retains at least \(M/8\) within both budgets and all four caps.
  [Indexed witness](OnlineReachabilityPreservers/HalfFiveBoundedLocalPartners.lean#L300)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfFiveBoundedLocalPartners.lean#L366).
- The original-average \(M/8\) guarantee also holds without the
  bound on the common vertices. Split each shared set into
  aligned width blocks. A full block fills its piece, and each
  shared set has at most one short block, so repacking does not
  break the alignment. Each vertex still has at most one opposite
  partner on each path.
  [Indexed witness](OnlineReachabilityPreservers/HalfFiveLocalPartnerCleaning.lean#L270)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfFiveLocalPartnerCleaning.lean#L305).
- For simple inputs, delete each incidence with more than one later
  opposite partner. A sublist repair keeps at least two thirds of the
  remaining incidences and gives each retained incidence at most one
  opposite partner. Under half-three exclusion, each branching incidence
  charges a distinct opposite pair. When each pair has at least eleven
  common vertices, branching incidences carry at most one tenth of the
  original mass and the repair keeps at least three fifths.
  [Repair bound](OnlineReachabilityPreservers/HalfFivePartnerForestRepair.lean#L186)
  · [Common-vertex charge](OnlineReachabilityPreservers/HalfFivePartnerForestRepair.lean#L383)
  · [Three-fifths witness](OnlineReachabilityPreservers/HalfFivePartnerForestRepair.lean#L401).
- An ordered forest with at most one later successor at each occurrence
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
- The same bound allows longer original rows if the short-return
  components at cutoff five each fit the original upper length cap.
  The proof transports each component bound through the ordered row
  restriction and the relabelling into degree copies.
  [Projected component bound](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L160)
  · [Half-five cleaning for bounded row components](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L580).
- The forest cleaning can also start after prior deletions. Use the
  original mass \(M\) for both widths. If the retained input has mass
  \(S\le M\), its branching count is \(T\), and \(3M+4T\le4S\),
  the same component-width premise gives a witness with at least \(M/100\)
  incidences and the original budgets and caps.
  [Cleaning after prior deletions](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L562).
- At half cutoff five the path splitting step can protect just the
  direct opposite comparisons. Pack their two ends together in both
  parent rows. The forest guarantee then applies when each of these
  row components fits the original length width.
  [Packing the directly opposite endpoints](OnlineReachabilityPreservers/HalfFiveBoundedLocalPartners.lean#L389)
  · [Forest cleaning at return radius one](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L540).
- Only branching at vertices above the original degree width has to
  be charged. The proof leaves each lighter vertex in a single group.
  Use the high-degree branching count as \(T\) in the same retained-mass
  test, with the same row-component cap and both original budgets.
  A checked nine-row input has mass 25 and seven branching incidences,
  all at vertices within the degree width. Its high-degree branching
  charge is zero.
  [Forest cleaning with degree-based branching](OnlineReachabilityPreservers/HalfFivePartnerForestGroups.lean#L510)
  · [Whole-system branching count](OnlineReachabilityPreservers/HalfFiveHighBranchingAudit.lean#L45)
  · [Zero high-degree branching count](OnlineReachabilityPreservers/HalfFiveHighBranchingAudit.lean#L53).
- At half cutoff five, the direct-opposite row components can be clipped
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
- The same shared budget can count branching only above the original
  degree width. In the path-first order, evaluate that count after path
  clipping. In the branching-first order, delete only overfull branching
  incidences before recomputing the path excess. The retention and both
  original budgets and caps follow under the same quarter-mass guard.
  [Indexed path-first with high-degree branching](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L51)
  · [Distinct nonempty path-first with high-degree branching](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L194)
  · [Indexed high-degree branching-first](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L84)
  · [Distinct nonempty high-degree branching-first](OnlineReachabilityPreservers/HalfFiveForestPathClipping.lean#L212).
- When at most one tenth of the incidences have several later
  opposite partners, the repair and two quadratic fits keep at least
  \(M/250\) at half cutoff five, within both original budgets and all
  four original-average caps. The fits use the mass before repair
  for the width and peeling calculations.
  [Indexed witness](OnlineReachabilityPreservers/HalfFiveBranchingCleaning.lean#L136)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfFiveBranchingCleaning.lean#L161)
  · [At least eleven common vertices per pair](OnlineReachabilityPreservers/HalfFiveBranchingCleaning.lean#L182).
- The few-opposite-links and sparse-branching conditions can both
  fail on the same dense full-five-free input. The checked construction
  has equal budgets, length and degree 13 throughout, and already
  meets all four original-average caps.
  [Dense example](OnlineReachabilityPreservers/HalfFiveLinkBranchingAudit.lean#L499).
  [An uneven-length example](OnlineReachabilityPreservers/HalfFiveLinkBranchingAudit.lean#L793) also exceeds both thresholds,
  and every rowwise sublist respecting the original width has less than half the mass.
  Keeping only the long-row prefixes still gives both budgets, all four
  original-average caps, and two fifths of the mass.
  In that example, simultaneous clipping keeps at most \(105N+9D\) incidences
  across the \(N\) long paths and \(9N\) short paths, where \(D\) is the
  original upper degree cap. This optimum is below the whole-input peeling
  charge. Its minimum cut certifies a margin of \(96N-63N\) on the long-row
  rectangle. [Exact minimum cut and local margin](OnlineReachabilityPreservers/HalfFiveLinkBranchingAudit.lean#L1265).
- If vertices above the original degree width carry at least 71 percent
  of the input mass, [counting their actual copies](OnlineReachabilityPreservers/HalfFiveHeavyWidthCleaning.lean)
  gives the same half-five guarantees without a bound on the number of
  path-cut conflicts.
- [Counting only reversed comparisons across actual degree cuts](OnlineReachabilityPreservers/HalfFiveDegreeCutCleaning.lean)
  gives another half-five criterion. After clipping rows to the original
  length width, let \(K\) be their mass and \(A\) the number of participating
  copied incidences. If \(A+2(M-K)\le23M/25\), the witness retains
  \(M/5000\) within both original budgets and all four original caps.
- [Row-pair thresholds for degree cuts](OnlineReachabilityPreservers/HalfFivePairThresholdRepair.lean#L71)
  allow a single shared witness to account for several reversed comparisons.
  [A minimum-cost threshold](OnlineReachabilityPreservers/HalfFivePairThresholdRepair.lean#L187)
  exists for each pair among masks that resolve every reverse return by
  deleting incidences in the earlier row.
  [Any global mask that resolves each return on its earlier row](OnlineReachabilityPreservers/HalfFivePairThresholdRepair.lean#L313)
  contains a union of threshold masks. If the input already meets the
  original length cap and the union leaves at least two thirds of the
  reference incidence mass, [the indexed cleaning theorem](OnlineReachabilityPreservers/HalfFivePairThresholdRepair.lean#L260)
  keeps at least \(M/8\) with both original budgets and all four frozen
  caps. [The distinct nonempty form](OnlineReachabilityPreservers/HalfFivePairThresholdRepair.lean#L340)
  applies when the reference mass is the input mass. In an
  [indexed half-bridge-free example](OnlineReachabilityPreservers/HalfFivePairThresholdRepair.lean#L382),
  [one shared-witness deletion](OnlineReachabilityPreservers/HalfFivePairThresholdRepair.lean#L418)
  meets every reverse return at the original degree width. The older test of
  [covering the separated endpoints](OnlineReachabilityPreservers/HalfFivePairThresholdRepair.lean#L458)
  requires at least four deletions in that example.
- After the degree-threshold deletion, the
  [supported conflicts from cutting the paths](OnlineReachabilityPreservers/HalfFivePairPieceRepair.lean#L167)
  disappear exactly when the occupied piece pairs of each row pair
  form a matching, for valid retained incidences of simple half-two-free
  input. Shared copies occupy
  [reverse-ordered piece pairs](OnlineReachabilityPreservers/HalfFivePairPieceRepair.lean#L262).
  The [number of occupied pairs](OnlineReachabilityPreservers/HalfFivePairPieceRepair.lean#L283)
  is at most the sum of the two shared-copy piece counts minus one
  when at least one pair is occupied.
  [Maximum-weight matching for each row pair](OnlineReachabilityPreservers/HalfFivePairPieceRepair.lean#L452)
  minimizes the number of rejected shared copies for that pair.
  The actual deletion union counts repeated incidences once and
  is bounded by the sum of those pair losses.
  [The indexed cleaning theorem](OnlineReachabilityPreservers/HalfFivePairPieceRepair.lean#L558)
  and [the distinct nonempty form](OnlineReachabilityPreservers/HalfFivePairPieceRepair.lean#L593)
  give \(M/8\) and all four original caps for simple half-five-free
  input with a fitting rectangle whose repaired mass exceeds the
  rounded peeling charges. At the original widths of a
  [distinct half-bridge-free example](OnlineReachabilityPreservers/HalfFivePairPieceAudit.lean#L43),
  [one shared-witness deletion](OnlineReachabilityPreservers/HalfFivePairPieceAudit.lean#L105)
  clears all supported conflicts in a fitting rectangle, and
  [covering the endpoints of those conflicts](OnlineReachabilityPreservers/HalfFivePairPieceAudit.lean#L173)
  takes at least four deletions.
- A rejected shared copy can be removed from either parent row.
  [Minimum covers for fixed matched piece pairs](OnlineReachabilityPreservers/HalfFivePairPieceCover.lean#L94)
  decompose by degree-copy label. A
  [joint choice of matched pairs and covers](OnlineReachabilityPreservers/HalfFivePairPieceCover.lean#L166)
  attains the minimum among deletions that clear the supported path
  conflicts after degree repair. At the
  [original widths of a finite example](OnlineReachabilityPreservers/HalfFivePairPieceCoverAudit.lean#L200),
  all repairs confined to the earlier rows
  [cost at least two incidences](OnlineReachabilityPreservers/HalfFivePairPieceCoverAudit.lean#L167),
  and [one later-row deletion is optimal](OnlineReachabilityPreservers/HalfFivePairPieceCoverAudit.lean#L208).
  The earlier-only comparison allows the matchings to be chosen jointly.
- For simple half-five-free input of mass \(M\) with positive original
  budgets at most \(M\), a
  [deletion set that clears all supported conflicts](OnlineReachabilityPreservers/HalfFivePairPieceCover.lean#L333)
  and removes at most \(23M/62\) at the original widths suffices for
  retention \(M/8\), both original budgets, and all four original-average
  caps. In the dense case a [fitting rectangle](OnlineReachabilityPreservers/HalfFivePairPieceCover.lean#L240)
  starts with at least \(27M/31\) incidences.
  A [combined degree-threshold and path-cover certificate](OnlineReachabilityPreservers/HalfFivePairPieceCover.lean#L381)
  can use the same global budget.
  The [distinct nonempty form](OnlineReachabilityPreservers/HalfFivePairPieceCover.lean#L415)
  applies to the paper's literal path systems.
- [Greedily matching occupied piece pairs](OnlineReachabilityPreservers/HalfFiveGreedyPieceChoices.lean#L185)
  on simple half-two-free input places every rejected path edge among
  the supported conflicts on the supplied split support. An earlier
  selected cell supplies
  the other corner in exactly one of the two endpoint pieces.
  The [joint cover for degree conflicts and rejected path edges](OnlineReachabilityPreservers/HalfFiveGreedyPieceChoices.lean#L287)
  has the size of a matching on half-five-free input. Its deletion
  clears every supported conflict in the rectangle.
  For simple half-five-free input of mass \(M\) with both positive
  budgets at most \(M\), use the full split at the original widths.
  If the selected pairs have the supported-edge property, [a matching bound of \(23M/62\)](OnlineReachabilityPreservers/HalfFiveGreedyPieceChoices.lean#L350)
  suffices for retention \(M/8\), both original budgets, and all four
  original caps. [An affected-incidence bound of \(23M/31\)](OnlineReachabilityPreservers/HalfFiveGreedyPieceChoices.lean#L373)
  gives the same result. These bounds concern the combined constraints
  after the piece selection.
- In a simple half-two-free system, take a copy retained in two distinct
  rows in arrival order. The two incidences form a [supported path conflict exactly when an earlier occupied pair shares a piece](OnlineReachabilityPreservers/HalfFiveGreedyPieceChoices.lean#L93).
  A piece pair with no earlier such witness is forced in every selection
  whose rejected edges are supported. The
  [forced pairs themselves form a matching](OnlineReachabilityPreservers/HalfFiveForcedPieceChoices.lean#L24).
  A [maximum-weight matching of occupied pairs subject to the forced pairs](OnlineReachabilityPreservers/HalfFiveForcedPieceChoices.lean#L114)
  keeps as many shared copies as possible for each row pair in this class.
  A [joint minimum cover over all such choices](OnlineReachabilityPreservers/HalfFiveForcedPieceChoices.lean#L143)
  minimizes the number of deleted incidences covering these constraints
  on a fixed split support. Its size equals that of a matching for its
  chosen piece pairs, and it clears both kinds of supported conflict.
- A [four-cell board](OnlineReachabilityPreservers/HalfFiveForcedPieceChoices.lean#L201)
  has a supported choice retaining weight three, while the greedy
  choice retains weight two. In a
  [full-bridge-free example](OnlineReachabilityPreservers/HalfFiveGreedyPieceAudit.lean#L41)
  at its [original widths](OnlineReachabilityPreservers/HalfFiveGreedyPieceAudit.lean#L74),
  keeping the outer cells of a three-cell board
  [clears the supported conflicts with one deletion](OnlineReachabilityPreservers/HalfFiveGreedyPieceAudit.lean#L126).
  [Covering the endpoints of every original supported conflict](OnlineReachabilityPreservers/HalfFiveGreedyPieceAudit.lean#L152)
  takes at least two.
- [A dense family at its original widths](OnlineReachabilityPreservers/HalfFiveForcedPieceDenseAudit.lean#L513)
  excludes full bridges through any prescribed cutoff at least five.
  On the untrimmed split, every endpoint cover for a matching retaining
  the forced pairs [costs at least fifty incidences per group of eight rows](OnlineReachabilityPreservers/HalfFiveForcedPieceDenseAudit.lean#L362),
  exceeding the \(23M/62\) budget. On the same input,
  [keeping the first piece of every row](OnlineReachabilityPreservers/HalfFiveForcedPieceDenseAudit.lean#L448)
  fits the row budget, retains \(127M/128\), and clears all supported
  conflicts. The lower bound concerns the untrimmed endpoint-cover method.
- After choosing a fitting rectangle and an incidence support inside it,
  form the forced pairs and their conflicts on that retained support.
  For simple half-five-free input with both positive budgets at most \(M\), a cleaner
  with \(M/8\) and all four original-average caps follows if the support
  mass plus the number of incidences unaffected by the selected constraints
  is at least \(M\). Every edge in a matching uses two affected incidences.
  [Indexed witness](OnlineReachabilityPreservers/HalfFiveFittingAffected.lean#L15)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfFiveFittingAffected.lean#L73).
- [Repairing both actual cuts in degree-first order](OnlineReachabilityPreservers/HalfFiveDegreeFirstCleaning.lean)
  also gives \(M/5000\), both original budgets, and all four original
  caps at half cutoff five. The union of the crossed degree comparisons
  and the crossed path comparisons on copied vertices must mark at most
  81 percent of the incidences.
- The same actual cut relations admit [any cover of at most 37 percent
  of the original incidences](OnlineReachabilityPreservers/HalfFiveDegreeFirstCleaning.lean)
  as a deletion set. This gives the same half-five mass, budgets, and caps.
  Each incidence has at most one later target among the two cut relations.
  [A matching of equal size](OnlineReachabilityPreservers/CutConflictMatching.lean)
  characterizes the smallest cover. The same guarantee follows if every
  set of pairwise disjoint cut conflicts has at most 37 percent of the
  original incidence count as edges.
- [Cleaning inside selected degree copies and path pieces](OnlineReachabilityPreservers/DegreeFirstRectangleCleaning.lean)
  counts only matching edges whose two endpoints are retained in that
  rectangle. If its raw incidence count covers the largest such matching,
  the peeling costs of the selected supports, and \(M/5000\), the witness
  meets both budgets and all four original-average caps at half cutoff
  five.
- [Counting only supported reverse comparisons](OnlineReachabilityPreservers/DegreeFirstSupportedCleaning.lean)
  further restricts that matching to conflicts for which the other
  corner occurs in both rows inside the chosen rectangle. The same
  peeling inequality gives the same original-average guarantee.
- If either positive budget is at most 29, an unrestricted maximum at any
  cutoff of at least two has a witness with both budgets, all four frozen
  caps, and at least \(M/8\) incidences. The witness excludes full bridges
  through the input cutoff in either bridge mode.
  [Counting all ordered pairs](OnlineReachabilityPreservers/FrozenSmallBudgets.lean).
- If \(\binom p3\le56n\), counting triples of path labels gives the
  same \(M/8\) witness for any cutoff of at least two. If \(q\) paths
  exceed the original upper length cap and \(5\binom q3\le16n\), a
  separate argument gives an \(M/104\) witness at any full cutoff of
  at least two or half cutoffs two through four.
  [Cleaning by counting triples](OnlineReachabilityPreservers/FrozenPathTriples.lean).
- A [length-capped subfamily using at most half the path budget](OnlineReachabilityPreservers/FrozenLengthCappedPaths.lean#L124)
  needs only two fifths of the original mass before trimming and peeling.
  When a shared vertex partition of the overlong paths fits in that half
  budget, an ordered-pair bound controls clipping. The
  [overlong partition theorem](OnlineReachabilityPreservers/FrozenOverlongPartitions.lean#L48)
  gives both original budgets, all four frozen caps and at least
  \(M/104\), at every full cutoff and half cutoffs through four.
- For full-bridge cutoffs three through five, a cleaned maximizing family
  retains at least \(M/119\) and meets both budgets and all four factor-four
  caps measured against the original averages. The path split places matching
  cuts between opposite intersections. [Frozen-average cleaning](OnlineReachabilityPreservers/LocalFrozenCleaning.lean).
- For simple paths, mass \(M\) at least both positive budgets and at least
  \(8E\), where \(E\) counts opposite-neighbor links, suffices for both
  budgets, all four original-average caps, and retention of \(M/32\) at
  full cutoff six or half cutoff four. Each case uses its own bridge
  exclusion on the input and output.
  [Frozen size-six cleaning](OnlineReachabilityPreservers/ContiguousSixCleaning.lean#L136)
  · [Frozen half-four cleaning](OnlineReachabilityPreservers/ContiguousHalfCleaning.lean#L340).
- Full bridge exclusion at every size bounds the loss under pruning to
  unique intersections by \(n-1\) for \(n>0\). Combining this bound with
  explicit low-mass witnesses gives the same frozen size-six conclusion
  for every simple all-size full-bridge-free input of mass at least both
  positive budgets.
  [Pruning bound](OnlineReachabilityPreservers/OppositeLinkForest.lean#L528)
  · [All-size input](OnlineReachabilityPreservers/ContiguousSixCleaning.lean#L151).
  The [common-order cleaning](OnlineReachabilityPreservers/FullBridgeCleaning.lean#L37)
  preserves exclusion of every full bridge for inputs with that property.
  With positive budgets and mass at least both, it keeps at least \(M/32\),
  both budgets, and all four original-average caps when \(M\le 8\max(n,p)\)
  or \(24n\le M\).
  A [two-incidence deletion bound](OnlineReachabilityPreservers/OfflineBridgeConverse.lean#L209)
  and trimming at ratios that account for the retained mass give the
  [all-mass result](OnlineReachabilityPreservers/FullBridgeCleaning.lean#L271).
  It keeps at least \(M/40\), both original budgets, the four original-average
  caps, and exclusion of every full bridge when the input has that exclusion.
  At a finite full-bridge cutoff \(k\), the
  [component criterion](OnlineReachabilityPreservers/FullBridgeCleaning.lean#L203)
  keeps the same budgets, caps and \(M/40\) guarantee when every precedence
  component has at most \(k\) rows with a strict internal step. Longer
  bridges can exist in the original system.
  The [mixed support criterion](OnlineReachabilityPreservers/FullBridgeComponentSupports.lean#L96)
  also allows a component with at most \(k\) vertices shared by two
  distinct internal rows with strict steps. Each component can use
  whichever bound applies.
  After [small rowwise deletions](OnlineReachabilityPreservers/FullBridgeCleaning.lean#L250), the component test can use
  just the surviving precedence graph. Losing at most \(M/28\) and having
  at most \(k\) nontrivial rows per surviving component gives \(M/128\)
  with the original budgets and all four original-average caps.
  The [visit-excess test](OnlineReachabilityPreservers/FullBridgeComponentSupports.lean#L269) applies when some original
  components exceed both support bounds. Keep the first incidence of each
  nonempty row visit to a marked component and the full visits elsewhere.
  If the excess
  over one per marked visit is at most \(M/28\), the same \(M/128\)
  finite-cutoff guarantee holds with the original budgets and caps.
- In half-bridge-free systems through size three, there are no triangles
  of opposite links. If two opposite links connect distinct vertices on
  one path, the intermediate vertex belongs to that path. Half-bridge exclusion
  through size four also rules out four-cycles of opposite links. These
  restrictions apply to cyclic inputs.
  [Two-link property](OnlineReachabilityPreservers/OppositeLinkForest.lean#L620)
  · [Cycle length bound](OnlineReachabilityPreservers/OppositeLinkForest.lean#L846).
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
  The six-cycle bound is sharp under half-bridge exclusion at every size.
  Six two-vertex rows and a final spanning row give the six links.
  [Checked sharp example](OnlineReachabilityPreservers/HalfSixOppositeCycle.lean#L113).
  With full-three exclusion as well as half-six exclusion, opposite-link
  cycles have length at least seven. A surviving six-cycle under half-six
  exclusion therefore supplies a full three-bridge.
  [Cycle length bound](OnlineReachabilityPreservers/HalfSixFullThreeOppositeLinks.lean#L336)
  · [Full three-bridge from a six-cycle](OnlineReachabilityPreservers/HalfSixFullThreeOppositeLinks.lean#L368).
  With the same exclusions, three-step paths with no immediate reversal
  from one vertex have distinct endpoints. If \(n<(w+1)w^2\), deleting
  vertices of degree at most \(w\) bounds the number of opposite links
  by \(wn\). For simple input rows, if additionally \(24wn\le11M\),
  opposite pruning leaves at least \(13M/24\). With positive budgets
  and \(M\ge\max(n,p)\), the half-six cleaning witness retains
  \(M/288\) with both original budgets and all four starting-average
  caps. Distinct nonempty input rows ensure \(M\ge p\) and give a
  distinct nonempty witness.
  [Three-step count](OnlineReachabilityPreservers/OppositeLinkDepthThree.lean#L24)
  · [Opposite-link count](OnlineReachabilityPreservers/OppositeLinkDensitySix.lean#L53)
  · [Indexed witness](OnlineReachabilityPreservers/OppositeLinkDensitySix.lean#L78)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/OppositeLinkDensitySix.lean#L90).
  Half-six cleaning also holds when the union of all row
  comparisons has no directed triangle, allowing full three-bridges.
  On simple half-six-free rows, each opposite link uses four original
  incidences that no other link uses, so at least three quarters of the
  mass survives opposite pruning.
  With positive budgets and \(M\ge\max(n,p)\), both
  original budgets and all four starting-average caps hold with at least
  \(M/8\) in the cleaned family. The distinct nonempty case also holds
  with \(M\ge n\).
  [Indexed cleaner](OnlineReachabilityPreservers/HalfSixComparisonTriangles.lean#L213)
  · [Distinct nonempty cleaner](OnlineReachabilityPreservers/HalfSixComparisonTriangles.lean#L244).
  Unique pairwise intersections alone permit two failures at the exact
  original factor-four widths. Vertex copying can create a half-six bridge
  while every row stays whole, and cutting a row can create one while
  every vertex stays whole. Both inputs exclude half-bridges at every
  cutoff. The examples concern the factor-four width construction.
  [Vertex copying](OnlineReachabilityPreservers/HalfSixUniqueSplitAudit.lean#L148)
  · [Path cutting](OnlineReachabilityPreservers/HalfSixUniqueSplitAudit.lean#L205).
  Half-six cleaning at the output averages allows both full three-bridges
  and directed three-cycles on distinct rows. Each full three-bridge
  must have its terminal and supporting rows outside every such directed
  cycle. For simple half-six-free input with positive budgets and mass
  \(M\) at least both, the cleaner retains \(M/392\) within both budgets.
  Distinct nonempty input with \(M\ge n\) gives a distinct nonempty
  witness retaining \(M/7056\).
  [Indexed output-average cleaner](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L328)
  · [Distinct nonempty cleaner](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L374).
  For the original-average caps, first prune opposite intersections.
  In the pruned family, omit the source incidence of a step on a
  directed triangle on three distinct rows when its row supports a full
  three-bridge or its source is a full three-bridge terminal in that
  family. For simple half-six-free rows, positive budgets and
  \(M\ge\max(n,p)\), keeping at least \(9M/16\) after both operations gives
  a cleaner with at least \(M/104\), both budgets and all four original-average caps.
  Distinct nonempty input gives a distinct nonempty witness with \(M\ge n\).
  [Indexed original-average cleaner](OnlineReachabilityPreservers/HalfSixTriangleRepair.lean#L137)
  · [Distinct nonempty cleaner](OnlineReachabilityPreservers/HalfSixTriangleRepair.lean#L165).
  At the output's own averages, terminal sharing is allowed when
  every compatible directed cycle starts no later than it ends in
  arrival order, with the cycle read from the shared terminal.
  Separating the supporting rows still suffices for
  the row split. The condition can be checked on the opposite-pruned
  rows.
  [Indexed output-average witness](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L315)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L360).
  A full three-bridge and a directed cycle can also share a row.
  The path split only needs to exclude a cycle step strictly containing
  a full-bridge arc on that row, or a cycle step whose left endpoint
  the river crosses before ending strictly inside the step. Combined
  with the terminal arrival test, this gives the same output-average
  witnesses on the opposite-pruned rows. A five-row example excludes
  all half-bridges and passes both splits at every width while sharing
  a supporting row.
  [Indexed interval test](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L291)
  · [Distinct nonempty interval test](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L342)
  · [Five-row example](OnlineReachabilityPreservers/HalfSixDisjointTriangles.lean#L515).

  For simple half-six-free input with unique pairwise intersections,
  the standard vertex split at a given width creates a half-six bridge
  exactly when a terminal pattern keeps all six comparison joins in
  their respective vertex blocks and sends the repeated terminal to
  two different copies. If no such pattern survives and the copied
  rows pass the return interval test, the subsequent path split
  preserves half-six exclusion. In the eight-path terminal example
  the same backward pattern survives at vertex width four. At width
  five it loses a join and its two terminal occurrences have the same
  copy. The vertex split at width five is safe, as is its subsequent
  path split at any width. Its first copy of the terminal has degree
  five, above the original degree cap of four.
  [Exact test for the vertex split](OnlineReachabilityPreservers/HalfSixTerminalBlockTest.lean#L201)
  · [Sufficient test for both splits](OnlineReachabilityPreservers/HalfSixTerminalBlockTest.lean#L265)
  · [Widths four and five](OnlineReachabilityPreservers/HalfSixTerminalBlockTest.lean#L362)
  · [Subsequent path split at width five](OnlineReachabilityPreservers/HalfSixTerminalBlockTest.lean#L396)
  · [Degree above the original cap](OnlineReachabilityPreservers/HalfSixTerminalBlockTest.lean#L410).

  Allow the degree blocks to start at a different offset at each
  vertex. For each backward terminal pattern, keeping the river and
  final prefix arc in the same block suffices to prevent its detour.
  A shift keeps all the designated pairs together exactly when it
  avoids the boundary offsets from their predecessor intervals.
  Count distinct forbidden offsets after taking the union of those
  intervals. If every vertex above width $D$ has fewer than $D$
  forbidden offsets, the shifted vertex split preserves half-six
  exclusion and keeps all incidences. Its maximum degree is at most
  $D$ and it uses at most $A+2M/D$ labels, where $A$ is the original
  active vertex count and $M$ is the original mass.
  Use $D=\lfloor4M/n\rfloor$ for simple half-six-free input with
  unique pairwise intersections, positive budgets, and every row at
  most $\lfloor4M/p\rfloor$ long. If every vertex above degree $D$
  has fewer than $D$ forbidden offsets and $DA+2M\le Dn$, the indexed
  cleaner meets both budgets and all four original caps while
  retaining at least $M/2$, provided $M\ge\max(n,p)$. The distinct
  nonempty variant retains at least $M/8$ under distinct nonempty
  input and $M\ge n$.
  In the eight-path example a shift of three at the terminal alone
  works at width four. The resulting nine-label family retains all
  sixteen incidences within both original budgets and all four caps.
  [Exact forbidden-offset test](OnlineReachabilityPreservers/ShiftedBlockBound.lean#L124)
  · [Shifted split within the budget](OnlineReachabilityPreservers/HalfSixShiftedVertexBlocks.lean#L204)
  · [Indexed original-average cleaner](OnlineReachabilityPreservers/HalfSixShiftedVertexBlocks.lean#L335)
  · [Distinct nonempty cleaner](OnlineReachabilityPreservers/HalfSixShiftedVertexBlocks.lean#L359)
  · [All sixteen incidences at width four](OnlineReachabilityPreservers/HalfSixShiftedVertexBlocks.lean#L399).

  When every active vertex has an allowed shift, the budget test can
  use the exact minimum among shifts that keep every designated pair
  together. At a vertex of positive degree $d$, the minimum is
  $\lfloor(d-1)/D\rfloor+1$ if an allowed
  shift lies below $D-((d-1)\bmod D)$, and one more otherwise. Choose
  the shifts independently and sum the actual active block counts.
  The same indexed and distinct nonempty cleaning guarantees hold
  when this minimum fits $n$, with the remaining hypotheses above.
  On the eight-path fixture the minimum is nine at width four and
  eight at width five. A twelve-label budget at width five fits the
  exact count and fails the earlier support charge.
  [Exact active-copy count](OnlineReachabilityPreservers/HalfSixShiftedSupportExact.lean#L40)
  · [Minimum over pair-keeping shifts](OnlineReachabilityPreservers/HalfSixShiftedSupportExact.lean#L192)
  · [Indexed original-average cleaner](OnlineReachabilityPreservers/HalfSixShiftedSupportExact.lean#L242)
  · [Distinct nonempty cleaner](OnlineReachabilityPreservers/HalfSixShiftedSupportExact.lean#L264)
  · [Exact fixture budgets](OnlineReachabilityPreservers/HalfSixShiftedSupportExact.lean#L320).

  Consecutive blocks may also have individually chosen boundaries.
  For each backward terminal pattern, it suffices to cut either of
  the two joins at the terminal or keep the two repeated occurrences
  together. Every copy has degree at most $D=\lfloor4M/n\rfloor$
  if $(r,r+D]$ contains a boundary whenever both ranks are occupied.
  The number of labels is at most the number of active vertices plus
  the number of selected boundaries there. Assume simple half-six-free
  input with unique pairwise intersections, positive budgets, and
  original length cap $\lfloor4M/p\rfloor$. If the label count fits $n$
  and $M\ge\max(n,p)$, the indexed cleaner retains at least $M/2$
  with both budgets and all four original-average caps. For distinct
  nonempty input and $M\ge n$, the corresponding cleaner retains
  at least $M/8$.
  A twelve-path example has eight occurrences of a shared terminal.
  All four width-four shifts there fail when the other vertices
  are kept fixed. Adaptive blocks of sizes $(3,2,3)$ preserve
  half-six exclusion and all twenty-four incidences. The eleven
  labels and twelve rows fit budgets of twenty-four and twelve
  with all four caps.
  [Terminal boundary condition](OnlineReachabilityPreservers/HalfSixAdaptiveVertexBlocks.lean#L52)
  · [Indexed original-average cleaner](OnlineReachabilityPreservers/HalfSixAdaptiveVertexBlocks.lean#L165)
  · [Distinct nonempty cleaner](OnlineReachabilityPreservers/HalfSixAdaptiveVertexBlocks.lean#L205)
  · [Four failed shifts](OnlineReachabilityPreservers/HalfSixAdaptiveVertexBlocks.lean#L273)
  · [Adaptive blocks](OnlineReachabilityPreservers/HalfSixAdaptiveVertexBlocks.lean#L286)
  · [All twenty-four incidences within the caps](OnlineReachabilityPreservers/HalfSixAdaptiveVertexBlocks.lean#L293).

  Choose starting cuts within a set of allowed positions. For each backward terminal
  pattern, either a starting cut breaks a required join or the
  allowed positions avoid the interval between its repeated
  occurrences. If the allowed positions meet every required degree
  window, the number of extra cuts at degree $d$ is at most the
  smaller of $2\lfloor d/(D+1)\rfloor$ and the number of windows
  left uncovered by the starting cuts. Each cut in a smallest
  selection has a window hit by that cut alone. The starts of
  alternate such windows are at least $D+1$ apart.
  If the resulting label charge fits $n$, both cleaners keep their
  original-average guarantees. In the twelve-path example, starting
  cuts at ranks 1 and 3 break every backward terminal pattern but
  leave one copy of degree five. Exactly one degree window remains
  uncovered. Completing the cuts keeps all twenty-four incidences
  within width four and uses at most twelve labels.
  [Sparse interval selection](OnlineReachabilityPreservers/HalfSixAdaptiveCutSelection.lean#L12)
  · [Completion within the label budget](OnlineReachabilityPreservers/HalfSixAdaptiveCutSelection.lean#L170)
  · [Indexed original-average cleaner](OnlineReachabilityPreservers/HalfSixAdaptiveCutSelection.lean#L194)
  · [Distinct nonempty cleaner](OnlineReachabilityPreservers/HalfSixAdaptiveCutSelection.lean#L221)
  · [Single uncovered window](OnlineReachabilityPreservers/HalfSixAdaptiveCutSelection.lean#L331)
  · [Twelve-path completion](OnlineReachabilityPreservers/HalfSixAdaptiveCutSelection.lean#L337).

  The safe split may use up to twice the vertex budget before
  trimming. When it keeps all the original mass and meets both
  upper caps, divide its occupied labels into two sets of at most
  $n$ and retain the heavier. At least $M/2$ survives, while the
  rounded peeling costs sum to less than $M/2$. Repeating a fitting
  positive block retains at least $M/8$ with the same exclusion
  cutoff, both budgets, and all four original-average caps.
  At $D=\lfloor4M/n\rfloor$ the total supplemental cut bound is
  less than $n/2$, so a starting cut charge of at most $n/2$
  makes the adaptive split fit the doubled budget. With the same
  half-six feasibility conditions, both the indexed and the
  distinct nonempty case retain at least $M/8$.
  [Cleaning with twice the vertex support](OnlineReachabilityPreservers/HalfSixAdaptiveCutSupport.lean#L33)
  · [Supplemental cut charge](OnlineReachabilityPreservers/HalfSixAdaptiveCutSupport.lean#L110)
  · [Indexed original-average cleaner](OnlineReachabilityPreservers/HalfSixAdaptiveCutSupport.lean#L145)
  · [Distinct nonempty cleaner](OnlineReachabilityPreservers/HalfSixAdaptiveCutSupport.lean#L196).

  A family of $g$ gadgets sharing one terminal has $6g$ distinct
  length-two rows, mass $12g$ and terminal degree $4g$. Each gadget is
  a transitive triangle and directed cycle with four corners used
  only by that gadget. The original family has unique pairwise
  intersections and excludes half-bridges at every size.
  For a prescribed width $D$ with $D+1\le2g$, each gadget forces
  either a cut at one of two dedicated ranks at the terminal or a cut
  at a corner used only by that gadget. If all three options are
  absent, the width cap separates two copies of the terminal and the
  directed cycle completes an earlier-final six-bridge. Thus any
  consecutive split that preserves half-six exclusion while keeping
  every incidence needs at least $g$ cuts in total. At width $g$ this
  grows with $g$ while $M/D=12$. The starting-cut certificate also
  requires at least $g$ seeds at the terminal. This lower bound applies
  to the prescribed-width construction with all incidences retained.
  The unrestricted existence question for a cleaned family remains open.
  [Original half-bridge exclusion](OnlineReachabilityPreservers/HalfSixAdaptiveCutLowerBound.lean#L304)
  · [Unique intersections](OnlineReachabilityPreservers/HalfSixAdaptiveCutLowerBound.lean#L358)
  · [Seed lower bound](OnlineReachabilityPreservers/HalfSixAdaptiveCutLowerBound.lean#L425)
  · [Terminal-only lower bound](OnlineReachabilityPreservers/HalfSixAdaptiveCutLowerBound.lean#L587)
  · [Total lower bound](OnlineReachabilityPreservers/HalfSixAdaptiveCutLowerBound.lean#L602).

  Add a disjoint directed bipartite graph with $g$ vertices per side
  and a row for every edge. All rows still have length two,
  unique pairwise intersections, and half-bridge exclusion at
  every size. The new budgets are $n=6g+1$ and $p=6g+g^2$, with
  mass $M=12g+2g^2$. For $g\ge12$, the original degree cap
  $D=\lfloor4M/n\rfloor$ lies in $[g,2g-1]$.
  The shared terminal still has degree $4g$, so $d/D\le4$ there.
  Every consecutive split that keeps all incidences, respects
  this cap, and preserves half-six exclusion uses at least $g$ cuts
  on the gadget vertices. If the gadget corners stay fixed, at least
  $g$ cuts must be at the shared terminal. Keeping only the
  bipartite rows retains at least two thirds of the mass,
  meets both budgets and all four original caps, and excludes full
  bridges at every size.
  [Padded input half-bridge exclusion](OnlineReachabilityPreservers/HalfSixAdaptiveCutReferenceWidth.lean#L368)
  · [Reference width](OnlineReachabilityPreservers/HalfSixAdaptiveCutReferenceWidth.lean#L373)
  · [Cuts on gadget vertices](OnlineReachabilityPreservers/HalfSixAdaptiveCutReferenceWidth.lean#L381)
  · [Cuts at the shared terminal](OnlineReachabilityPreservers/HalfSixAdaptiveCutReferenceWidth.lean#L391)
  · [Terminal degree ratio](OnlineReachabilityPreservers/HalfSixAdaptiveCutReferenceWidth.lean#L430)
  · [Bipartite witness and caps](OnlineReachabilityPreservers/HalfSixAdaptiveCutReferenceWidth.lean#L485)
  · [Full exclusion for the witness](OnlineReachabilityPreservers/HalfSixAdaptiveCutReferenceWidth.lean#L172).

  With the same simple half-six-free inputs and budget hypotheses, a
  unique-intersection repair satisfying the triangle condition gives an
  original-average witness of mass at least \(M/288\) if it retains
  \(13M/24\), or \(5M/12\) on at most half the original row budget.
  If the pruned rows already satisfy the triangle condition, mean length
  at most twelve over the nonempty original rows pays for the first test.
  [Repair with both mass tests](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L74)
  · [Mean-length bound](OnlineReachabilityPreservers/HalfSixTriangleRepairBudgets.lean#L197).
  The \(5M/12\) test also works when the repair occupies at most half
  the original vertex budget. It can use more than half the original
  rows, including in the distinct nonempty canonical case.
  [Vertex-support witness](OnlineReachabilityPreservers/HalfSixTriangleVertexBudgets.lean#L14)
  · [Distinct nonempty charge test](OnlineReachabilityPreservers/HalfSixTriangleVertexBudgets.lean#L103).
  A repair can hit each mixed triangle pair by deleting any comparison
  endpoint on either triangle. A smallest such cover costs at most the
  canonical source deletion. The same original-average tests apply to
  the actual incidences removed and the remaining occupied supports.
  [Cover equivalence](OnlineReachabilityPreservers/HalfSixTriangleCover.lean#L34)
  · [Minimum deletion charge](OnlineReachabilityPreservers/HalfSixTriangleCover.lean#L107)
  · [Cleaned indexed witness](OnlineReachabilityPreservers/HalfSixTriangleCover.lean#L127).
  A four-row family with no full bridge at any size fails all three
  cover budget tests. It has an empty cover and a separate cleaned
  witness with the original-average caps.
  [Cover budget obstruction](OnlineReachabilityPreservers/HalfSixTriangleCoverLimits.lean#L127)
  · [Empty cover and cleaned witness](OnlineReachabilityPreservers/HalfSixTriangleCoverLimits.lean#L196).
  Putting one relabeled copy of a simple row template in each support
  preserves full bridge exclusion through cutoff \(k\) when the
  incidence graph has girth above \(2k\). Girth above four lets
  opposite pruning operate inside each support independently.
  [Template exclusion](OnlineReachabilityPreservers/HighGirthSupportTemplate.lean#L105)
  · [Exact local pruning](OnlineReachabilityPreservers/HighGirthSupportTemplate.lean#L135).
  This limitation also occurs in dense families at any prescribed
  cutoff. In the constructed system, all three tests fail after
  opposite pruning. Keeping only the forward blocks gives a separate
  witness with half the mass and all four original-average caps.
  [Dense family and cleaned witness](OnlineReachabilityPreservers/HalfSixDenseCoverLimits.lean#L43).
  A supplied sublist repair with unique intersections and the arrival
  and row conditions suffices whenever it retains at least \(M/r\) of the
  original mass. The witness keeps at least \(M/(392r)\) within both
  budgets and all four output-average caps, or \(M/(7056r)\) for
  distinct nonempty input and output.
  [Indexed repair](OnlineReachabilityPreservers/HalfSixRepairOutputAverage.lean#L124)
  · [Distinct nonempty repair](OnlineReachabilityPreservers/HalfSixRepairOutputAverage.lean#L139).
  After opposite pruning, a [row cover of the directed triangles](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L51)
  can be trimmed to at most one vertex per selected row. If that costs
  at most \(M/6\) in original mass, the indexed witness retains at least
  \(M/1176\). Selecting every pruned row of length at most
  \(1+\lfloor M/(6p)\rfloor\) meets the budget. If those rows meet every
  directed triangle in the pruned family, the threshold gives
  [indexed](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L71)
  and [distinct nonempty](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L103)
  witnesses with both original budgets and all four output-average caps.
  The input is simple and half-six-free, with positive budgets at most
  its mass. Distinct nonempty input gives retention at least \(M/21168\).
  Let \(q_0\) be the number of nonempty original rows and \(C\) the total
  cost of trimming the selected pruned rows. The
  [retained-mass bound](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L15)
  gives \(M/2\) before regularization if \(2C\le q_0\). Then
  [indexed](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L124)
  and [distinct nonempty](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L143)
  output-average witnesses retain at least \(M/784\) and \(M/14112\), respectively.
  If \(M+24C\le12q_0\), the [indexed](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L165)
  and [distinct nonempty](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L185)
  original-average witnesses retain at least \(M/288\) within both
  original budgets and all four original caps.
  An arrival-sensitive cover only needs to hit compatible terminal
  patterns whose first cycle row arrives after its last, along with
  all supporting row overlaps. A six-row half-bridge-free example
  has a shared terminal and admits the empty arrival-sensitive cover.
  [Exact arrival-sensitive test](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L129)
  · [Empty-cover separation](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L396).
  An interval-sensitive cover needs to hit a shared row only when its
  comparisons satisfy the path-cut interval test. The five-row example
  with a shared row admits the empty interval-sensitive cover. Every
  arrival-sensitive cover that hits all shared rows has positive charge
  there. The same retained-mass rule gives both output-average witnesses.
  [Exact interval cover](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L137)
  · [Indexed witness](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L235)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L258)
  · [Five-row cover gap](OnlineReachabilityPreservers/HalfSixArrivalTriangleCover.lean#L421).
  A row cover can use any comparison row from either triangle of a backward
  terminal pattern or return interval obstruction. Trimming these rows costs
  exactly their tail incidences. If that cost \(C\) satisfies \(6C\le M+3q_0\),
  the output-average witnesses retain \(M/1176\) indexed and \(M/21168\)
  distinct nonempty. The five-row example still has a directed triangle after
  opposite pruning and satisfies both interval tests with an empty row cover.
  [Exact tail cost](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L216)
  · [Indexed witness](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L245)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L274)
  · [Empty row cover](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L298).
  With the same interval row cover, a witness keeps \(M/288\) and meets
  both original budgets and all four original-average caps if
  \(M+24C\le12q_0\). For indexed input the same result follows from
  \(12C\le M+6q_0\) if \(2q_0\le p\). The distinct nonempty bound uses
  \(q_0=p\).
  [Indexed original-average witness](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L326)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L375).
  A return interval requires at least four vertices on its shared row, so
  keeping three vertices on that row suffices. A backward terminal pattern
  still needs a supporting row with width at most one. The prefix certificate
  charges exactly the discarded suffix lengths. If the pruned mass left after
  this charge is at least \(M/r\), the output-average bounds are \(M/(392r)\)
  indexed and \(M/(7056r)\) distinct nonempty. A five-row half-bridge-free family
  uses one deletion with the width-three rule and at least two with any tail
  cover.
  [Exact prefix cost](OnlineReachabilityPreservers/FullSevenTriangleRowCover.lean#L11)
  · [Interval preservation](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L403)
  · [Indexed witness](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L455)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L479)
  · [Five-row cost gap](OnlineReachabilityPreservers/HalfSixShortTriangleOutput.lean#L540).
  The cost difference also holds for a dense half-six-free family with \(N\)
  vertices, \(5N\) rows and \(110N\) incidences. Every tail cover costs at least
  \(21N\), so \(6C\ge126N>M+3q_0\). Keeping a
  width-three prefix on one row per support costs \(19N\) and removes all
  directed triangles. [Dense cost separation](OnlineReachabilityPreservers/HalfSixDensePrefixComparison.lean#L368).
  Adding opposite rows on disjoint roles within each support gives an original
  mass of \(860N\) and a pruned mass of \(486N\). The interval-safe prefix
  repair retains \(467N\) and meets the exact \(13/24\) mass test. Every
  whole-tail row cover retains at most \(465N\) and leaves all \(7N\) rows
  nonempty, so it passes neither support test. The prefix repair yields a
  distinct nonempty half-six witness with both original budgets, all four
  original-average caps and at least \(M/288\) mass.
  [Exact original-average comparison](OnlineReachabilityPreservers/HalfSixDensePrefixComparison.lean#L607).
  On simple half-six-free original rows, an interval cover can be erased before
  opposite pruning. If the erasure removes \(C\) occupied incidences and leaves \(q_E\)
  nonempty rows, the final retained mass \(K\) satisfies \(M+q_E\le2K+C\).
  This gives output-average witnesses when \(2M+rC\le r(M+q_E)\), and gives
  original-average witnesses when \(M+12C\le12q_E\) or
  \(2q_E\le p\) and \(6C\le M+6q_E\).
  A six-row example with a genuine interval obstruction and half exclusion
  at every cutoff keeps 13 of 14 incidences by erasing its one-cell cover
  first, and keeps 12 by using the same erasure after pruning. Both masses
  are optimal even when each order chooses its own cover. A cover of an
  unsafe simple family must delete an occupied incidence. The example's
  obstruction persists through pruning, so a cover applied at that stage
  spends another incidence from the already reduced mass. For an
  interval-safe family of subsequences of injectively relabeled copies of
  a simple obstructed template, the loss is at least one incidence per
  copy, even when copies share vertex labels.
  [Mass bound](OnlineReachabilityPreservers/HalfSixPrePruningRepair.lean#L19)
  · [Indexed output averages](OnlineReachabilityPreservers/HalfSixPrePruningRepair.lean#L62)
  · [Indexed original averages](OnlineReachabilityPreservers/HalfSixPrePruningRepair.lean#L86)
  · [Distinct nonempty output averages](OnlineReachabilityPreservers/HalfSixPrePruningRepair.lean#L109)
  · [Distinct nonempty original averages](OnlineReachabilityPreservers/HalfSixPrePruningRepair.lean#L131)
  · [Strict loss for an unsafe family](OnlineReachabilityPreservers/HalfSixPrePruningRepair.lean#L169)
  · [Loss across copies](OnlineReachabilityPreservers/HalfSixPrePruningRepair.lean#L179)
  · [Six-row example](OnlineReachabilityPreservers/HalfSixPrePruningRepair.lean#L400)
  · [Both exact optima](OnlineReachabilityPreservers/HalfSixPrePruningRepair.lean#L421).
  A chain of twelve reversed blocks on thirteen rows excludes full bridges
  at every cutoff. Each row starts with the preceding block in reverse
  order when present, then traverses its own block forward when present.
  Opposite pruning keeps the forward blocks and the least vertex from each
  reversed block. The mass is 408 before pruning and 216 after it, and
  every surviving row has length at most 18. For simple components with
  nonempty ambient vertex types, pruning a disjoint union gives the
  disjoint union of its pruned components.
  [Full exclusion](OnlineReachabilityPreservers/HalfSixPruningOrderChain.lean#L47)
  · [Pruning](OnlineReachabilityPreservers/HalfSixPruningOrderChain.lean#L97)
  · [Exact counts](OnlineReachabilityPreservers/HalfSixPruningOrderChain.lean#L133)
  · [Pruning disjoint unions](OnlineReachabilityPreservers/OppositePruningDisjoint.lean#L67).
  Joining the six-row example and this chain on disjoint roles within
  each high-girth support gives a half-six-free family with \(N\) vertices,
  \(19N\) rows, and mass \(422N\). Erasing first and then pruning keeps
  \(229N\) and meets the \(13/24\) threshold. Every interval-safe
  subsequence repair after pruning keeps at most \(228N\). With at most
  half the rows nonempty it keeps at most \(171N\), below the \(5/12\)
  threshold. Thus the first order gives a distinct nonempty half-six
  witness with both original budgets, all four original-average caps,
  and at least \(M/288\) mass.
  [Dense separation of the row-support tests](OnlineReachabilityPreservers/HalfSixPrePruningRepair.lean#L671).
  Assigning roles cyclically across the support layers gives every vertex
  each template role exactly once. The same construction then has degree
  229 at every vertex after pruning. A repair supported on at most half
  the vertex labels keeps at most \(229N/2\) from the pruned rows, below
  the \(5/12\) threshold even without the interval-safety premise.
  [High-girth role assignment](OnlineReachabilityPreservers/BalancedTemplateSupports.lean#L12)
  · [Exact degree](OnlineReachabilityPreservers/BalancedTemplateSupports.lean#L60)
  · [All three support tests](OnlineReachabilityPreservers/HalfSixPrePruningRepair.lean#L678).
  The interval cover can also give both original budgets and all four
  original-average caps. Use the rounded widths to bound the two
  support-trimming losses and charge the original lower caps separately.
  The dense example that fails all three fixed budget tests passes this
  test with empty deletion and retains at least \(M/512\).
  [Indexed original-average witness](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L52)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L80)
  · [Dense test instance](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L181).
  The lower caps also have exact integer removal thresholds. Each
  removed vertex costs at most \(\lfloor(M-1)/(4n)\rfloor\), and each
  removed row costs at most \(\lfloor(M-1)/(4p)\rfloor\).
  With both rounded charges, the same dense family passes with empty
  deletion and keeps at least \(M/19\) at the original averages.
  [Integer peeling](OnlineReachabilityPreservers/FrozenRoundedWidthTrimming.lean#L12)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L138)
  · [Dense test instance](OnlineReachabilityPreservers/HalfSixIntervalFrozenCover.lean#L234).
  At half cutoff six, reverse-partner covers on the original rows and
  an interval-triangle incidence cover on the opposite-pruned rows
  give a lower bound on the mass left for cropping. When the strict
  integer charge test passes, simple input with positive budgets at
  most \(M\) gives a witness retaining at least \(M/8\), with both
  original budgets and all four original caps.
  [Integer charge test](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L56)
  · [Indexed combined-cover witness](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L132)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L162).
  The exact rounded trim charges also give a two-point test. Check the
  lower mass \(L\) and, if \(L<M\), the next mass \(L+1\). This pays
  the charge at every possible remaining mass and gives the same
  retention and original caps under the same cover assumptions.
  [Exact two-mass criterion](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L205)
  · [Indexed witness](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L259)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixCombinedCoverCharge.lean#L287).
  For simple half-six-free input, one erasure can hit a corner of
  every four-incidence rectangle formed by rows sharing two vertices
  and cover the interval-triangle conflicts. Each erased incidence
  is charged once. A positive trim and peeling margin gives the
  original-average witness, and a bound on the retained fraction
  gives the output-average witness. Both use the original budgets.
  [Joint incidence cover](OnlineReachabilityPreservers/HalfSixJointIncidenceCover.lean#L14)
  · [Distinct nonempty original averages](OnlineReachabilityPreservers/HalfSixJointIncidenceCover.lean#L101)
  · [Distinct nonempty output averages](OnlineReachabilityPreservers/HalfSixJointIncidenceCover.lean#L122).
  For each finite input half cutoff at least six, the construction
  gives a dense family with \(101n\) incidences within budgets
  \(n,5n\). Canonical pruning leaves \(53n\) and fails the exact
  rounded sufficient test. A joint mask leaves \(56n\), passes the
  test, and gives a distinct nonempty
  original-average witness at cutoff six.
  [Dense separation and witness](OnlineReachabilityPreservers/HalfSixDenseJointCover.lean#L304).
  Local joint covers also lift from templates with directed triangles
  when the support girth exceeds six and the surviving terminal roles
  satisfy an exact arrival test. Two otherwise safe copies show why
  this test is needed even when the supports form a tree.
  [Exact terminal-role criterion](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L495) · [Two-copy counterexample](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L913).
  The joint-mask test also applies to different row families on different
  supports. Each original row is simple and lies in its assigned support.
  At support incidence girth above six, validity reduces to local tests and
  the terminal-arrival test across supports. When arrival order groups rows
  by support, the latter test uses only local roles.
  [Exact joint-mask criterion](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L215) · [Ordered support roles](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L141).
  When no vertex of the erased template is both a three-bridge
  terminal and a backward cycle root, duplicating each conflicting
  ambient vertex once lifts the original local mask. This uses the
  fewest extra labels among projected refinements that retain every
  original label. The two-copy counterexample needs one extra label.
  [Refinement with one duplicate per conflict](OnlineReachabilityPreservers/HighGirthTerminalRefinement.lean#L179) · [Minimum vertex budget](OnlineReachabilityPreservers/HighGirthTerminalRefinement.lean#L147) · [One-label repair](OnlineReachabilityPreservers/HighGirthTerminalRefinement.lean#L208).
  With overlapping roles, the same mask can still be lifted by expanding
  the vertex budget. Each original vertex with a conflict needs two labels
  plus one for each owner there with both an incoming and an outgoing
  conflict. The total is minimal among projected refinements that retain
  every original label and lift the same local mask.
  [Construction](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L275) · [Sharp budget](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L296).
  Select the highest-degree copy of each original vertex after repair.
  The projected rows fit both original budgets and keep the safe split
  conditions. With at most \(d\) copies per label and local retention
  at least \(1/r\), the output-average witness retains at least
  \(M/(392rd)\) for indexed rows or \(M/(7056rd)\) for distinct nonempty
  rows. A positive width margin gives the original-average witness.
  [Repair inside the original budgets](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L676) · [Distinct nonempty output averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L789) · [Distinct nonempty original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L820).
  The same selection also has an additive loss bound. With maximum
  original degree at most \(D\) and \(E\) extra vertex labels, at most
  \(DE\) incidences are lost when projecting. The resulting mass floor
  can pay the original-average width and peeling charges.
  [Weighted and additive bounds](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L650) · [Distinct nonempty original averages](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L915).
  The sharper charge sums \(\lfloor(c(v)-1)d(v)/c(v)\rfloor\), where
  \(c(v)\) is the number of refined copies and \(d(v)\) is the original
  degree. It is at most \(\lfloor D/2\rfloor E\). With disjoint roles,
  only conflicting vertices contribute, at half their original degree
  rounded down.
  [Per-vertex bound](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L621) · [Disjoint-role charge](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L336).
  A dense two-support family has one conflicting vertex of degree six.
  Its charge is three, so \(M-3\) passes the strict width test, while the
  uniform floor \(M/2\) fails it. The resulting half-six family retains
  at least \(M/8\) under the original averages and within the original budgets.
  [Dense two-support family](OnlineReachabilityPreservers/HighGirthAdditiveDenseExample.lean#L676).
  When the mask has already erased incidences, use surviving degrees
  instead. In the two-copy example the single conflict still needs two
  labels. Its input degree is eight and its surviving degree is six.
  The charge drops from four to three, raising the certified mass
  floor from 20 to 21 out of the post-mask mass 24.
  [Surviving-degree bound](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L590) · [Exact two-copy example](OnlineReachabilityPreservers/HighGirthRetainedChargeExample.lean#L192).
  A larger cover can remove a conflict and improve the mass certificate
  even as it erases more incidences. A supported cover attains the
  maximum \(K-C\) over all covers, where \(K\) is the surviving mass
  and \(C\) the surviving-degree projection charge.
  [Optimal certificate](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L189) · [Strict example](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L736).
  For a fixed mask, the exact optimum among right-inverse sections of the
  masked ranked rows is the sum of the largest surviving degree in each
  projection fiber. A supported joint cover and one safe section attain
  the maximum of these scores before width and peeling under the same
  high-girth hypotheses.
  [Exact section upper bound](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L462) · [Exact optimum over joint covers](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L210).
  In the padded two-copy example, the empty mask gives best ranked-section
  mass 25. One local deletion in each copy eliminates a split vertex and
  attains the global maximum 26. In the original six-row template, both
  masks attain 22.
  [Deletion raises the optimum to 26](OnlineReachabilityPreservers/HighGirthRetainedChargeExample.lean#L265) · [Both masks attain 22](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L866).
  The rank construction also works with different simple rows on each
  support when arrival order groups rows by support. Local repairs
  lift to a safe relabeling of minimum size in the onto projection model,
  and a section attains the exact mass among sections of that relabeling.
  [Minimum among safe onto relabelings](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L631) · [Section attaining the exact mass](OnlineReachabilityPreservers/HighGirthProjectedTerminalRepair.lean#L1303).
  Over all locally admissible deletions, the optimal ranked section
  also attains the best mass over globally valid joint deletions on this
  fixed indexed row family, before width and peeling. The final mask
  includes any further incidences removed by the section.
  [Global joint-mask optimum](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L473) · [Minimum original incidences erased](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L509).
  When rows interleave across high-girth supports, use their actual
  arrival order to determine which owners need different labels. A
  minimum coloring at each vertex gives the fewest labels under an
  onto projection back to the originals. Optimizing the colored repair
  also attains the global deletion optimum.
  [Exact conflict criterion](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L613) · [Minimum label count on supports](OnlineReachabilityPreservers/HighGirthRankedTerminalRefinement.lean#L787) · [Global optimum with interleaving](OnlineReachabilityPreservers/HighGirthRankedCoverOptimization.lean#L618).

  Two interleavings on the same support forest use identical local
  row lists. Both exclude half bridges at every cutoff. One needs two
  labels over their shared vertex and its joint-cover erasures retain
  at most 12 of the 13 incidences. The other needs one label there and
  can keep all 13. Both retained masses are attained.
  [Exclusion at every half cutoff](OnlineReachabilityPreservers/InterleavedTerminalColorExample.lean#L181) · [Same local lists](OnlineReachabilityPreservers/InterleavedTerminalColorExample.lean#L241) · [Different minimum label counts](OnlineReachabilityPreservers/InterleavedTerminalColorExample.lean#L83) · [Exact mass optima](OnlineReachabilityPreservers/InterleavedTerminalColorExample.lean#L309)

  Given local erasures that leave unique intersections and safe
  triangle intervals on every support, partition each support into
  layers. Each shared vertex must be alone in its layer on at least
  one side of every pair of owners. The heaviest layer gives a global
  joint cover under the same high-girth assumption. Rooting each
  component of a support forest provides two such layers, so the
  global repair retains at least half the mass left by the local
  erasures even when rows interleave. For simple half-six-free input
  of mass $M$ and positive budgets at most $M$, locally retaining
  at least $M/r$ gives an indexed output-average witness of mass
  at least $M/(784r)$ inside both original budgets.
  [Retention from isolating layers](OnlineReachabilityPreservers/HighGirthLayeredRepair.lean#L191) · [Half the locally retained mass on a support forest](OnlineReachabilityPreservers/HighGirthLayeredRepair.lean#L243) · [Indexed output-average witness](OnlineReachabilityPreservers/HighGirthLayeredRepair.lean#L280)

  The support incidence graph can also contain cycles. Suppose
  every set of owners $A$ uses at most $d|A|+|N(A)|$ incidences,
  where $N(A)$ is the union of their supports. Hall’s theorem gives
  $d+1$ layers, so at incidence girth greater than six the joint
  repair retains at least $1/(d+1)$ of the locally retained mass.
  Maximum support size $w$ and maximum number $b>0$ of owners per
  vertex imply this density condition when $(b-1)w$ is at most $bd$.
  For example, the incidence graph of four size-two supports
  arranged in an eight-cycle meets the condition with $d=1$.
  Under the same half-six-free input and local repair assumptions,
  local retention of $M/r$ gives an indexed output-average witness
  of mass at least $M/(392(d+1)r)$ within both original budgets.
  [Isolating layers by Hall’s theorem](OnlineReachabilityPreservers/HighGirthSupportDensityRepair.lean#L146) · [Density from degree bounds](OnlineReachabilityPreservers/HighGirthSupportDensityRepair.lean#L165) · [Global retention bound](OnlineReachabilityPreservers/HighGirthSupportDensityRepair.lean#L218) · [Indexed output-average witness](OnlineReachabilityPreservers/HighGirthSupportDensityRepair.lean#L261)

  The density bound can count only the shared vertices where an
  owner participates in a terminal conflict after the local
  erasures. Further erasures preserve the order of comparisons, so
  they can only remove conflicts. The layer construction isolates
  each surviving conflict on at least one side. The original
  supports still must have incidence girth greater than six.
  The same retention bound and indexed output-average guarantee
  follow with this smaller set of incidences.
  [Ordered sublists inherit conflicts](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L707) · [Isolating actual conflicts](OnlineReachabilityPreservers/HighGirthLayeredRepair.lean#L171) · [Retention from conflict density](OnlineReachabilityPreservers/HighGirthSupportDensityRepair.lean#L327) · [Indexed output-average witness](OnlineReachabilityPreservers/HighGirthSupportDensityRepair.lean#L347)

  Each owner can select its own layer. Every such selection gives
  a joint cover under the same isolation condition, so choosing
  each owner's heaviest layer maximizes total retained incidences
  for the given layers. For the two specified layers in the
  seven-row interleaved example, a shared choice keeps at most nine
  incidences and an independent choice can keep eleven.
  [Safety of independent choices](OnlineReachabilityPreservers/HighGirthLayeredRepair.lean#L104) · [Maximum retained mass for fixed layers](OnlineReachabilityPreservers/HighGirthLayeredRepair.lean#L359) · [Strict gain in the interleaved example](OnlineReachabilityPreservers/InterleavedTerminalColorExample.lean#L393)

  For each conflict it is enough to choose its shared vertex on
  one of its two owners. When at most $d$ vertices are chosen per
  owner, isolating them in singleton layers gives the $1/(d+1)$
  retention guarantee. Alternatively, deleting just the chosen
  vertices on their owners loses exactly the sum of those incidences
  in the locally repaired rows.
  [Exact incidence cost of deleting conflict endpoints](OnlineReachabilityPreservers/HighGirthLayeredRepair.lean#L310) · [Retention from bounded endpoint sets](OnlineReachabilityPreservers/HighGirthLayeredRepair.lean#L409)

  Support girth can be replaced by a condition on the locally
  retained rows. Each pair of rows sharing two vertices, each full
  three-bridge, and each directed row triangle must lie within one
  owner. The finest partition with this property is given by the
  connected components of the graph joining rows in any of these
  configurations. The owner-local tests and isolation condition
  still give a joint cover, with the same retention bound under the
  conflict-density condition. The indexed output-average bound
  also uses the same simple half-six-free input and local retention
  assumptions. Adding one singleton row to the interleaved example
  forces a four-cycle in every support graph with the given owners,
  and the direct criterion certifies a repair that keeps twelve
  incidences.
  [Exact interval criterion](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L759) · [Finest owner partition](OnlineReachabilityPreservers/HighGirthIntervalJointCover.lean#L820) · [Safe layer choices](OnlineReachabilityPreservers/HighGirthLayeredRepair.lean#L46) · [Retention from conflict density](OnlineReachabilityPreservers/HighGirthSupportDensityRepair.lean#L302) · [Indexed output-average witness](OnlineReachabilityPreservers/HighGirthSupportDensityRepair.lean#L372) · [Repair with a forced four-cycle](OnlineReachabilityPreservers/InterleavedTerminalColorExample.lean#L483)

  Keeping an independent set in the graph of row configurations
  gives a joint cover by deleting all other rows. With a proper
  coloring using $l$ colors, the heaviest color class keeps at
  least $M/l$ incidences. Components of size at most $l$ supply
  such a coloring. For simple half-six-free input of mass $M$ and
  positive budgets at most $M$, this gives an indexed
  output-average witness of mass at least $M/(392l)$ within the
  two original budgets.
  [Joint cover from an independent set](OnlineReachabilityPreservers/HalfSixMotifColorRepair.lean#L25) · [Coloring from component size](OnlineReachabilityPreservers/HalfSixMotifColorRepair.lean#L92) · [Indexed output-average witness](OnlineReachabilityPreservers/HalfSixMotifColorRepair.lean#L121)

  The construction with two shared vertices in each reversal block can
  have a complete graph of row configurations on $p$ rows even
  under half-bridge exclusion at every cutoff. For $p$ at least
  two, retaining whole rows with unique intersections keeps at
  most a $1/p$ fraction of the original mass. Deleting one
  incidence within each reversal block instead gives unique
  intersections and safe triangle intervals. This retains exactly
  three quarters of the original mass and attains the largest
  mass among sublist repairs with unique intersections.
  [Unbounded color requirement](OnlineReachabilityPreservers/HalfSixMotifColorRepair.lean#L154) · [Whole-row retention limit](OnlineReachabilityPreservers/HalfBridgeReversalGraphs.lean#L667) · [Optimal within-row repair](OnlineReachabilityPreservers/HalfSixMotifColorRepair.lean#L187)

  For any positive block width $w$, choose one pivot index for all
  blocks. The lower row keeps labels at or below the pivot and the
  upper row keeps labels at or above it. The repair retains the optimal
  $w+1$ of $2w$ incidences per block with unique intersections and safe
  triangle intervals. Choosing the midpoint keeps at least half the
  incidences in every row. For regular reversal graphs, the exact
  original row length and the retained vertex degrees of one or two
  give all four factor-four caps at the original averages. The
  midpoint repair uses the original labels. It excludes half bridges
  at every cutoff and preserves full exclusion at any cutoff where the
  original rows satisfy it.
  [Exact row length by graph degree](OnlineReachabilityPreservers/HalfBridgeReversalGraphs.lean#L595) · [Optimal repair at any block width](OnlineReachabilityPreservers/HalfSixMotifColorRepair.lean#L208) · [Midpoint retention on every row](OnlineReachabilityPreservers/HalfBridgeReversalGraphs.lean#L883) · [Original-average caps for regular reversal graphs](OnlineReachabilityPreservers/HalfSixMotifColorRepair.lean#L230)

- If the bipartite graph of original incidences has no six-cycle, color an
  incidence by whether it is the corner with the larger row and vertex
  indices in a rectangle. A diagonal joining the smaller and larger
  corners connects different colors because two
  consecutive diagonals would create a six-cycle. Keeping the heavier
  color repairs all pairwise intersections and retains at least half the
  incidences. Six-cycle exclusion also rules out the three-row bridges
  needed for the two interval conditions. The premise allows four-cycles,
  for example the two opposite lists on two vertices. With simple input
  excluding half-bridges through size six and positive budgets at most
  the mass, this yields all four output-average caps within both budgets
  at loss factor 784. With distinct nonempty input, the distinct nonempty
  version has loss factor 14112. The incidence coloring is from
  [Grósz, Methuku and Tompkins, Section 2](https://arxiv.org/abs/1708.05454).
  [Exact six-cycle hypothesis](OnlineReachabilityPreservers/HalfSixHexagonFreeRepair.lean#L26)
  · [Half-mass joint repair](OnlineReachabilityPreservers/HalfSixHexagonFreeRepair.lean#L147)
  · [Indexed cleaning](OnlineReachabilityPreservers/HalfSixHexagonFreeRepair.lean#L213)
  · [Distinct nonempty cleaning](OnlineReachabilityPreservers/HalfSixHexagonFreeRepair.lean#L235)
  · [Four-cycle example](OnlineReachabilityPreservers/HalfSixHexagonFreeRepair.lean#L255).

- Without an incidence six-cycle, every rectangle lies in a closed complete
  bipartite block with one side of size two. Two such blocks sharing an
  incidence coincide. In each block keep one shared pivot on the larger
  side and split the remaining labels as evenly as possible between the
  two labels on the smaller side, keeping one incidence for each
  nonpivot label. The block loses exactly one fewer incidence than the
  size of its larger side. For simple input paths, the disjoint deletions
  leave each pair of paths with at most one common vertex and retain at
  least half of every path length and every vertex degree. If every original
  length and degree lies between half and four times its own original
  average, the same repair meets all four original-average caps. This
  includes biregular input. The repair preserves both bridge exclusions
  at every cutoff where they originally hold and keeps the original
  budgets.
  [Closed blocks](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L309)
  · [Disjointness](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L387)
  · [Block deletion](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L551)
  · [Simultaneous half retention](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L917)
  · [Original-average caps](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L990)
  · [Biregular case](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L1050).

  The same repair attains the largest retained incidence count among
  order-preserving sublists with unique pairwise intersections. In a
  block with two rows, two untouched columns would form a surviving
  rectangle. Every feasible deletion therefore pays for all but one
  column, and the transposed bound applies to a block with two columns.
  The blocks are incidence-disjoint, so these costs add.
  [Block lower bound](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L633)
  · [Minimum rectangle deletion](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L776)
  · [Maximum-mass balanced sublists](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L899).

  The repair and its optimality need only the closed-block condition.
  Every repeated intersection must belong to a complete bipartite
  block with one side of size two, and every rectangle sharing an
  incidence with a block must lie entirely inside it. This holds
  whenever every path uses at most two distinct vertices. For simple
  paths, the pointwise half retention, original-average bounds under
  the same initial degree and length bounds, and biregular case all
  extend to this condition. The five
  paths $(0,1)$, $(1,0)$, $(1,2)$, $(2,3)$, and $(3,1)$ exclude full
  bridges at every size. Their incidence graph has a six-cycle and a
  repeated intersection. The optimal repair keeps nine of ten
  incidences.
  [Closed-block condition](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L176)
  · [At most two vertices per path](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L341)
  · [Minimum deletion](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L655)
  · [Maximum retention](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L832)
  · [Original-average caps](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L936)
  · [Biregular case](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L1012)
  · [Six-cycle example and exact optimum](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L1091).

  Equivalently, every pair of rectangles sharing an incidence must
  use the same pair of paths or the same pair of vertices. If this
  fails in a half-two-free system, the two rectangles give a full
  three-bridge or a directed triangle whose comparisons use three
  distinct paths. Excluding both configurations ensures the
  closed-block condition. The half-two condition together with
  exclusion of all directed comparison triangles also suffices,
  even when full three-bridges are present. The simple paths
  $(1,0)$, $(0,1,2)$, and $(2,1)$ exclude full bridges at every size,
  but their two rectangles share only the incidence of vertex $1$
  on the middle path.
  [Exact shared-incidence test](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L335)
  · [Mixed rectangles give a bridge or triangle](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L1188)
  · [Full-three and triangle exclusions](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L1219)
  · [No directed comparison triangle](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L1240)
  · [Full-bridge-free counterexample to the condition](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L1167).

  If the original rows also satisfy both triangle interval tests,
  the closed-block repair preserves those tests and retains at least
  half the input mass $M$. For simple half-six-free input with positive
  budgets at most $M$, the indexed output-average cleaner keeps at
  least $M/784$ within both budgets and preserves half-six exclusion.
  Under the same block, interval, exclusion, and positivity conditions,
  distinct nonempty simple input with $M$ at least the vertex budget
  gives distinct nonempty half-six-free output within both budgets
  retaining at least $M/14112$.
  [Interval-safe half-mass repair](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L1264)
  · [Indexed output-average witness](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L1284)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixHexagonBlocks.lean#L1301).

  For arbitrary rectangles, mark each shared incidence where the
  two rectangles have different path pairs and different vertex
  pairs. Deleting the marked incidences leaves a closed-block
  cover. If the original paths are simple and $C$ incidences are
  marked, this costs exactly $C$ of the original mass $M$. The
  subsequent block repair keeps at least $(M-C)/2$ and leaves
  every pair of paths sharing at most one vertex. Its pointwise
  half retention uses the lengths and degrees after the first
  deletion. With $M$ at most $r(M-C)$, both input interval tests,
  and input half-six exclusion, the output-average loss factors
  are $784r$ for indexed simple input with positive budgets at
  most $M$ and $14112r$ for distinct nonempty simple input with
  positive budgets and $M$ at least the vertex budget. Both
  conclusions preserve half-six exclusion and stay within both
  original budgets. For the paths $(1,0,2)$, $(2,0,3)$, and $(3,0,1)$, there are
  no full bridges at any cutoff. The first deletion removes all
  three occurrences of vertex $0$, whereas deleting it from only
  the first path already gives a closed-block cover.
  [Closed blocks after deletion](OnlineReachabilityPreservers/HalfSixMixedRectangleErasure.lean#L54)
  · [Exact first loss](OnlineReachabilityPreservers/HalfSixMixedRectangleErasure.lean#L70)
  · [Retention after both steps](OnlineReachabilityPreservers/HalfSixMixedRectangleErasure.lean#L85)
  · [Indexed output-average witness](OnlineReachabilityPreservers/HalfSixMixedRectangleErasure.lean#L140)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixMixedRectangleErasure.lean#L159)
  · [Full-bridge-free example](OnlineReachabilityPreservers/HalfSixMixedRectangleErasure.lean#L254).

  An arbitrary deletion leaves closed blocks exactly when it hits
  each seven-incidence union of rectangles with different path pairs
  and different vertex pairs meeting at one incidence. A single mask
  can hit these unions and the two triangle interval obstructions.
  For simple input of mass $M$, let $C$ count the occupied incidences
  removed by the mask. If $M$ is at most $r(M-C)$, multiplying the
  next repair's retained mass by $2r$ gives at least $M$, and the
  repaired rows satisfy both interval tests. For half-six-free input
  with positive budgets at most $M$, the indexed cleaner retains
  at least $M/(784r)$. For distinct nonempty simple half-six-free
  input with positive budgets and $M$ at least the vertex budget,
  distinct nonempty output retains at least $M/(14112r)$. Both
  cleaners stay within the original budgets and preserve half-six
  exclusion. The mask supplies the interval cover, so the original
  rows may fail the interval tests.
  A six-path example excludes half-bridges at every size and has
  both a mixed rectangle union and a backward terminal pattern.
  One deletion out of thirteen incidences fixes both conditions
  and leaves one rectangle. Hitting every rectangle and meeting
  both interval tests in the first deletion requires at least
  two occupied incidences on that example.
  [Exact first deletion criterion](OnlineReachabilityPreservers/HalfSixMixedRectangleCover.lean#L36)
  · [One cover and interval-safe repair](OnlineReachabilityPreservers/HalfSixMixedRectangleCover.lean#L75)
  · [Indexed output-average witness](OnlineReachabilityPreservers/HalfSixMixedRectangleCover.lean#L110)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/HalfSixMixedRectangleCover.lean#L132)
  · [One-deletion example and lower bound](OnlineReachabilityPreservers/HalfSixMixedRectangleCover.lean#L323).

  Count the distinct incidence sets for the mixed rectangle unions,
  backward terminal patterns, and return interval overlaps. A deletion
  meets both tests exactly when it meets each of these sets. Each set
  contains at least six incidences. If there are $E$ distinct sets
  and $M$ occupied incidences, there exists a common deletion of size
  $C$ with $11C\le5E+M$. In simple input, $M$ is the total path length,
  so $10E\le9M$ suffices to keep at least $M/2$ after the first
  deletion. For simple half-six-free input with positive budgets at
  most $M$, the indexed cleaner retains at least $M/1568$. With
  distinct nonempty simple half-six-free input, positive budgets,
  and $M$ at least the vertex budget, the distinct nonempty cleaner
  retains at least $M/28224$. Both cleaners stay within both budgets,
  preserve half-six exclusion, and meet the caps at their output averages.
  [Finite hitting bound](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L13)
  · [Exact pattern test](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L300)
  · [Common deletion bound](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L326)
  · [Half-mass first deletion](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L340)
  · [Indexed cleaner](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L354)
  · [Distinct nonempty cleaner](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L371).

  These pattern counts can grow quadratically even when a single
  deletion meets both tests. Use the increasing row $(0,1,\ldots,m)$
  followed by the rows $(j,0)$ in increasing order of $j=1,\ldots,m$.
  This family has $3m+1$ incidences, excludes half-bridges at every
  cutoff, and yields at least $\binom{m}{2}$ distinct rectangle unions.
  Deleting the occurrence of $0$ on the increasing row meets every
  union. The rows contain no directed triangle on three distinct
  paths, so both triangle interval tests also hold. In particular,
  no constant multiple of the input mass bounds the raw number of
  patterns for all half-bridge-free inputs.
  [The family and its one-deletion cover](OnlineReachabilityPreservers/HalfSixJointPatternStars.lean#L201)
  · [Unbounded pattern count per incidence](OnlineReachabilityPreservers/HalfSixJointPatternStars.lean#L224).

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
  and preserve half-six exclusion. The star examples above have no
  interval patterns despite an unbounded joint pattern count per incidence.
  [Exact interval cover test](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L434)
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
  [Exact paired supports](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L501)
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
  [Exact sublist rule](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L647)
  · [Exact support pairs after erasure](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L665)
  · [Exact patterns after erasure](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L684)
  · [Exact condition for preserving the census](OnlineReachabilityPreservers/HalfSixFocusedIntervalRanks.lean#L312)
  · [Pattern preservation on corner rows](OnlineReachabilityPreservers/HalfSixFocusedIntervalRanks.lean#L344)
  · [Erasure at vertices occurring on one row](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L714).

  Within each actual interval obstruction, a corner has another corner
  on its row and another at its vertex. The incidence 2-core therefore
  contains all obstruction corners. It is obtained by repeatedly removing
  an occupied cell whose row or vertex has no other cell, without
  enumerating the obstructions. Charge each removed cell to an endpoint
  that becomes empty. Keeping the core as ordered subrows preserves the
  exact interval support pairs and loses at most \(n+p\) incidences for
  simple input with \(n\) available labels and \(p\) rows.
  [Other corners in the same obstruction](OnlineReachabilityPreservers/HalfSixJointPatternCount.lean#L783)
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
  For half exclusion through four, the number of opposite links \(E\)
  satisfies \(4E^2\le n^2(n-1)\). If \(M^2\ge16n^2(n-1)\) and the
  incidence mass \(M\) is at least both positive budgets, the cleaned
  family meets all four original-average caps within both budgets and
  retains at least \(M/32\). This holds at the unrestricted half-four
  maximum when \(p^2\ge16n^2(n-1)\).
  [Link count](OnlineReachabilityPreservers/OppositeLinkForest.lean#L877)
  · [Cleaning at large path budgets](OnlineReachabilityPreservers/ContiguousHalfCleaning.lean#L393).
  Taking both orientations of each edge as two-vertex paths realizes
  every graph of girth greater than four as an opposite-link graph of
  a half-four-free family. The paths have four incidences per graph edge.
  [Dart construction](OnlineReachabilityPreservers/OppositeLinkForest.lean#L1041).
  Point and line incidence over a finite prime field gives such systems
  with more opposite links than any fixed multiple of the vertex count.
  [Finite field construction](OnlineReachabilityPreservers/OppositeLinkDensity.lean#L120).
  It suffices to count the opposite links inside a later nested reversal.
  Deleting their starting incidences removes every such reversal. For
  simple half-four-free paths with mass \(M\) at least both positive
  budgets, a subset of at most \(M/8\) nested links gives a cleaned family
  with at least \(M/32\), both budgets, and all four original-average caps.
  [Cleaning with few nested links](OnlineReachabilityPreservers/NestedOppositeCleaning.lean#L147).
  The [post-split repair](OnlineReachabilityPreservers/ContiguousHalfCleaning.lean#L443)
  marks the starting incidence of each inner step in a nested reversal
  that survives the width cuts. [Trimming full blocks first](OnlineReachabilityPreservers/FrozenBlockTrimming.lean#L153)
  gives both original budgets, all four caps, and retention at least \(M/12\)
  if at most \(M/4\) incidences are marked.
  The [marked count](OnlineReachabilityPreservers/ActiveNestedCutCounting.lean#L58)
  is at most the sum of the lengths minus one, truncated at zero, over
  the non-first blocks. The [same cleaning guarantee](OnlineReachabilityPreservers/FrozenBlockTrimming.lean#L177)
  follows when this sum is at most \(M/4\).
  A [73-incidence example](OnlineReachabilityPreservers/AverageSplitAudit.lean#L430)
  marks at least 19 starts at the prescribed widths. The same family
  [has a clean witness](OnlineReachabilityPreservers/AverageSplitAudit.lean#L447)
  from the low-mass construction.
- A [common vertex partition with clipping](OnlineReachabilityPreservers/ClippedVertexPartitions.lean#L127)
  bounds the loss by the number of ordered vertex pairs on the selected
  paths divided by \(q(4L-2)\), where \(q\) is the number of parts and
  \(L\) is the path cap. Every bridge stays within one part. With room
  for all path pieces and enough mass after clipping, the
  [frozen cleaning theorem](OnlineReachabilityPreservers/ClippedVertexPartitions.lean#L199)
  attains both budgets and all four caps with at least \(M/16\).
- A color may depend on both the path and the vertex of an incidence.
  Giving each row piece and vertex copy its color
  [preserves both bridge exclusions](OnlineReachabilityPreservers/IncidenceColorCleaning.lean#L45)
  at every cutoff. If the colored pieces meet the upper caps and their
  occupied supports fit within four thirds of each original budget,
  [the frozen witness](OnlineReachabilityPreservers/IncidenceColorCleaning.lean#L213)
  fits both budgets, meets all four caps and retains at least \(M/16\).
  A [64-vertex example](OnlineReachabilityPreservers/IncidenceColorBudgetAudit.lean#L249)
  excludes full bridges through size two and admits no coloring of all its
  incidences meeting these support bounds and the original upper length cap.
  A [separate frozen witness](OnlineReachabilityPreservers/IncidenceColorBudgetAudit.lean#L261)
  meets both original budgets and all four caps for the same example.
  A [two-layer family](OnlineReachabilityPreservers/LayeredIncidenceColorAudit.lean#L91)
  on 128 vertices respects one vertex order and excludes half-bridges
  at every cutoff. It also
  [obstructs the coloring criterion](OnlineReachabilityPreservers/LayeredIncidenceColorAudit.lean#L274)
  at its original upper length cap. A different family supplies the
  [frozen witness](OnlineReachabilityPreservers/LayeredIncidenceColorAudit.lean#L287)
  for its original counts and mass.
- Given half exclusion through size three, [vertex copies for reversed intersections](OnlineReachabilityPreservers/ReverseIntersectionCopies.lean#L123)
  retain every incidence and make intersections unique. They preserve
  full exclusion at every cutoff and half exclusion through size four.
  When at most one sixteenth of the vertices have an outgoing reverse
  partner, [frozen cleaning](OnlineReachabilityPreservers/ReverseIntersectionCopies.lean#L299)
  keeps the input's exclusion at cutoff four in either mode or at full
  cutoff six. It retains at least \(M/16\) within both original budgets and
  all four caps for positive budgets and mass at least both counts. A broader
  [support condition](OnlineReachabilityPreservers/ReverseIntersectionCopies.lean#L233)
  uses the actual number of occupied vertex copies.
- [Quadratic trimming](OnlineReachabilityPreservers/FrozenQuadraticTrimming.lean#L225)
  works on a subsystem within the original budgets that carries at least
  nine sixteenths of the original mass and whose original-width splits
  preserve the chosen bridge exclusion. It keeps every nonfinal block
  and trims among the final blocks in each dimension. It retains at least
  \(M/104\) with both budgets and all four caps. Selecting the heaviest vertex
  copies before splitting gives this guarantee when at most
  [seven ninths of the vertices have outgoing reverse partners](OnlineReachabilityPreservers/FrozenQuadraticTrimming.lean#L353).
  This version preserves the matching input exclusion at cutoff four in
  either mode or at full cutoff six.
- [Cleaning with disjoint reverse partners](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L207)
  covers simple paths whose reversed comparisons are confined to disjoint
  pairs of paths. For positive budgets and mass at least both counts,
  the witness retains at least \(M/104\) within both original budgets and
  all four original-average caps, with the same exclusion at cutoff four
  in either mode or at full cutoff six. The proof selects the heavier
  path of each pair and, when needed, uses the
  [width splits with half the path budget](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L98).
  The [two-class theorem](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L323)
  gives the same guarantee whenever the paths can be partitioned into
  two classes and every reversed comparison crosses between classes.
- At the same cutoffs, a repaired two-class partition may delete up to
  \(M/24\) incidences. Alternatively, one subfamily with unique intersections
  suffices if rowwise shortening retains at least \(13M/24\). Each condition
  gives a witness with at least \(M/288\), both original budgets and all four
  original-average caps. Opposite-intersection pruning meets the second
  condition when there are at most \(11M/24\) opposite links.
  [Repaired classes](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L529)
  · [Unique sublists](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L566)
  · [Opposite-link bound](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L582).
- At half cutoff five, a repair can delete up to \(M/7\) incidences
  if it makes every remaining reversed comparison cross a partition into
  two row classes. The witness retains at least \(M/288\) and meets both
  budgets and all four starting-average caps. The same bound applies to
  the filter that removes the later vertex in the earlier row of a
  same-class reversal.
  [Two repaired classes](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L770)
  · [Direct deletion test](OnlineReachabilityPreservers/FrozenMatchedPartners.lean#L903).
  For distinct nonempty input rows, the witness can also be chosen
  distinct and nonempty. Bipartiteness of the graph on row labels that
  joins reversing rows gives the two classes without erasing incidences.
  This includes forests of row reversals.
  [Literal two-class witness](OnlineReachabilityPreservers/LiteralFrozenHalfFive.lean#L14)
  · [Bipartite reversal graph](OnlineReachabilityPreservers/LiteralFrozenHalfFive.lean#L53).
  The graph of row reversals can be arbitrary under all-size half-bridge exclusion.
  Five distinct nonempty rows give a pentagon in this graph while excluding
  full bridges at every size. Every assignment of two classes has a reversed
  comparison in one class.
  [Row graph construction](OnlineReachabilityPreservers/HalfBridgeReversalGraphs.lean#L190)
  · [Pentagon with no full bridge](OnlineReachabilityPreservers/HalfBridgeRowPentagon.lean#L68)
  · [Same-class reversal](OnlineReachabilityPreservers/HalfBridgeRowPentagon.lean#L37).

  The six-sevenths repair can also fail at arbitrarily high density.
  For any prescribed half cutoff, a large-girth incidence graph joins
  triangle blocks while keeping every short bridge inside one block of
  three rows. Each class assignment puts the endpoints of at least one
  reversed block together in each triangle. Removing their reversals
  costs at least \(c-1\) out of \(6c\) incidences there.
  With \(c\ge 8\), every two-class sublist repair retains less than \(6M/7\).
  The general existence of a cleaned witness at half cutoff five
  remains open.
  [Dense repair obstruction](OnlineReachabilityPreservers/HalfBridgeDenseRepairObstruction.lean#L50).

  With complete row graphs in place of triangles, the repair can
  retain at most \((3m+1)M/(4m)\) for every integer \(m\ge2\),
  at any finite half cutoff and any prescribed starting density.
  [Retention near three quarters](OnlineReachabilityPreservers/HalfBridgeCompleteGluing.lean#L243).

- At half cutoff four and full cutoffs four and six, the
  [large path-budget theorem](OnlineReachabilityPreservers/FrozenManyRows.lean#L39)
  starts from the unrestricted maximum when \(n(n-1)\le66p\).
  Such a maximizing family has nonempty rows and average length at most
  twelve. Opposite-intersection pruning then gives a cleaned witness with
  \(M/288\), both budgets, and all four original-average caps.
- For positive budgets, the [clipping theorem](OnlineReachabilityPreservers/FrozenClippingBudgets.lean)
  gives both original budgets, all four caps and at least \(M/104\) of the
  unrestricted maximum when \(p\le227\) or \(n(n-1)\le235p\). It applies at
  every full cutoff of at least two and at half cutoffs two through four.
  The ordered-pair budget bounds the mass deleted by clipping, so this
  proof only needs to split vertices.
- For positive budgets with either \(n\le157\) or \(p\le156\), [clipping both dimensions](OnlineReachabilityPreservers/FrozenDegreeClipping.lean)
  gives a cleaned witness of mass at least \(M/104\) with both original
  budgets and all four original-average caps at
  every full or half cutoff of at least two. In the dense branch at
  cutoff three or higher, both length and degree clipping use rowwise
  deletions, which preserve the original arrival order.
- For simple input admissible at a full or half cutoff of at least three,
  suppose \(n\le160\) or \(p\le159\) and both budgets are positive and
  at most \(M\). Half-mass clipping gives \(M/8\) within both original
  budgets and all four original-average caps. The indexed and feasible
  literal extremal statements start from their respective exact-count maxima.
  [Indexed cleaning theorem](OnlineReachabilityPreservers/FrozenCappedSubrowMargin.lean#L111)
  · [Literal cleaning theorem](OnlineReachabilityPreservers/FrozenCappedSubrowMargin.lean#L150)
  · [Indexed extremum](OnlineReachabilityPreservers/FrozenCappedSubrowMargin.lean#L167)
  · [Literal extremum](OnlineReachabilityPreservers/FrozenCappedSubrowMargin.lean#L182).
- For simple input in either bridge convention with both positive budgets
  at most \(M\), [capped subrows retaining half the input mass](OnlineReachabilityPreservers/FrozenCappedSubrowMargin.lean#L13)
  give both original budgets, all four original-average caps, and
  \(M/8\) at the same cutoff. For [successive length and degree clipping](OnlineReachabilityPreservers/FrozenCappedSubrowMargin.lean#L49),
  count the remaining degree excess only after truncating the rows.
  A combined loss of at most \(M/2\) suffices. The literal theorem
  applies to distinct nonempty simple input at cutoffs of at least two.
  [Distinct nonempty witness](OnlineReachabilityPreservers/FrozenCappedSubrowMargin.lean#L87).
- A [distinct nonempty example](OnlineReachabilityPreservers/FrozenClippingMarginAudit.lean#L373)
  reaches the half-mass equality at the original widths. Counting
  degree excess before shortening the rows overstates the remaining degree loss by one.
  A [dense family at any prescribed full cutoff](OnlineReachabilityPreservers/FrozenClippingMarginAudit.lean#L210)
  has mass \(135N\), exact widths 67, and a length loss of \(61N\).
  The remaining degree excess is zero. Measured before truncation,
  the degree excess is also \(61N\).
- The [ordered-pair clipping certificate](OnlineReachabilityPreservers/FrozenClippingMomentCleaning.lean#L35)
  uses the exact original widths and the mass after shortening the rows.
  At cutoff at least three in either bridge convention, the
  [budget-only test](OnlineReachabilityPreservers/FrozenClippingMomentCleaning.lean#L133)
  \(8np(2n+p)\le59(8\max(n,p))^2\) gives \(M/8\), both original budgets,
  and all four original-average caps for simple input with positive budgets
  at most \(M\). In particular, it covers \(n\le236\) with \(2n\le p\),
  or \(p\le188\) with \(2p\le n\). The
  [aspect-ratio bound](OnlineReachabilityPreservers/FrozenClippingMomentCleaning.lean#L161)
  gives the allowance for any positive integer lower bound on the ratio.
  For distinct nonempty simple input, the
  [literal witness](OnlineReachabilityPreservers/FrozenClippingMomentCleaning.lean#L204)
  is also distinct and nonempty.
- Degree-first clipping measures the length excess after the degree clip.
  The [smaller of the two exact losses](OnlineReachabilityPreservers/FrozenClippingOrderCleaning.lean#L51)
  can certify the same original caps whenever it is at most half the mass.
  This applies at any cutoff in either bridge convention to simple input
  with positive budgets at most the mass. The
  [literal witness](OnlineReachabilityPreservers/FrozenClippingOrderCleaning.lean#L81)
  applies to distinct nonempty simple input at cutoff at least two.
  Two [literal examples](OnlineReachabilityPreservers/FrozenClippingOrderAudit.lean#L69)
  with full exclusion at every size show that either order can meet the
  half-mass test while the other fails.
- At the original widths, a [smaller admissible family](OnlineReachabilityPreservers/FrozenLocalizedClipping.lean#L13)
  can give the same \(M/8\) guarantee when its mass strictly exceeds
  the exact sequential clipping loss plus the rounded lower-cap
  charges on its own support. At a full or half cutoff of at least three, an
  [induced rectangle](OnlineReachabilityPreservers/FrozenLocalizedClipping.lean#L115)
  can certify this with ordered-pair counts on the rectangle. The
  [literal version](OnlineReachabilityPreservers/FrozenLocalizedClipping.lean#L189)
  gives distinct nonempty output for distinct nonempty simple input.
- On a [dense literal family](OnlineReachabilityPreservers/FrozenClippingMarginAudit.lean#L264),
  either global clipping order loses more than half the mass. The
  regular core has positive local margin at the original widths, and
  the localized theorem gives a distinct nonempty witness at the same
  prescribed full cutoff of at least two, within both original budgets
  and all four original-average caps.
  A [finite rectangle](OnlineReachabilityPreservers/FrozenClippingMarginAudit.lean#L394)
  also shows why the paired moment criterion uses the mass after shortening.
- For simple admissible input whose row and vertex parts agree on every
  incidence, fix a reference mass \(M\) at least the input mass and both
  positive original budgets. Suppose the input obeys the upper caps at
  that reference and every part fits both budgets. An
  [aggregate rounded charge](OnlineReachabilityPreservers/FrozenCappedComponents.lean#L11)
  below the input mass gives an original-average witness retaining at
  least \(M/8\). When \(M\) is the original mass, [shared partitions of
  the original labels and rows](OnlineReachabilityPreservers/FrozenCappedComponents.lean#L68)
  meet that charge condition if each total occupied copy count is at
  most twice its original budget and the pieces obey the original upper
  caps. A [distinct nonempty version](OnlineReachabilityPreservers/FrozenCappedComponents.lean#L134)
  uses distinct nonempty simple input at cutoff at least two.
- With positive budgets, [a squared-mass bound](OnlineReachabilityPreservers/FrozenUnbalancedBudgets.lean)
  gives a witness excluding full bridges at every size and keeping at
  least \(M/8\) of the unrestricted maximum, both original budgets, and
  all four original-average caps. This holds in both modes when
  \(n(n-1)\le28p\) and the input cutoff is at least two, or when
  \(p(p-1)\le40n\) and the input cutoff is at least three.
- In half mode at input cutoff at least three, [degree-three grids](OnlineReachabilityPreservers/HalfGridCleaning.lean)
  extend the \(M/8\) guarantee to positive budgets with \(p\le n\)
  and \(p(p-1)\le108n\). A single witness meets both original budgets
  and all four original-average caps and excludes every half-bridge.
  Horizontal paths arrive before the two directions of each column.
- The [grid in arbitrary dimension](OnlineReachabilityPreservers/AxisGridCleaning.lean)
  has \(d+1\) paths through each vertex in \(d\) dimensions. For
  positive budgets and mass \(M\ge\max(2n,p)\), it gives an \(M/8\)
  witness with both budgets and all four original caps when a block
  of the prescribed width and dimension fits. One witness excludes
  half-bridges of every size. The statement map gives the two
  explicit budget inequalities.
- The [finite-budget cases](OnlineReachabilityPreservers/FrozenBoundaryCases.lean)
  package the original caps at the unrestricted maximum through cutoff
  three in either mode, with a witness of mass at least \(M/16\).
  A full cutoff of at least \(\min(n,p)\) covers every bridge size and
  gives the all-size witness of mass at least \(M/40\) for positive
  budgets. An empty budget or cutoff below two admits the full \(np\)
  incidence mass in the indexed convention.
- [Half-four cleaning](OnlineReachabilityPreservers/FrozenHalfFourCleaning.lean)
  proves the original-average conclusion of Lemma 23 at cutoff four for
  arbitrary indexed simple paths. With positive budgets and mass \(M\)
  at least both budgets, the witness retains at least \(M/5000\) and at
  most \(M\), fits both original budgets, and meets all four original caps.
  It applies at the unrestricted maximum. The proof handles the
  conflicts left by contiguous path cuts before splitting vertices.
- [Full-six cleaning](OnlineReachabilityPreservers/FrozenFullSixCleaning.lean)
  gives both original budgets, all four caps, and retention at least
  \(M/5000\) at the unrestricted full cutoff-six maximum. The proof handles
  reversed comparisons across contiguous pieces using an independent set
  of incidences. Each incidence has at most one incoming and one outgoing
  conflict, and an independent set may have to omit two vertices of a triangle.
- A contiguous split preserves full exclusion through size seven
  when opposite steps stay on one piece and no two-step return through
  distinct other parents crosses two pieces against their common
  parent's order. The existing seven-vertex example passes the first
  test and has the two-step return \(3\to4\to0\) across its split.
  [Seven-bridge lift](OnlineReachabilityPreservers/CyclicSplits.lean#L383) · [Preservation through seven](OnlineReachabilityPreservers/CyclicSplits.lean#L506) · [Two-step return in the example](OnlineReachabilityPreservers/UniqueSplitAudit.lean#L92).
- The same two conditions also preserve full exclusion through seven
  for disjoint pieces that interleave. For simple full-seven-free rows
  of mass \(M\) at least both positive budgets, test for returns of at
  most two edges on the actual pieces after the standard degree and
  path splits. If the test passes, the frozen witness retains at least
  \(M/16\) with both original budgets and all four caps.
  [Lift allowing interleaved pieces](OnlineReachabilityPreservers/CyclicSplits.lean#L698) · [Two-step width test](OnlineReachabilityPreservers/FullSevenWidthCleaning.lean#L39) · [Full-seven frozen witness](OnlineReachabilityPreservers/FullSevenWidthCleaning.lean#L66).
- The same split preserves full exclusion through eight when it also
  forbids crossed three-step returns on three distinct other parents.
  For opposite cyclic slots, at least one of the two gaps avoids the
  river slot and therefore has three forward comparisons.
  [Three-step condition](OnlineReachabilityPreservers/CyclicSplits.lean#L750) · [Size-eight lift](OnlineReachabilityPreservers/CyclicSplits.lean#L781) · [Preservation through eight](OnlineReachabilityPreservers/CyclicSplits.lean#L848).
- An eight-vertex family with unique intersections excludes full
  bridges at every size. Splitting the four-vertex row at its
  midpoint passes the radius-two test on the resulting pieces and
  creates a full eight-bridge. The crossed return has three steps.
  [Original exclusion](OnlineReachabilityPreservers/FullEightSplitAudit.lean#L34) · [Radius-two test](OnlineReachabilityPreservers/FullEightSplitAudit.lean#L65) · [Crossed return](OnlineReachabilityPreservers/FullEightSplitAudit.lean#L73) · [Created bridge](OnlineReachabilityPreservers/FullEightSplitAudit.lean#L84).
- For every full cutoff \(k\ge7\), a return radius of \(k-5\)
  suffices for disjoint order-preserving pieces. The minimum
  linear gap between slots with a repeated parent uses only
  forward steps on distinct other parents. For simple input
  excluding full bridges through \(k\) with mass \(M\) at least
  both positive budgets, passing the test on the standard degree
  and path pieces gives a frozen \(M/16\) witness with both budgets
  and all four caps. The literal version also keeps the rows distinct
  and nonempty.
  [The minimum-gap proof](OnlineReachabilityPreservers/CyclicSplits.lean#L919) · [The graph certificate](OnlineReachabilityPreservers/FullReturnRadius.lean#L28) · [Indexed witness](OnlineReachabilityPreservers/FullReturnRadius.lean#L67) · [Literal witness](OnlineReachabilityPreservers/FullReturnRadius.lean#L89).
- At the same radius \(k-5\), group the endpoints of each comparison
  with a backward return. Assume simple input excluding full
  bridges through \(k\ge7\), with mass \(M\) at least both positive
  budgets. If all groups fit the original path width, packing and
  trimming give a frozen indexed \(M/4\) witness. The test can use either the
  original rows or the standard degree copies. Feasible literal
  input gives \(M/8\) under the original-row test. Both witnesses
  preserve full exclusion through \(k\), both budgets and all four caps.
  [Group packing](OnlineReachabilityPreservers/FullReturnGroupedCleaning.lean#L14) · [Copied rows](OnlineReachabilityPreservers/FullReturnGroupedCleaning.lean#L39) · [Original rows](OnlineReachabilityPreservers/FullReturnGroupedCleaning.lean#L61) · [Literal witness](OnlineReachabilityPreservers/FullReturnGroupedCleaning.lean#L76).
- If a simple family excludes full bridges through \(k\ge3\) and \(t\) rows
  cover its occurring vertices, its incidence mass is at most \(tp+2n\). Assign each
  occurring vertex to one covering row and count the consecutive comparisons
  in each part. If at most six rows suffice and the mass reaches both positive
  budgets, a frozen witness retains at least \(M/8\) at the original cutoff
  within both budgets and all four original-average caps. The literal witness
  has distinct nonempty rows for feasible distinct nonempty input.
  [Mass bound](OnlineReachabilityPreservers/FullCoveringRow.lean#L293)
  · [Indexed witness](OnlineReachabilityPreservers/FullCoveringRow.lean#L339)
  · [Literal witness](OnlineReachabilityPreservers/FullCoveringRow.lean#L372).
- A simple family excluding half bridges through \(k\ge3\) has the same
  mass bound \(tp+2n\) if its vertices have their first occurrences on
  \(t\) rows. With at most six such rows and mass at least both positive
  budgets, a frozen witness retains \(M/8\) or more with full exclusion
  through any chosen output cutoff. The indexed and feasible literal
  witnesses fit both budgets and all four original-average caps.
  [First-occurrence mass bound](OnlineReachabilityPreservers/FullCoveringRow.lean#L303)
  · [Indexed witness](OnlineReachabilityPreservers/FullCoveringRow.lean#L406)
  · [Literal witness](OnlineReachabilityPreservers/FullCoveringRow.lean#L451).
- In either cover construction, let \(A\) count one for each row and
  assigned vertex set that it meets. The mass is at most \(A+2n\). If
  \(A+2n\le8\max(n,p)\) and the mass reaches both positive budgets, the
  same \(M/8\) frozen witnesses follow under the respective bridge exclusion
  and cover conditions. This includes any number of covering rows when
  each row meets at most six assigned sets.
  [Full mass bound](OnlineReachabilityPreservers/FullCoveringRow.lean#L264)
  · [Half mass bound](OnlineReachabilityPreservers/FullCoveringRow.lean#L277)
  · [Full-input cleaning](OnlineReachabilityPreservers/FullCoveringRow.lean#L322)
  · [Half-input cleaning](OnlineReachabilityPreservers/FullCoveringRow.lean#L388).
- For simple input excluding half or full bridges through \(k\ge3\) with
  a positive path budget, keep every first occurrence. On each other row,
  keep at most one vertex from each group whose first occurrence is on an
  earlier row. These sublists preserve the chosen exclusion through \(k\) and
  lose at most \(n\) incidences in total. Every used vertex remains on its
  original first row.
  [First occurrences](OnlineReachabilityPreservers/FirstOccurrenceTrimming.lean#L11)
  · [Half-input trimming](OnlineReachabilityPreservers/FirstOccurrenceTrimming.lean#L45)
  · [Full-input trimming](OnlineReachabilityPreservers/FirstOccurrenceTrimming.lean#L179).
- Suppose simple half-five-free input has positive budgets and mass at least
  both budgets. If every comparison that occurs in reverse on another row
  has endpoints in the same first-occurrence group, the trimming leaves
  pairwise intersections of size at most one. Applying the original degree
  and path widths then gives a frozen \(M/32\) witness through half cutoff
  five within both budgets and all four caps. Feasible literal input has
  a distinct nonempty witness with the same bounds.
  [Unique intersections after trimming](OnlineReachabilityPreservers/FirstOccurrenceHalfFive.lean#L89)
  · [Indexed witness](OnlineReachabilityPreservers/FirstOccurrenceHalfFive.lean#L139)
  · [Literal witness](OnlineReachabilityPreservers/FirstOccurrenceHalfFive.lean#L177).
- For simple half-five-free input with positive budgets and mass at least
  both budgets, designate a set \(S\) of incidences meeting every opposite
  pair across first-occurrence groups. Trimming and deleting
  \(S\) give unique intersections and lose at most \(n+|S|\) incidences.
  Above the low-mass range \(M\le8\max(n,p)\), the budget \(8(n+|S|)\le M\)
  gives the frozen \(M/32\) witness at half cutoff five, within both original
  budgets and all four original-average caps. The feasible literal witness
  also has distinct nonempty rows.
  [Cover condition](OnlineReachabilityPreservers/FirstOccurrenceHalfFive.lean#L19)
  · [Unique intersections after deletion](OnlineReachabilityPreservers/FirstOccurrenceHalfFive.lean#L26)
  · [Indexed witness](OnlineReachabilityPreservers/FirstOccurrenceHalfFive.lean#L108)
  · [Literal witness](OnlineReachabilityPreservers/FirstOccurrenceHalfFive.lean#L158).
- For simple input excluding half bridges through \(k\ge3\), count the
  original links between neighboring common vertices that occur in opposite
  orders and belong to different first-occurrence groups. If that count is
  \(E\), first-occurrence trimming followed by opposite-intersection pruning
  loses at most \(n+E\) incidences, gives unique intersections and preserves
  the original half cutoff. This applies with a positive path budget.
  [Injection into original links](OnlineReachabilityPreservers/CrossGroupOppositeLinks.lean#L94)
  · [Sublists with unique intersections](OnlineReachabilityPreservers/CrossGroupOppositeLinks.lean#L148).
- For simple half-five-free input of mass at least both positive budgets,
  the cross-group link count also gives a frozen witness. For
  \(M>8\max(n,p)\), require \(24(n+E)\le11M\). The resulting family retains
  at least \(M/288\), fits both original budgets and meets all four caps at
  the original averages. The feasible literal witness is distinct and
  nonempty. The low-mass case needs no link bound.
  [Indexed witness](OnlineReachabilityPreservers/CrossGroupFrozenCleaning.lean#L14)
  · [Literal witness](OnlineReachabilityPreservers/CrossGroupFrozenCleaning.lean#L40).
- With twelve vertices, forty-three indexed rows and mass forty-eight,
  each occupied first-occurrence group is a singleton. Opposite comparisons
  cross two groups. The original family excludes every half bridge. Splitting
  degrees at the original factor-four width of sixteen creates a half-five
  bridge.
  [Original exclusion](OnlineReachabilityPreservers/FirstOccurrenceDegreeSplitAudit.lean#L62)
  · [Widths and first rows](OnlineReachabilityPreservers/FirstOccurrenceDegreeSplitAudit.lean#L89)
  · [Degree-split bridge](OnlineReachabilityPreservers/FirstOccurrenceDegreeSplitAudit.lean#L115).
- At every full cutoff \(k\ge7\), a covering disjoint split of an
  indexed family excluding all full bridges passes the \(k-6\) test.
  Its first crossed return has length \(k-5\) and the split creates
  a full \(k\)-bridge.
  [Original exclusion](OnlineReachabilityPreservers/FullReturnRadiusSharpness.lean#L138) · [Shorter test](OnlineReachabilityPreservers/FullReturnRadiusSharpness.lean#L381) · [Exact return](OnlineReachabilityPreservers/FullReturnRadiusSharpness.lean#L415) · [All cutoffs](OnlineReachabilityPreservers/FullReturnRadiusSharpness.lean#L452).
- Fix an order-preserving disjoint split of a family excluding full
  bridges through \(k\ge7\), with simple pieces. Cover each crossed return
  of at most \(k-5\) steps by an endpoint incidence on the parent pieces or
  an incidence used by a step. Erasing that cover removes all tested
  returns and preserves full exclusion through the same cutoff.
  [Exact deletion test](OnlineReachabilityPreservers/FullReturnIncidenceCover.lean#L30)
  · [Preservation theorem](OnlineReachabilityPreservers/FullReturnIncidenceCover.lean#L63).
- For simple full-bridge-free input through \(k\ge7\) with mass at least
  both positive budgets, a rectangle of the original width pieces keeps
  at least \(5M/6\) within both budgets. When \(M>8\max(n,p)\), a cover of
  the radius-\(k-5\) returns of size at most \(5M/16\) suffices for a frozen
  \(M/48\) witness with the same cutoff and all four original-average caps.
  The feasible literal witness has distinct nonempty rows.
  [Original-budget rectangle](OnlineReachabilityPreservers/FrozenQuadraticTrimming.lean#L426)
  · [Indexed witness](OnlineReachabilityPreservers/FrozenFullReturnCover.lean#L64)
  · [Literal witness](OnlineReachabilityPreservers/FrozenFullReturnCover.lean#L144).
- For simple full-free input through \(k\ge7\) and mass at least both
  positive budgets, choose a rectangle with \(|A|\le n\) vertex copies
  and \(|B|\le p\) pieces at the original widths. Cover only crossed
  returns of radius \(k-5\) supported in the rectangle. If its mass covers
  \(M/r+M|A|/(4n)+M|B|/(4p)+|S|\), where \(S\) is the cover and \(r>0\),
  the witness retains at least \(M/r\) with both original budgets, all four
  original-average caps and the same cutoff. The feasible literal version
  gives distinct nonempty rows for \(r\ge8\).
  [Supported cover](OnlineReachabilityPreservers/FrozenFullReturnSupportedCover.lean#L32)
  · [Indexed witness](OnlineReachabilityPreservers/FrozenFullReturnSupportedCover.lean#L49)
  · [Literal witness](OnlineReachabilityPreservers/FrozenFullReturnSupportedCover.lean#L150).
- In the range \(M>8\max(n,p)\), the original-budget rectangle can keep
  at least \(27M/31\) before erasure. With the same simple full-free input
  assumptions through \(k\ge7\), a cover of the original width returns
  of radius \(k-5\) costing at most \(M/3\) gives a frozen \(M/27\) witness.
  Both budgets, the same cutoff and all four caps hold, including for
  feasible literal distinct nonempty rows. Low mass needs no cover bound.
  [Dense rectangle](OnlineReachabilityPreservers/FrozenQuadraticTrimming.lean#L443)
  · [Indexed witness](OnlineReachabilityPreservers/FrozenFullReturnSupportedCover.lean#L179)
  · [Literal witness](OnlineReachabilityPreservers/FrozenFullReturnSupportedCover.lean#L218).
- With the standard copied rows and path width \(L=\lfloor4M/p\rfloor\),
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
- The same width-boundary erasure also repairs half-bridge exclusion.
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
- Refine the standard copied vertices by assigning a colour to each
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
- With two colours, a copied vertex outside a chosen exception set uses
  a fixed tag across its occurrences. Each exception adds at most one
  occupied vertex label. At mean degree at least eight, the standard
  degree blocks number at most \(39n/31\), so exceptions on at most
  \(7n/93\) copied vertices fit the \(4n/3\) support allowance. If the
  binary refinement separates every tested return, it therefore supplies
  the support premise for the full \(M/16\) cleaning witness.
  [Width budget](OnlineReachabilityPreservers/LocalFrozenCleaning.lean#L1067)
  · [Binary copy count](OnlineReachabilityPreservers/FullReturnBinaryCopies.lean#L11)
  · [Small exception certificate](OnlineReachabilityPreservers/FullReturnBinaryCopies.lean#L44).
- At full cutoff seven, packing the components of returns of at most
  two steps gives a frozen quarter-mass witness if those components fit the
  original path width. Use either the original rows or the standard
  degree copies for the component test. The simple full-seven-free
  input must have positive budgets and mass at least both budgets.
  For feasible distinct nonempty input, the original-row test also
  gives a distinct nonempty witness with at least \(M/8\).
  [Packing at the certified radius](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L320) · [Copied components](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L195) · [Original components](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L215) · [Literal witness](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L230).
- For the same full cutoff, retain rowwise sublists and compute their
  radius-two path excess at the original length width. When the initial
  loss plus this excess is at most \(\lfloor M/3\rfloor\), clipping
  and packing yield a frozen \(M/18\) witness with both original budgets
  and all four caps. This also applies to a feasible literal family,
  yielding distinct nonempty rows.
  [Two-thirds restriction](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L252) · [Clipping after a restriction](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L275) · [Literal witness](OnlineReachabilityPreservers/ShortReturnStandardCleaning.lean#L316).
- An indexed system on six vertices and nine row labels has mass nine,
  degree width six and path width four. It excludes every full bridge.
  The return \(4\to5\to0\) crosses the actual consecutive width cut.
  The original radius-four component has size five, while all radius-two
  components fit width four. Packing the latter certifies a full-seven
  witness of mass at least one quarter, with both budgets and all four caps.
  [The consecutive test](OnlineReachabilityPreservers/FullSevenGroupedAudit.lean#L66) · [Radius-two components](OnlineReachabilityPreservers/FullSevenGroupedAudit.lean#L93) · [Radius-four component](OnlineReachabilityPreservers/FullSevenGroupedAudit.lean#L101) · [The frozen witness](OnlineReachabilityPreservers/FullSevenGroupedAudit.lean#L106).
- With full exclusion through four, fix a parent, the first alternative
  row and their common vertex. Different third rows completing a two-step
  return give distinct corresponding corners in the same order. The number
  of such third rows is bounded by both predecessor and successor counts at
  the common vertex. Unique intersections also make that count equal to the
  total number of witnesses with this fixed parent, first row and vertex.
  [Ordered corners](OnlineReachabilityPreservers/TwoStepReturnMatching.lean#L90) · [Third-row count](OnlineReachabilityPreservers/TwoStepReturnMatching.lean#L130) · [Witness count with unique intersections](OnlineReachabilityPreservers/TwoStepReturnMatching.lean#L164).
- For order-convex pieces of full-three-free parents that satisfy
  the one-step condition, a crossed two-step return has no direct
  reverse comparison on any parent row before the path split.
  When the pieces cover the parent rows, each of the three corners
  is absent from the opposite row of the return triangle.
  [Consecutive pieces are order convex](OnlineReachabilityPreservers/FullSevenReverseComparison.lean#L18) · [Absence of a direct reverse](OnlineReachabilityPreservers/FullSevenReverseComparison.lean#L78) · [The three opposite corners](OnlineReachabilityPreservers/FullSevenReverseComparison.lean#L168).
- For covering pieces, including interleaved pieces, the one-step
  condition forces each actual crossed two-step return to have all
  three corners absent from their opposite parent rows. Checking
  only these returns suffices for full-seven preservation after a
  disjoint order-preserving split. Keeping endpoints together by
  either rule gives the same static width partitions.
  [Absent corners with coverage](OnlineReachabilityPreservers/FullSevenReverseComparison.lean#L191) · [Actual piece test](OnlineReachabilityPreservers/FullSevenInducedReturns.lean#L32) · [Static equivalence](OnlineReachabilityPreservers/FullSevenInducedReturns.lean#L101).
- To preserve full exclusion through seven under a disjoint
  order-preserving split, keep together the endpoints of a
  comparison with a direct reverse or a two-step return through
  two distinct other rows. The connected groups for this rule
  lie inside the earlier radius-two groups. A bounded partition
  respecting the rule exists exactly when each group fits.
  [Protected comparisons](OnlineReachabilityPreservers/FullSevenPathLinks.lean#L20) · [Split preservation](OnlineReachabilityPreservers/FullSevenPathLinks.lean#L42) · [Exact component test](OnlineReachabilityPreservers/FullSevenPathLinks.lean#L88) · [Component inclusion](OnlineReachabilityPreservers/FullSevenPathLinks.lean#L105).
- Pack these groups on the standard degree copies when each group
  fits the original length width. For simple full-seven-free input
  with mass \(M\) at least both positive budgets, the result keeps
  full exclusion through seven, at least \(M/4\), both original
  budgets and all four original caps.
  [Packing the protected groups](OnlineReachabilityPreservers/FullSevenLinkedCleaning.lean#L14) · [Frozen quarter-mass witness](OnlineReachabilityPreservers/FullSevenLinkedCleaning.lean#L33).
- The same width test can be applied to the original rows. Each
  copied component projects into an original component, with
  the projection injective on the copied row. The frozen guarantee
  is \(M/4\) for indexed input and \(M/8\) for feasible distinct
  nonempty input, both at full cutoff seven.
  [Projection of the groups](OnlineReachabilityPreservers/FullSevenLinkedCleaning.lean#L73) · [Original width test](OnlineReachabilityPreservers/FullSevenLinkedCleaning.lean#L101) · [Literal witness](OnlineReachabilityPreservers/FullSevenLinkedCleaning.lean#L125).
- Excluding directed triangles of row comparisons makes each
  protected group have at most two vertices, even when the triangle
  test allows repeated row labels. The simple input excludes full
  bridges through seven and has positive budgets and \(M\ge n\).
  Require \(M\ge p\) for indexed input. Distinct nonempty input has
  this inequality automatically. The witnesses retain \(M/4\) indexed
  and \(M/8\) distinct nonempty, with both budgets and all four caps.
  Deleting incidences to remove all such triangles also works. A
  deletion of at most one third of the original incidence mass
  gives a witness of mass at least \(M/14\) under either convention.
  [Protected pairs](OnlineReachabilityPreservers/FullSevenTriangleFreeLinks.lean#L26)
  · [Indexed erasure](OnlineReachabilityPreservers/FullSevenTriangleErasure.lean#L52)
  · [Literal erasure](OnlineReachabilityPreservers/FullSevenTriangleErasure.lean#L76).
- Synchronized reverse cuts also give a full-seven witness when
  every directed triangle uses a repeated row label. In the dense
  case the proof trims row pieces before splitting vertices. Under the
  same positive budgets and original mass requirements, the indexed
  and distinct nonempty witnesses keep at least \(M/8\) with all four
  original caps. If erasing at most \(2M/7\) incidences removes all
  triangles on three distinct rows, the retention is \(M/232\).
  [Synchronized preservation](OnlineReachabilityPreservers/FullSevenSynchronizedTriangles.lean#L13)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/FullSevenSynchronizedCleaning.lean#L39)
  · [Erasure witness](OnlineReachabilityPreservers/FullSevenSynchronizedCleaning.lean#L69).
- If every directed triangle on three distinct original rows uses a row
  of length at most three, [keeping at most the first vertex on every such short row](OnlineReachabilityPreservers/FullSevenTriangleRowCover.lean#L83)
  erases at most a quarter of the mass when \(M>8\max(n,p)\). For simple
  full-seven-free input with the same budget conditions, the
  [indexed](OnlineReachabilityPreservers/FullSevenTriangleRowCover.lean#L101)
  and [literal](OnlineReachabilityPreservers/FullSevenTriangleRowCover.lean#L144)
  witnesses keep at least \(M/46\) within both original budgets and all
  four original caps. The literal witness assumes distinct nonempty input.
- For simple input excluding full bridges through a finite \(k\ge7\),
  take positive original budgets and \(M\ge\max(n,p)\). When no closed
  comparison chain of length three through \(k-4\) uses distinct row
  labels, the synchronized witnesses keep \(M/8\) with both original
  budgets and all four original-average caps.
  A deletion of at most \(2M/7\) incidences that removes those chains
  gives the corresponding \(M/232\) witnesses.
  [General split](OnlineReachabilityPreservers/SynchronizedDistinctRowCycles.lean#L42)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/SynchronizedFullCleaning.lean#L190)
  · [Distinct nonempty erasure](OnlineReachabilityPreservers/SynchronizedFullCleaning.lean#L239).
- At a finite full cutoff \(k\ge7\), a supplied cover can remove
  the crossed returns of length at most \(k-5\) on the actual
  synchronized pieces. Under the same original budgets and mass
  assumptions, a cover costing at most \(M/5\) incidences gives a
  full-free witness of mass at least \(M/104\) with all four original
  caps in either convention.
  [Actual crossed-return cover](OnlineReachabilityPreservers/SynchronizedFullReturnErasure.lean#L12)
  · [Indexed witness](OnlineReachabilityPreservers/SynchronizedFullReturnErasure.lean#L183)
  · [Distinct nonempty witness](OnlineReachabilityPreservers/SynchronizedFullReturnErasure.lean#L216).
- A cut can cover an endpoint of a crossed return by erasing a
  window of incidences immediately before that cut in packed rank
  order. If the windows meet all crossed returns through radius
  \(k-5\), a total window width of at most \(M/5\) pays for the
  erasure set. A common width \(m\) suffices if each return has
  packed-rank span at most \(m\) and \(10m\le\lfloor4M/p\rfloor\).
  These criteria supply the cover for the same \(M/104\) witnesses.
  [Individual widths](OnlineReachabilityPreservers/SynchronizedRankBoundaryCover.lean#L196)
  · [Common width](OnlineReachabilityPreservers/SynchronizedRankBoundaryCover.lean#L216).
  The cuts may also be selected to suit those windows. It suffices
  that \(31\) times the cut count is at most \(16p\) and each piece
  fits the original width. Both witnesses keep the same \(M/104\).
  [Indexed choice of cuts](OnlineReachabilityPreservers/SynchronizedRankBoundaryCover.lean#L247)
  · [Distinct nonempty choice](OnlineReachabilityPreservers/SynchronizedRankBoundaryCover.lean#L274).

- At full cutoff seven, a crossed two-step return can account for
  a new bridge only with extensions on both endpoint pieces or a
  river nested inside an arc of the same parent. The erasure can target these
  two configurations and crossed opposite comparisons. With the
  same cut, width and erasure budgets, both witnesses retain at
  least \(M/104\).
  [Preservation through seven](OnlineReachabilityPreservers/CyclicSplits.lean#L1505) · [Indexed witness](OnlineReachabilityPreservers/FullSevenReturnErasure.lean#L51) · [Distinct nonempty witness](OnlineReachabilityPreservers/FullSevenReturnErasure.lean#L79).
- When same-parent pieces are separated in the original order, a
  [selection of endpoints](OnlineReachabilityPreservers/FullSevenExtensionErasure.lean#L24)
  can block the extensions of crossed two-step returns. Only returns
  extendible at both ends enter the selection. Erase the prefix before
  a selected start or the suffix after a selected end. Choosing the
  cheaper side for each distinct endpoint pair bounds the
  [size of the union](OnlineReachabilityPreservers/FullSevenExtensionErasure.lean#L118).
  If the pieces already exclude crossed opposite comparisons, this
  [deletion rule](OnlineReachabilityPreservers/FullSevenExtensionErasure.lean#L218)
  supplies the full-seven erasure test. With the original packed width
  and cut budgets and a deletion union of size at most \(M/5\), the
  [indexed witness](OnlineReachabilityPreservers/FullSevenExtensionErasure.lean#L240)
  and [distinct nonempty witness](OnlineReachabilityPreservers/FullSevenExtensionErasure.lean#L271)
  retain at least \(M/104\) within both budgets and all four original caps.
- For two separated splits, the extension erasure can be checked
  directly. In the first, every cover of both crossed returns must
  erase [at least two incidences](OnlineReachabilityPreservers/FullSevenExtensionAudit.lean#L113).
  [One predecessor deletion](OnlineReachabilityPreservers/FullSevenExtensionAudit.lean#L80)
  suffices for the extension test and preserves full exclusion through
  seven. The second split [creates a size-seven bridge](OnlineReachabilityPreservers/FullSevenExtensionAudit.lean#L182)
  from an all-size full-free original. An
  [exact one-deletion repair](OnlineReachabilityPreservers/FullSevenExtensionAudit.lean#L208)
  removes every bridge through size seven while the crossed return
  \(3\to4\to0\) survives.
- At full cutoff seven, take the consecutive pieces at the original
  upper length cap. When these pieces exclude crossed opposite comparisons,
  cover all extendible crossed two-step returns with an extension
  deletion union of size at most \(M/3\). This gives an
  [indexed witness](OnlineReachabilityPreservers/FullSevenContiguousExtensionCleaning.lean#L102)
  retaining \(M/104\) within the original budgets and caps.
  Distinct nonempty original rows give a
  [distinct nonempty witness](OnlineReachabilityPreservers/FullSevenContiguousExtensionCleaning.lean#L133)
  with the same guarantee. The dense case has at most \(8p/31\) extra
  block slots before trimming. The input is simple and full-seven-free,
  with positive budgets at most its mass. Unique intersections rule
  out crossed opposite comparisons. A bound of \(M/3\) on the
  [sum of cheaper extension costs](OnlineReachabilityPreservers/FullSevenContiguousExtensionCleaning.lean#L155)
  over distinct extendible endpoint pairs then pays the full deletion charge.
- For simple pieces, the
  [exact extension deletion charge](OnlineReachabilityPreservers/FullSevenExtensionCharge.lean#L69)
  uses the longest selected prefix and suffix in each piece, with overlap
  counted once. If every extendible crossed return has both endpoint
  pieces in the same group, each group can choose between marking all
  starts and marking all ends. The
  [cheaper side in each group](OnlineReachabilityPreservers/FullSevenExtensionCharge.lean#L140)
  gives a cover of precisely the resulting aggregate charge. For
  simple full-seven-free inputs with unique intersections and positive
  budgets at most the mass, the consecutive blocks can use
  [one group per original row](OnlineReachabilityPreservers/FullSevenExtensionCharge.lean#L218).
  A grouped charge of at most \(M/3\) gives an indexed \(M/104\) witness
  within both original budgets and all four original-average caps.
- In one [finite split](OnlineReachabilityPreservers/FullSevenGroupedExtensionAudit.lean#L58),
  the sum of cheaper endpoint costs is four and a shared prefix costs
  three. A [second split](OnlineReachabilityPreservers/FullSevenGroupedExtensionAudit.lean#L151)
  has parent-grouped charge four and pairwise charge two. Two
  compatible groups within the parent also give charge two. In both
  splits the original rows exclude full bridges at every size.
  A [single-piece control](OnlineReachabilityPreservers/FullSevenGroupedExtensionAudit.lean#L70)
  checks that overlapping length-three deletions on five vertices
  cost five incidences and that nominations of absent labels
  have no effect.
- For simple rows split into consecutive pieces at a positive width
  \(L\), the starts of extendible crossed returns occur only after the
  first block of their parent. A
  [prefix length bound of \(b\)](OnlineReachabilityPreservers/FullSevenExtensionPrefixBudget.lean#L61)
  on each start of an extendible crossed return guarantees a deletion
  charge of at most \(b\lfloor M/L\rfloor\). A
  [backward span of at most \(b+2\)](OnlineReachabilityPreservers/FullSevenExtensionPrefixBudget.lean#L197)
  in the original row at each such return implies the prefix bound.
  At the original upper length cap with \(3b\le L\), this pays for
  the one-third deletion allowance. For simple full-seven-free input
  with positive budgets at most its mass, the pieces must also exclude
  crossed opposite comparisons. This gives an
  [indexed witness](OnlineReachabilityPreservers/FullSevenExtensionPrefixBudget.lean#L212)
  and, for distinct nonempty input, a
  [distinct nonempty witness](OnlineReachabilityPreservers/FullSevenExtensionPrefixBudget.lean#L242)
  retaining \(M/104\) within both original budgets and all four original caps.
- A [shared prefix trim](OnlineReachabilityPreservers/FullSevenExtensionPrefixBudget.lean#L324)
  also handles crossed opposite comparisons. At the original upper
  length cap, let \(3b\le L\). Measure the span in the common
  original row of the two endpoint pieces. If the span is at most
  \(b\) for each crossed opposite comparison and at most \(b+2\)
  for each extendible crossed two-step return, delete the first
  \(b\) incidences in each noninitial block. This costs at most
  \(M/3\) in total. For simple full-seven-free inputs with positive
  budgets at most the mass, the
  [indexed guarantee](OnlineReachabilityPreservers/FullSevenExtensionPrefixBudget.lean#L381)
  retains \(M/104\) within the original budgets and caps. With distinct
  nonempty original rows the
  [literal guarantee](OnlineReachabilityPreservers/FullSevenExtensionPrefixBudget.lean#L417)
  also keeps the witness distinct and nonempty.
- The [per-block prefix rule](OnlineReachabilityPreservers/FullSevenAdaptivePrefix.lean#L51)
  deletes each crossed opposite start and every predecessor of each
  extendible two-step start. The least prefix satisfying that rule in each
  block gives an [exact total cost](OnlineReachabilityPreservers/FullSevenAdaptivePrefix.lean#L111).
  At the original upper length cap, a total at most \(M/3\) gives
  [indexed](OnlineReachabilityPreservers/FullSevenAdaptivePrefix.lean#L171)
  and [distinct nonempty](OnlineReachabilityPreservers/FullSevenAdaptivePrefix.lean#L202)
  full-seven witnesses with the same retention, budgets, and caps as above.
- A [dense example at the original width](OnlineReachabilityPreservers/FullSevenAdaptivePrefixDenseAudit.lean#L436)
  places opposite orientations on high-girth supports and adds private
  singleton rows. At width \(67\), the per-block rule charges at least
  \(122N\), exceeding the budget \(M/3=90N\). The forward prefixes
  give a simple distinct nonempty full-seven-free witness of mass
  \(64N\) within all four original caps and both original budgets.
  The example identifies a limit of this prefix rule.
- A [two-stage repair](OnlineReachabilityPreservers/FullSevenSequentialRepair.lean#L121)
  starts with consecutive pieces of simple full-seven-free rows at the
  original width. Each crossed opposite comparison can be interrupted
  at [any of its four incidences](OnlineReachabilityPreservers/FullSevenSequentialRepair.lean#L26).
  The second stage recomputes the extendible two-step returns on the
  remaining pieces. Each original row can choose the cheaper extension
  side. The [exact total charge](OnlineReachabilityPreservers/FullSevenSequentialRepair.lean#L88)
  adds the occupied first-stage deletions to the live second-stage
  deletions. A charge at most \(M/3\) yields \(M/104\) retention at the
  original budgets and caps. Distinct nonempty input gives a
  [distinct nonempty witness](OnlineReachabilityPreservers/FullSevenSequentialRepair.lean#L196).
- At [prescribed width six](OnlineReachabilityPreservers/FullSevenFlexibleOppositeAudit.lean#L55),
  a full-bridge-free original acquires a size-five bridge. Covering
  the two [same-vertex conflicts](OnlineReachabilityPreservers/FullSevenFlexibleOppositeAudit.lean#L86)
  requires at least two incidences. Deleting the single shared early
  endpoint [restores full-seven exclusion](OnlineReachabilityPreservers/FullSevenFlexibleOppositeAudit.lean#L142)
  and leaves no second-stage charge, while the
  [bare two-step return](OnlineReachabilityPreservers/FullSevenFlexibleOppositeAudit.lean#L190)
  survives.
- For simple rows and positive width \(L\), suppose every opposite
  comparison comes from two exact reverse rows of length at most \(2L\).
  A [selection meeting each such pair](OnlineReachabilityPreservers/FullSevenMirrorMiddle.lean#L71)
  can cover the comparisons by deleting only ranks in \([\ell-L,L)\),
  using natural subtraction for the lower endpoint. For selected rows of
  common length \(\ell\), the
  [charge per selected row](OnlineReachabilityPreservers/FullSevenMirrorMiddle.lean#L105)
  is at most \(L-\max(0,\ell-L)\) when \(\ell\le 2L\).
  In the [dense example](OnlineReachabilityPreservers/FullSevenAdaptivePrefixDenseAudit.lean#L146),
  the selected forward orientations need at most \(6N\) first-stage
  deletions. High girth and two rows per support exclude directed triangles
  on distinct original rows, so no extendible two-step return remains.
- For simple full-two-free original rows, [one-step safety after erasure](OnlineReachabilityPreservers/FullSevenOppositePieceMatching.lean#L71)
  holds exactly when each pair of original rows gives the same partition
  of their common retained vertices. Two such vertices share a piece on
  one row if and only if they share a piece on the other row.
- At any positive width, if the simple full-two-free rows have opposite
  comparisons only between exact reverse pairs, a
  [one-step repair](OnlineReachabilityPreservers/FullSevenReverseRowRepair.lean#L91)
  erases at most \(M/4\) incidences. On the earlier row of each pair, it
  keeps the larger class of ranks having the same sum of the two block
  indices. This bound allows any number of blocks.
  Passing to sublists of simple pieces with the same parents and groups
  [cannot increase the grouped extension charge](OnlineReachabilityPreservers/FullSevenExtensionMonotonicity.lean#L68).
  When that charge at width \(\lfloor4M/p\rfloor\) is at most \(M/12\),
  an [indexed full-seven witness](OnlineReachabilityPreservers/FullSevenReverseRowCleaning.lean#L15)
  retains at least \(M/104\) within the original budgets and all four caps.
  The input is simple and full-seven-free, with positive budgets at most
  its mass. Distinct nonempty input gives a
  [distinct nonempty witness](OnlineReachabilityPreservers/FullSevenReverseRowCleaning.lean#L49).
- Each witness of an extended crossed return can be interrupted at
  [any of its eight piece incidences](OnlineReachabilityPreservers/FullSevenExtendedIncidenceCover.lean#L31).
  The original closing comparison stays fixed. For simple full-seven-free
  input with positive budgets at most its mass, one mask at the original
  width can hit every crossed opposite comparison and every extended
  witness. If the occupied charge is at most
  \(M/3\), the [indexed](OnlineReachabilityPreservers/FullSevenExtendedIncidenceCover.lean#L96)
  and [literal](OnlineReachabilityPreservers/FullSevenExtendedIncidenceCover.lean#L123)
  guarantees give the same retention, budgets and caps. The literal form
  requires distinct nonempty original rows.
- A [prescribed width-eight example](OnlineReachabilityPreservers/FullSevenDetourCoverAudit.lean#L50)
  creates a size-five bridge. Its [original endpoint charge](OnlineReachabilityPreservers/FullSevenDetourCoverAudit.lean#L121)
  is at least five. [Two supporting deletions](OnlineReachabilityPreservers/FullSevenDetourCoverAudit.lean#L135),
  one on the opposite row and one on a detour row, restore full-seven
  exclusion.
- In an example at [prescribed width six](OnlineReachabilityPreservers/FullSevenJointPrefixAudit.lean#L78),
  the same cut has a crossed opposite step \(6\to5\) and an extendible
  two-step return \(8\to12\to4\). The original rows exclude full bridges
  at every size. The split creates a
  [size-five bridge](OnlineReachabilityPreservers/FullSevenJointPrefixAudit.lean#L94).
  A [shared trim](OnlineReachabilityPreservers/FullSevenJointPrefixAudit.lean#L107)
  deletes just incidences 6 and 7 of the later block. It gives full
  exclusion through seven and keeps the bare two-step return.
- In a checked seven-incidence family excluding full bridges at
  every size, the original path width is four. Every protected
  group fits. At vertex 0 of the long row, the protected group has
  size two and the unlabelled radius-two group has size five. The
  protected groups give a frozen witness at full cutoff seven.
  [Exact sizes](OnlineReachabilityPreservers/FullSevenPathLinkAudit.lean#L77) · [Width test](OnlineReachabilityPreservers/FullSevenPathLinkAudit.lean#L86) · [Frozen witness](OnlineReachabilityPreservers/FullSevenPathLinkAudit.lean#L99).
- The [literal set versions](OnlineReachabilityPreservers/FrozenDistinctCleaning.lean)
  give distinct nonempty output paths with the same caps. They apply to
  the literal exact-count maximum when the positive original budgets are feasible.
  The retention factors are \(5000\) at half cutoff four and full cutoff
  six, and \(119\) at full cutoffs three through five. The all-size full family theorem gives
  the distinct output guarantee with factor \(40\).
- If each simple path visits at most one original mean path length of
  vertices inside any one precedence component, component cuts preserve
  full-bridge exclusion at the given cutoff. They also preserve exclusion
  of every full bridge when the input has that property. For positive
  budgets and mass at least both budgets, the cleaned family meets both
  budgets and all four original-average caps and retains at least \(M/16\).
  The half-bridge result holds with the same guarantees when the degree
  split is safe at the given cutoff.
  [Component cuts and fixed-average cleaning](OnlineReachabilityPreservers/ComponentSplitCleaning.lean).
  The visit limit can also be the full upper length cap, four times the
  original mean. The resulting family meets the same budgets and caps
  and retains at least \(M/54\). This version uses the combined length
  of adjacent pieces to control their count.
  [Component visits within the length cap](OnlineReachabilityPreservers/ComponentSplitCleaning.lean).
  If visits above that cap contain at most \(M/56\) incidences, remove
  those whole visits first. The construction then retains at least
  \(M/108\), with both budgets, all four original caps, and the same
  bridge guarantees.
  [Cleaning with a small mass of long visits](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1125).
- At cutoff \(k\), the factor-four blocks retain at least \(M/16\) in either
  bridge mode when the precedence graph has no directed cycle of length at
  most \(k-2\). If removing at most \(M/18\) incidences from the rows suffices
  to obtain this property, the construction retains at least \(M/32\).
  Both guarantees use the two positive original budgets and all four caps
  computed from the original averages, for mass at least both budgets.
  [No short cycles](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1596)
  · [After deletions](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1644).
  The same bounds follow by ruling out short returns only across the
  actual width cuts. Full mode uses this condition alone. Half mode also
  uses one of the sufficient conditions for splitting vertices.
  [Width-cut criterion](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1581)
  · [Width-cut criterion after deletions](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1623).
  For half bridges, the [copy-return test](OnlineReachabilityPreservers/BridgeVertexProjection.lean)
  uses walks of length at most \(\max(0,k-3)\) between distinct copies of
  one vertex. With the same width-cut condition, it gives \(M/16\),
  both original budgets, and all four original-average caps.
  [Cleaning with the copy-return test](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1885).
  The [actual-piece width test](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2142)
  searches only the precedence edges that survive both width cuts.
  It gives the same guarantee in both modes. Half bridges also require
  one of the sufficient degree-split conditions.
  [A strict example with the original widths](OnlineReachabilityPreservers/ActualPieceReturnAudit.lean).
  In half mode, [checking only returns to an earlier degree block](OnlineReachabilityPreservers/BackwardCopyReturns.lean)
  suffices for the degree split. Combined with the actual-piece width
  test, this gives the same \(M/16\) and original-average guarantee.
- The path-side result starts with admissible simple copied rows of mass
  \(M\) at least both positive budgets. The rows have at most \(4n/3\)
  labels and meet the original degree cap. Choose path gaps with no
  backward return of at most
  \(\max(0,k-3)\) edges in the precedence graph of those rows. If every
  run fits the original mean length rounded down, greedy packing keeps
  both original budgets, all four frozen caps and at least \(M/16\) of
  original mass in either bridge mode.
  [Chosen path gaps](OnlineReachabilityPreservers/PackedDegreeGaps.lean#L274).
- The two packings compose. The original simple rows exclude the chosen
  bridges through \(k\) and their mass \(M\) is at least both positive budgets.
  Choose degree runs of size at most \(\lfloor M/n\rfloor\) and then path runs of
  size at most \(\lfloor M/p\rfloor\) on the resulting rows. Half mode requires
  each chosen degree gap to pass the earlier-copy return test on the
  original graph. In both modes the path test uses the full precedence
  graph of the resulting copied rows.
  Packing preserves the full original mass. Restricting the supports and
  peeling give at least \(M/16\) with both budgets and all four frozen caps.
  [Compose the two packings](OnlineReachabilityPreservers/PackedDegreeGaps.lean#L295).
- The mean-run and factor-four run bounds can both fail. On \(2m-1\)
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
- A rank test on the actual pieces can handle those returns. The parent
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
- The rank condition has a finite component test. Start with the actual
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
- Each bridge through \(k\) lies in one component of the constraint graph.
  If different pieces of the same parent meet that component, test short
  returns using only the vertices and comparisons in the component.
  The return radius is \(\max(0,k-3)\) and the comparisons between pieces
  use the copied parent rows. Start with simple paths, positive budgets and
  mass \(M\) at least both budgets. With admissible degree copies, passing
  this test at the two original widths preserves either bridge exclusion
  and gives a frozen witness with mass at least \(M/16\), both budgets and
  all four caps.
  [Restriction proof](OnlineReachabilityPreservers/BridgeRiverRanks.lean#L103) · [Component return test](OnlineReachabilityPreservers/RiverDetourComponents.lean#L171) · [Frozen witness](OnlineReachabilityPreservers/RiverDetourComponents.lean#L192).
- A separate projection works for disjoint pieces that may interleave
  within their parent rows. Require each original comparison between
  different pieces of the same parent to have no projected return within
  \(\max(0,k-3)\) edges. The lift takes the detour after its last
  visit to the river parent, then shortcuts other repeated parents
  in their row order. It preserves the river parent and the last
  arc parent, so the same cutoff holds in full mode and in half
  mode when pieces follow their parents’ arrival order.
  [Return condition](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2639) · [Bridge projection](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2649) · [Full bridge exclusion](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2762) · [Half-bridge exclusion](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2779).
- For the vertex-copy step, the two copies of a repeated projected corner
  must be nonconsecutive along the detour and cannot be the two river
  endpoints. The first and last arcs of the closed projected part are on
  distinct rows. The interior return takes at most \(\max(0,k-4)\) steps
  in the original precedence graph. If the copies agree at the ends
  of every such short return and all comparisons project to their original
  rows, each bridge through the cutoff projects with distinct corners and
  the same arc and river labels. This preserves either exclusion.
  [Agreement of vertex copies](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2798) · [Lift with distinct projected corners](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2807) · [Preservation in either mode](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2871).
- For simple rows admissible at the chosen cutoff, group the incident rows
  at each vertex so the first and last rows of each tested short return are
  together. Assume the groups
  are disjoint and fit the degree width. Choose a valid partition with the
  minimum number of groups and use the groups as copies. Every original
  row is recovered by projection, each degree is within the width, and at
  most one copy of each vertex is at or below half the width. For simple
  input, the copies preserve the chosen full or half exclusion.
  [Short-return pairs of incident rows](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L14) · [Bounded degree groups](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L21) · [Admissible capped degree copies](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L140).
- Start with simple rows whose mass \(M\) is at least both positive
  budgets. If standard degree copying at the original width preserves
  the cutoff, protect the endpoints of each row comparison with a
  backward return through \(\max(0,k-3)\) in the copied precedence graph.
  If each protected support fits the original path width, pack it
  into block zero and keep the row order within each piece. This
  keeps every incidence before trimming and yields the indexed
  \(M/16\) witness with the cutoff, both budgets and all four frozen caps.
  [Protected vertices](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L532) · [Preservation through the cutoff](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L560) · [Frozen witness at both original widths](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L589).
- For simple rows already admissible at the given cutoff, the protected
  endpoints can be placed in several groups per row. Assume a disjoint
  partition within the path width, with both endpoints of every tested
  comparison in one group. A minimum-cardinality partition has at most
  one piece of length at most half the width per parent. Filtering each
  row by its group keeps the original order, every incidence and every
  vertex degree. It preserves the given full or half cutoff, with the
  pieces in parent arrival order in half mode.
  [Partition constraints](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L107) · [Minimum-size partition](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L89) · [Degree-preserving pieces](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L362).
- For simple input of mass \(M\) at least both positive budgets, apply
  the grouping to admissible standard degree copies at the original
  width. If each copied row admits the partition at the original path
  width, the full degree blocks and the pieces above half the path
  width give quadratic loss bounds for the two support trims. Their
  individual losses are at most \(M/12\) and \(M/8\). After frozen peeling,
  the indexed witness has mass at least \(M/4\), both budgets, all four
  caps and the original full or half cutoff.
  [Two support trims](OnlineReachabilityPreservers/FrozenQuadraticTrimming.lean#L154) · [Frozen quarter-mass witness](OnlineReachabilityPreservers/ShortReturnPiecePacking.lean#L514).
- The two support trims also apply when the degree groups have varying
  sizes. Assume simple admissible copies of mass \(M\) at least both
  positive budgets, with all degrees within the original width. At most
  \(n\) copy labels may have degree at or below half that width. If the
  copied rows admit the short-return
  path partition at the original path width, each support trim loses at
  most \(M/8\). The later peeling uses the two original lower caps and
  leaves a frozen witness of mass at least \(M/4\) within both budgets.
  [Separate heavy-group thresholds](OnlineReachabilityPreservers/FrozenQuadraticTrimming.lean#L85) · [Frozen cleaning from both grouped profiles](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L276).
- The path-group bound can be checked on the original rows. Exact row
  projection sends every copied return and its linked component to the
  original graph. Projection is injective on each copied row, so its
  component size cannot grow. For simple admissible input of mass \(M\)
  at least both positive budgets, bounded degree groups at the original
  degree width and original row components within the original path
  width give a frozen \(M/4\) witness outright. Both budgets, all four caps
  and the chosen cutoff hold in either exclusion mode.
  [Component size does not increase under row copying](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L196) · [Frozen cleaning under both original-width tests](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L338).
- The degree grouping premise has a finite component test too. For each
  original vertex, connect any two incident rows that start and end a
  tested short return there. A partition respecting those links exists
  at the degree width exactly when each component fits. If both the
  degree and path components fit their original widths, the on-input
  tests give the frozen indexed quarter-mass witness at the chosen cutoff.
  [Components and bounded partitions](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L72) · [Graph of linked incident rows](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L364) · [Exact degree component criterion](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L386) · [Frozen witness from both finite tests](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L404).
- For distinct nonempty simple inputs with positive budgets and mass
  \(M\) at least the vertex budget, the same tests apply at every
  admissible cutoff of at least two. The literal transfer gives
  a distinct nonempty witness of mass at least \(M/8\), within both original
  budgets and all four original caps, preserving the chosen cutoff.
  [Frozen cleaning for distinct nonempty paths](OnlineReachabilityPreservers/ShortReturnDistinctCleaning.lean#L10).
- Restricting simple rows to sublists can only shrink the two component
  graphs and their components. Delete each incidence for which either
  original component exceeds its width. The restricted rows satisfy
  both component bounds at those same widths. Retained mass plus the
  number of deleted incidences equals the original mass. An incidence
  with two oversized components contributes one to the loss.
  [Exact mass of removed incidences](OnlineReachabilityPreservers/ShortReturnOverflow.lean#L92) · [Retained mass plus removed mass](OnlineReachabilityPreservers/ShortReturnOverflow.lean#L99) · [Both component bounds after deletion](OnlineReachabilityPreservers/ShortReturnOverflow.lean#L108).
- The two support trims can use the smaller retained mass in their
  quadratic loss bounds while keeping the original widths. For simple
  admissible input of mass \(M\) at least both positive budgets, a
  sublist restriction that retains at least \(2M/3\) and satisfies both
  component tests at the original widths yields an indexed witness of
  mass at least \(M/18\) with both budgets, the chosen cutoff and all four
  frozen caps. In particular this applies when the original oversized
  components account for at most \(M/3\) deleted incidences.
  [Grouped width trimming after earlier losses](OnlineReachabilityPreservers/ShortReturnVertexPacking.lean#L252) · [Frozen witness from a two-thirds restriction](OnlineReachabilityPreservers/ShortReturnOverflow.lean#L158) · [Frozen witness from the overflow bound](OnlineReachabilityPreservers/ShortReturnOverflow.lean#L200).
- Within a connected component, keep the first elements in the finite
  order up to the prescribed width. Disjointness ensures that a component
  of size \(s\) keeps exactly \(\min(s,w)\) elements at width \(w\). The loss
  over all distinct components is the sum of their excesses above \(w\).
  [Bounded selection from each component](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L244) · [Exact selection size per component](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L256) · [Mass lost to component excess](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L279).
- For simple rows, first clip each degree component to the vertex width
  by keeping a bounded number of its row labels. Compute the path
  components and clip them to the path width. Both component bounds
  hold on the final sublists. The total loss is the degree excess on
  the original rows plus the path excess after the degree restriction.
  [Exact degree-component loss](OnlineReachabilityPreservers/ShortReturnComponentClipping.lean#L63) · [Exact path-component loss](OnlineReachabilityPreservers/ShortReturnComponentClipping.lean#L90) · [Successive clipping with both bounds](OnlineReachabilityPreservers/ShortReturnComponentClipping.lean#L146).
- For simple admissible input with mass \(M\) at least both positive
  budgets, compute the successive component excesses at the original
  widths. If their sum is at most \(M/3\), the indexed frozen witness
  has mass at least \(M/18\), both budgets, all four original caps and
  the chosen cutoff. The same guarantee holds for literal distinct
  nonempty input and output at cutoff at least two.
  [Indexed excess criterion](OnlineReachabilityPreservers/ShortReturnComponentClipping.lean#L174) · [Literal excess criterion](OnlineReachabilityPreservers/ShortReturnComponentClipping.lean#L202).
- For two fixed partitions of the same finite incidence set, a deleted
  incidence can spend one unit of excess in both of its classes. A shared
  deletion set may use at most the original excess in each class of either
  partition. There is a deletion set meeting both fixed widths within a
  given budget exactly when the total of the two excesses is at most
  that budget plus the size of some shared deletion set. This comparison
  uses the original class labels throughout.
  [Exact criterion for two partitions](OnlineReachabilityPreservers/SharedCapacityClipping.lean#L87).
- For two fixed partitions, enumerate the feasible shared sets and
  maximize their cardinality. The exact minimum deletion count is the
  sum of the two total excesses minus this maximum. A deletion set
  attains that count while meeting both widths, and every feasible
  deletion set has at least that many incidences.
  [Maximum shared credit](OnlineReachabilityPreservers/SharedCapacityOptimum.lean#L30) · [Budget equivalence](OnlineReachabilityPreservers/SharedCapacityOptimum.lean#L72) · [Attained minimum](OnlineReachabilityPreservers/SharedCapacityOptimum.lean#L91).
- Apply the fixed-partition criterion to the degree and path components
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
- For simple input rows at a fixed cutoff, each recomputed degree or path
  class after rowwise deletion lies within one original class. Total excess
  on each side therefore cannot
  increase at a fixed width. When deletions spend at most the original
  excess in each class of both fixed partitions, the two fixed excess sums
  decrease by exactly the number of deletions. Recomputing the components
  reduces each excess by at least that much and can reduce it further by
  splitting a class.
  [Fixed-label accounting](OnlineReachabilityPreservers/SharedCapacityClipping.lean#L150) · [Excess under refinement](OnlineReachabilityPreservers/SharedCapacityClipping.lean#L167) · [Excess under sublists](OnlineReachabilityPreservers/ShortReturnExcessRefinement.lean#L63) · [Excess saved after recomputation](OnlineReachabilityPreservers/ShortReturnExcessRefinement.lean#L78).
- An arbitrary rowwise restriction of simple admissible input can precede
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
- A seven-vertex spine with its six adjacent backward darts attaches at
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
- Arbitrary initial sublists can also precede the shared deletion test.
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
- When differently labelled row families can meet only at one fixed
  common vertex, any bridge stays within its river's family. The first and last
  steps outside that family would require the shared vertex at two
  different corners. Combining such families preserves either bridge
  exclusion through any common cutoff with the original arrival order.
  [Localize a bridge at a one-vertex intersection](OnlineReachabilityPreservers/BridgeAtJoint.lean#L13) · [Preserve both exclusions](OnlineReachabilityPreservers/BridgeAtJoint.lean#L56).
- A checked shared-deletion instance attaches two reversed length-15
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
- For simple rows, standard degree copying preserves full exclusion
  through any chosen cutoff. For such input that excludes full bridges
  through the cutoff and has mass at least both positive budgets,
  the original path-component bound alone gives the frozen quarter-mass
  witness. A restriction retaining at least two thirds of the original mass and
  passing the same path test also suffices for a frozen \(M/18\) witness.
  In particular it suffices that original path excess is at most \(M/3\).
  The latter conclusion has a literal distinct nonempty version at
  cutoff at least two, with the same budgets, cutoff and four frozen caps.
  [Full cleaning with the original path bound](OnlineReachabilityPreservers/ShortReturnFullCleaning.lean#L11) · [Full cleaning after a path-only restriction](OnlineReachabilityPreservers/ShortReturnFullCleaning.lean#L28) · [Full cleaning from path excess](OnlineReachabilityPreservers/ShortReturnFullCleaning.lean#L47) · [Literal full-bridge witness](OnlineReachabilityPreservers/ShortReturnFullCleaning.lean#L62).
- The path-component criterion also applies in half mode whenever standard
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
- Another path test keeps the labels of the original degree copies after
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
- The component clipping loss is optimal among subsets with at most the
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
- A second full-mode example uses indexed rows with budgets 51 and 23, two opposing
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
- The bidirected 23-leaf star has one row per dart, 24 vertices and 46
  rows of mass 92. Every full bridge is excluded. Its original widths
  are 15 for degree and eight for path length. At cutoff seven, the
  center has a single degree component of size 46. Its excess of 31
  already exceeds one third of the total mass. The path components
  fit, so the full-mode path test gives the original-budget quarter-mass
  witness at cutoff seven.
  [Full exclusion at every cutoff](OnlineReachabilityPreservers/ShortReturnFullCleaningStar.lean#L68) · [The center component](OnlineReachabilityPreservers/ShortReturnFullCleaningStar.lean#L140) · [Original widths](OnlineReachabilityPreservers/ShortReturnFullCleaningStar.lean#L144) · [Failure of the two-sided excess test](OnlineReachabilityPreservers/ShortReturnFullCleaningStar.lean#L151) · [Full frozen witness at cutoff seven](OnlineReachabilityPreservers/ShortReturnFullCleaningStar.lean#L171).
- The path-partition premise has an exact finite test. Within one row,
  link the endpoints of every comparison with a short backward return.
  Each connected component must lie in one group of any valid partition.
  When every component fits the width, the components themselves give a
  valid partition. For admissible standard degree copies at the original
  width, this test at the original path width gives the same indexed
  \(M/4\) witness in either mode.
  [Graph of linked endpoints](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L125) · [Exact component criterion](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L144) · [Frozen quarter-mass witness](OnlineReachabilityPreservers/ShortReturnPieceComponents.lean#L209).
- A six-vertex family with twelve indexed rows and mass twelve has one
  increasing row, three disjoint backward pairs and eight empty labels.
  The original degree and path widths are eight and four. At cutoff
  four, all six vertices of the long row are protected, so a single
  protected block would overflow. Each connected group has at most two
  vertices at every cutoff. With the same widths, the partition method
  gives the frozen quarter-mass witness at every full cutoff.
  [Full exclusion before splitting](OnlineReachabilityPreservers/ShortReturnPieceComponentExample.lean#L43) · [Component width bound](OnlineReachabilityPreservers/ShortReturnPieceComponentExample.lean#L96) · [Single-block limit](OnlineReachabilityPreservers/ShortReturnPieceComponentExample.lean#L146) · [Frozen witness at every full cutoff](OnlineReachabilityPreservers/ShortReturnPieceComponentExample.lean#L159).
- An eight-vertex example shows a limit of the disjoint-component rank test.
  Its seven original rows exclude full bridges through three. Standard
  width-two blocks form a directed cycle. Each vertex starts a strict
  comparison in only one piece, so the pieces exclude full bridges at
  every cutoff. The two pieces of the first parent share an SCC in the
  detour constraint graph at every cutoff. The example uses a supplied
  width of two. Its original factor-four cap is nine.
  [Original exclusion](OnlineReachabilityPreservers/RiverDetourRankLimits.lean#L27) · [All-size exclusion after the split](OnlineReachabilityPreservers/RiverDetourRankLimits.lean#L64) · [Component test failure](OnlineReachabilityPreservers/RiverDetourRankLimits.lean#L72).
- The same limitation occurs at the prescribed path width. Use
  \(2m+16\) vertices and \(2m+3\) rows. Put two portions of eight consecutive
  vertices of a directed cycle in one row. Each step on the two connecting
  chains has its own row. Each chain has \(m+1\) edges, and the original
  system excludes full bridges through \(m+1\). The mass is \(4m+20\) and for
  \(m\ge 27\) the original factor-four path width is eight. Splitting the
  original rows at that width preserves full exclusion at every size.
  The two pieces of the central row share a component of the constraint
  graph at every cutoff.
  [Original exclusion](OnlineReachabilityPreservers/LongRankCriterionCycle.lean#L215) · [Original path width and component test](OnlineReachabilityPreservers/LongRankCriterionCycle.lean#L495).
- The original factor-four degree width is seven. Every vertex has degree
  at most three, so it keeps its block-zero label. The degree copies exclude
  full bridges through \(m+1\). After splitting at width eight, the pieces
  exclude full bridges at every size and the same two pieces still share a
  component of the constraint graph. Restricting the supports of the pieces
  and peeling gives a frozen witness of mass at least \(M/16\), with
  both original budgets and all four caps.
  [Admissibility and component test at both widths](OnlineReachabilityPreservers/LongRankCriterionCycle.lean#L706) · [Frozen witness from the original widths](OnlineReachabilityPreservers/LongRankCriterionCycle.lean#L731).
- A finer finite graph joins each possible river’s start to every vertex on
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
- The full bridges through \(k\) give exact constraints on the arrival
  order. Require the river to precede the final arc of each such bridge.
  There is a half-\(k\)-free ordering of all the rows exactly when the
  directed graph of these constraints is acyclic. At the two original
  widths, an acyclic graph on the pieces permits a new arrival order
  without losing incidences. For simple input with mass \(M\) at least both
  positive budgets, the reordered pieces give a half-\(k\)-free witness of
  mass at least \(M/16\) within both original budgets and all four frozen caps.
  [Exact order constraint](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L56) · [Frozen cleaning after reordering](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L228).
- Taking sublists of simple pieces can only remove arrival constraints.
  Keep the original degree copies and path blocks when deleting incidences.
  If the surviving pieces have acyclic constraints through \(k\) and
  the deletion costs at most \(M/18\), reordering, restriction and peeling
  retain \(M/32\) with both original budgets and all four frozen caps.
  [Constraint monotonicity](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L87) · [Frozen cleaning after arrival deletions](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L248).
- For simple input of mass \(M\) at least both positive budgets, discard
  unused copy and row labels when both occupied supports fit. Restricting
  the labels preserves acyclicity and every retained incidence. For mass
  \(K\) with \(a\) occupied vertices and \(b\) nonempty rows, peeling retains at least
  \(K-aM/(4n)-bM/(4p)\). At the original widths with acyclic constraints and
  both occupied supports fitting, losing at most \(M/4\) still gives an
  indexed witness with at least \(M/4\), both budgets and all four frozen caps.
  [Acyclicity under restriction](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L268) · [Peeling with occupied supports](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L289) · [Quarter-loss guarantee at the original widths](OnlineReachabilityPreservers/HalfBridgeArrivalOrder.lean#L335).
- An arrival constraint survives an incidence deletion exactly when some
  pre-deletion bridge on the pieces retains every required corner occurrence.
  Fix any injective ranking of the pieces. It respects the surviving constraints
  exactly when the deletions hit every original bridge whose final arc ranks
  earlier than its river. If the deletions hit every such bridge through \(k\)
  and cost at most \(M/18\) actual incidences at the original widths, the
  indexed half-\(k\)-free witness retains at least \(M/32\), both original
  budgets and all four frozen caps.
  [Survival of an arrival constraint](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L35) · [Exact cover for a ranking](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L62) · [Frozen cleaning from an incidence cover](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L83).
- Choose a set of arrival edges whose removal makes the graph acyclic.
  For each chosen edge, delete on its final arc piece every vertex shared
  with its river piece. Each bridge giving the edge uses one of those
  occurrences. The surviving graph is a subgraph of the graph with the
  chosen edges removed. If the sum of the selected intersection sizes
  is at most \(M/18\), this gives the indexed \(M/32\) guarantee for simple
  input of mass at least both positive budgets, with all four frozen caps.
  [Count of erased incidences](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L137) · [Surviving constraints](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L146) · [Frozen cleaning from selected edges](OnlineReachabilityPreservers/HalfBridgeArrivalRepair.lean#L169).
- Start with simple rows excluding half-bridges through five. Each copied
  comparison projects to a comparison on the same original row. The
  sufficient rank test at each vertex compares the river and final arc
  of a full three-bridge ending there and the start and return rows of
  a two-step return. Weak increase on these edges preserves half-five
  exclusion when a vertex and rank determine its copy. Every assignment
  in this test is constant on each strongly connected component. The
  component ranks distinguish all different components.
  [Terminal constraint graph](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L13) · [Half-five copy preservation](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L158) · [Forced equalities within components](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L174) · [Exact component ranks](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L215).
- The explicit rank assignment copies each occurrence to its vertex and
  assigned rank. An example on six rows already excludes half-bridges at
  every size. A three-bridge and a two-step return force equal ranks for
  two rows at vertex 2. The assigned ranks at that vertex decrease on the
  two last rows, both of which end a comparison there. The local test
  still gives half-five exclusion on the copied family.
  [Vertex copying by rank](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L238) · [Original exclusion](OnlineReachabilityPreservers/HalfFiveTerminalRankExample.lean#L35) · [Rows in the same terminal component](OnlineReachabilityPreservers/HalfFiveTerminalRankExample.lean#L65) · [Half-five exclusion after copying](OnlineReachabilityPreservers/HalfFiveTerminalRankExample.lean#L77) · [Ranks decreasing in arrival order](OnlineReachabilityPreservers/HalfFiveTerminalRankExample.lean#L84).
- A four-row family on six vertices excludes all full bridges. Its first
  two rows share vertices 0 and 1 in reverse order. At each of these
  vertices, return edges put both rows in one strongly connected component.
  Every assignment passing the terminal rank test therefore gives these
  two rows two common copied vertices. The test by itself can preserve
  half-five exclusion while leaving repeated intersections.
  [Original full exclusion](OnlineReachabilityPreservers/HalfFiveTerminalRankCoincidence.lean#L28) · [Two terminal cycles](OnlineReachabilityPreservers/HalfFiveTerminalRankCoincidence.lean#L41) · [Forced common copies](OnlineReachabilityPreservers/HalfFiveTerminalRankCoincidence.lean#L55).
- The degree-copy test can use a smaller graph. Keep both rank comparisons
  only for a three-bridge ending at the vertex followed by a two-step
  return to it, with five distinct rows and the returning row earlier
  than the river. Every projected half-five obstruction produces this
  pattern. The same weak-rank inequalities still preserve half-five
  exclusion. The smaller graph is empty at any vertex with no full
  three-bridge ending there, including every vertex of the four-row example.
  [Collision patterns](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L31) · [Subgraph of the broad test](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L63) · [Half-five preservation with the smaller graph](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L253) · [Empty smaller graph in the example](OnlineReachabilityPreservers/HalfFiveTerminalRankCoincidence.lean#L78).
- For simple half-five-free input, an explicit degree-copy assignment
  preserves half-five exclusion exactly when it realizes none of the
  projected terminal patterns. A pattern is realized when ranks match
  at all five joins, including the two joins with the river, and the
  two projected terminal copies have distinct ranks. Lean lifts each
  realized pattern to a half-five bridge and recovers a realized pattern
  from each forbidden bridge among the copies.
  [Realized joins](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L325) · [Lift to a forbidden half-five](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L370) · [Exact copy criterion](OnlineReachabilityPreservers/HalfFiveTerminalRank.lean#L449).
- At half cutoff five, choose an offset independently at each vertex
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
- The degree shift can also break a join away from the terminal. Assign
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
- At each vertex, put the rows involved in any projected collision constraint
  first in its degree packing order. If those rows fit into one block of
  the original width, all collision rank inequalities hold. Each copy degree
  is within the cap, and projection recovers every original row. For simple
  half-five-free input of mass at least both positive budgets with path
  lengths already within the original cap, the construction gives an indexed
  witness of mass at least \(M/4\) with both budgets and all four frozen caps.
  [Constrained rows](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L20) · [Degree cap](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L182) · [Half-five exclusion](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L189) · [Frozen witness with capped path lengths](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L215).
- To handle long rows after degree packing, protect both endpoints of each
  comparison reversed on another copied row. Put the protected vertices
  first in the packing order, then keep the original order within each piece.
  If the protected vertices of every row fit the path width, the pieces
  preserve half-five exclusion in parent arrival order. When both protected
  supports fit their widths, these two packings keep every incidence before
  restriction and peeling. For simple half-five-free input of mass at least
  both positive budgets, the indexed witness has both original budgets,
  all four frozen caps and mass at least \(M/16\).
  [Protected path vertices](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L373) · [Half-five path splitting](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L416) · [Exact mass](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L403) · [Frozen cleaning with both packings](OnlineReachabilityPreservers/HalfFiveTerminalPacking.lean#L493).
- The usual nested split example can be padded to six vertices and ten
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
- On this same six-vertex example, packing the reversed corners
  keeps both prescribed widths and the original arrival order. The
  packed pieces exclude half-bridges through five and give the frozen
  witness of mass at least \(10/16\) with both budgets and all four caps.
  [Prescribed packings](OnlineReachabilityPreservers/HalfFiveTerminalPackingExample.lean#L53) · [Ordinary split and packed pieces](OnlineReachabilityPreservers/HalfFiveTerminalPackingExample.lean#L72) · [Frozen witness](OnlineReachabilityPreservers/HalfFiveTerminalPackingExample.lean#L82).
- The midpoint obstruction also occurs at both prescribed widths in a
  literal family. Add one extra vertex to the split row and 41 distinct
  singleton rows. The input has 49 vertices and 45 distinct nonempty
  rows of mass 56. It excludes half-bridges through four and both
  factor-four widths are four. On the resulting pieces, the size-three
  and size-four bridges impose a directed two-cycle. Every arrival order
  fails at cutoff four and above. Four disjoint two-vertex rows give a
  separate literal witness of mass eight, full exclusion at every size,
  both original budgets and all four frozen caps.
  [Literal input parameters](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L23) · [Original half-four exclusion](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L88) · [Cyclic constraints at both widths](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L177) · [Separate literal witness](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L193).
- Deleting vertex 5 from the row \([2,5]\) leaves mass 55 and removes the
  size-three constraint. The size-four bridge still violates the original
  arrival order. From cutoff four onward its river-to-final-arc comparison
  is the only constraint. The new order after this deletion gives an
  indexed witness at every cutoff, with mass at least \(56/32\), both
  original budgets and all four frozen caps.
  [Retained mass](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L355) · [Half-four bridge in the retained order](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L321) · [Exact retained constraint](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L328) · [Frozen witness after reordering](OnlineReachabilityPreservers/HalfBridgeArrivalObstruction.lean#L367).
- In the indexed convention, pad the four midpoint rows with eight empty
  labels. The input has seven vertices, twelve row labels and mass 14.
  It excludes half-bridges through four. At its original degree and path
  widths eight and four, two bridges impose opposite arrival orders.
  The loss bound \(M/18\) allows zero deletions in this example, so
  every sublist family within that loss bound still has cyclic constraints
  at cutoff four and above. The unrestricted half-four cleaning result
  supplies a separate witness at cutoff four.
  [Input parameters](OnlineReachabilityPreservers/HalfBridgeArrivalBudgetAudit.lean#L14) · [Original half-four exclusion](OnlineReachabilityPreservers/HalfBridgeArrivalBudgetAudit.lean#L19) · [Failure of the small-deletion premise](OnlineReachabilityPreservers/HalfBridgeArrivalBudgetAudit.lean#L86) · [Unrestricted half-four cleaning](OnlineReachabilityPreservers/FrozenHalfFourCleaning.lean#L469).
- After [deletions from the fixed degree copies](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2620),
  test for short returns in the pieces of the retained rows. If the
  copied input has the required bridge exclusion, at most \(M/18\)
  incidences are deleted, and the surviving pieces pass the test,
  the cleaned witness keeps \(M/32\) with both original budgets and
  all four original-average caps.
  In half mode, [test earlier-block returns after the same deletions](OnlineReachabilityPreservers/BackwardCopyReturns.lean#L249).
  The starting input has half exclusion through the cutoff. With retained
  copied rows passing both return tests, the \(M/32\) guarantee applies
  even if degree copying introduced a forbidden bridge before deletion.
- For simple paths with the matching bridge exclusion and incidence mass
  \(M\) at least both positive budgets, the cuts can move around individual
  short returns within a row. Pack whole runs between safe boundaries.
  If each run fits into one original mean path length, keep at least
  \(M/16\). At the wider
  factor-four cap the bound is \(M/54\). If longer runs carry at most
  \(M/56\) incidences, delete them first and keep at least \(M/108\).
  All three results preserve both budgets and all four original-average
  caps. They retain the input bridge exclusion through the cutoff, with
  the degree split conditions for half bridges.
  [Cutting between short-return runs](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1790)
  · [Choosing safe boundaries after copying degrees](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2236)
  · [Deleting long runs from fixed degree copies](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2352)
  · [Clipping only the excess of each copied run](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L2530)
  · [After removing long runs](OnlineReachabilityPreservers/ComponentSplitCleaning.lean#L1846).
- [`lemma24_left_injective`, `lemma24_right_monotone`](OnlineReachabilityPreservers/IntersectionOrder.lean)
  order the intersection chains on each pair of outer paths in Appendix A.
  [`lemma26_chain_lower` and `lemma27_acyclic`](OnlineReachabilityPreservers/PairwiseInitial.lean)
  prove the initial incidence bound on systems with a common vertex order by
  counting high-degree incidences with enough predecessors. The same module's
  `pairwise_initial` proves an online `O(n + (np)^(2/3))` edge bound on general
  digraphs, with the exact cubic inequality stated in Lean.
- [`lemma28_from_incidence`, `lemma28_mean_lower`, and `lemma41_branch_count`](OnlineReachabilityPreservers/ClosePairs.lean)
  give the finite close-pair and sampled-subsystem counts used in Appendices A
  and B for systems with a common vertex order. Summing over the base paths
  gives the numerator of the uniform expectation. In the dense regime the
  expectation is at least the squared product of the two averages divided by
  `4096`. The proof also retains the factor that grows with the window size.
  The full-bridge-free proof
  bounds the contribution by the ordered pairs of vertices on the restricted paths.
- [`theorem38_root`, `theorem38_exponent_limits`, and `theorem43_exponent_limit`](OnlineReachabilityPreservers/ExponentLimits.lean)
  check the online cubic root and both arithmetic iterations.
  [OfflineBound](OnlineReachabilityPreservers/OfflineBound.lean) applies each
  Appendix B update to acyclic full-bridge-free systems, including the
  integer branching window, split budgets, and sparse regimes.
- [`lemma37_acyclic_update` and `theorem38_acyclic_iteration`](OnlineReachabilityPreservers/OnlineBound.lean)
  prove the corrected Appendix A update and each finite online iterate.
  The chosen integer window scales with the constant in the inductive estimate.
  The lower mean absorbs the linear contribution and the two window
  exceptions give the claimed rates directly.
- [`theorem1_rounded` and `theorem1_limiting_rate`](OnlineReachabilityPreservers/OnlineSharp.lean)
  prove both adaptive online edge bounds for the actual forward-growth
  preserver on arbitrary finite digraphs, at every prefix. The limiting proof
  chooses one nonnegative slack function of the vertex count that tends to
  zero and works for every demand count. The small-demand bound keeps the
  coefficient of the linear term fixed.
- [`theorem14_acyclic_overlay_lower`](OnlineReachabilityPreservers/AcyclicOverlay.lean)
  checks the reverse construction in a common vertex order. Any preserver of
  the endpoint demands must retain exactly the total incidence count minus
  the path count in consecutive edges.
- [`theorem14_offline_extremal_lower`](OnlineReachabilityPreservers/OfflineBridgeConverse.lean#L315)
  proves the unrestricted converse. For every \(n\ge2\) and \(0\le p\le n^2\),
  one DAG on exactly \(n\) vertices with \(p\) distinct demands forces at
  least one twenty-fourth of the maximum fully bridge-free incidence mass.
  The [common-order construction](OnlineReachabilityPreservers/OfflineBridgeConverse.lean#L209)
  removes at most two incidences per vertex and keeps the last vertex
  of each nonempty path. A spanning path supplies the lower bound when
  the maximum mass is below \(6n\).
- For a fully bridge-free family of nonempty simple paths, let \(M\) be its
  incidence mass, \(n\) its vertex count, and \(J\) the total number of visits
  to strongly connected components of the precedence graph, counted once
  per path and component. For \(n\ge 2\), \(1\le p\le n^2\), and
  \(M\le C(n+J)\), a DAG on exactly \(n\) vertices with \(p\) distinct demands forces
  \(M\le 14C|E(H)|\) for every preserver \(H\). A component-wise linear
  bound suffices for this hypothesis. Applying that condition after
  opposite-intersection pruning gives factor \(28C\).
  [Component lower bounds](OnlineReachabilityPreservers/OfflineComponentOrders.lean#L246).
- The component condition has an [unbounded obstruction](OnlineReachabilityPreservers/OverlayLowerAudit.lean#L509).
  A lattice family with private return paths has \(M/(n+J)\) growing
  with the number of layers. Every path lies within one component and
  opposite-intersection pruning retains the entire family.
- [`theorem14_dag_compression` and `offline_pairwise_initial`](OnlineReachabilityPreservers/OfflineIndependence.lean)
  prove the constructive independence reduction on DAGs and its initial
  offline pairwise consequence on arbitrary digraphs. The algorithm deletes
  each dispensable edge and the proof assigns the surviving edges to requests
  that require them. The resulting acyclic system has size `m+p` and is fully
  bridge-free.
- [`theorem14_extremal_lower_in_linear_regimes`](OnlineReachabilityPreservers/OfflineConverseRegimes.lean)
  proves the converse for arbitrary simple local path orders when `p² ≤ K n`
  or `n² ≤ K p`, with `n ≥ 2`, `1 ≤ p ≤ n²`, and `K ≥ 1`.
  For a universal constant `C`, a DAG with exactly `n` vertices and `p`
  distinct demands forces at least `1/(C K)` of the mass of every simple
  path system that excludes full bridges through size four. Theorem 43
  bounds that mass by a linear term in each regime.
- [`layered_offline_lower`](OnlineReachabilityPreservers/OverlayLowerAudit.lean)
  gives DAGs on \(4(L+1)L^5\) vertices with \(L^6\) distinct feasible demands
  that force exactly \(L^7\) edges for every positive integer \(L\). This gives
  a superlinear lower bound when the vertex and demand counts are comparable.
- [`offline_lower_all_sizes_with_linear`](OnlineReachabilityPreservers/OfflineLatticeLower.lean)
  varies the layer and slope counts independently. For every \(n\ge2\) and
  \(1\le p\le n^2\), a DAG with exactly those counts forces
  \(\Omega(n+p+n^{2/3}p^{1/2})\) edges, with one absolute constant.
- [`lemma14_overlay_no_constant`](OnlineReachabilityPreservers/OverlayLowerAudit.lean)
  checks fully bridge-free simple path families for which the cited overlay
  and its distinct endpoint demands admit preservers arbitrarily smaller
  than the total incidence count minus the demand count.
- [`theorem4_rounded` and `theorem4_sharp`](OnlineReachabilityPreservers/OfflineSharp.lean)
  prove both offline edge bounds for the constructed preserver on arbitrary
  finite digraphs. Two acyclic updates suffice for the rounded bound.
  A single invariant constant gives the limiting rate
  `O(n + n^(3/4) p^(1/2) + n^(2−sqrt(2)) p^(1/sqrt(2)))`.
  The limiting exponents have zero slack. The exact list evaluator has a
  polynomial source-level work bound.
  [List evaluator for general digraphs](OnlineReachabilityPreservers/SccLiftListWork.lean#L1022).
- [`lemma37_first_term`, `lemma37_third_term`, and `lemma42_third_term`](OnlineReachabilityPreservers/BootstrapArithmetic.lean)
  verify the rearrangements of those individual branching-count terms.
  The third term of Lemma 42 gives vertex exponent `1/(b+1)`, the exponent
  implicit in Theorem 43. [OfflineArithmetic](OnlineReachabilityPreservers/OfflineArithmetic.lean)
  checks the complete three-term scalar comparison, including absorption of the
  logarithmic term into the two updated powers.
- [`lemma30_integral_square_sum`](OnlineReachabilityPreservers/IntegralMajorization.lean)
  checks the integral majorization step with explicit integrability hypotheses.
  [`lemma31_acyclic_moment`](OnlineReachabilityPreservers/SecondMoment.lean)
  proves the second-moment estimate given the inductive bound on subfamilies.
  It orders the actual path lengths and bounds four clipped powers with
  finite sums and integrals.
- [BranchingDegrees](OnlineReachabilityPreservers/BranchingDegrees.lean)
  checks the predecessor count and average in Lemmas 32–33 under the
  inductive size bound and a maximum-degree cap. It also proves the dyadic
  upper bound on off-base tuples in terms of the path moments of sampled
  vertex sets. A finite square-root triangle inequality retains each bucket
  moment without a separate factor for the number of buckets.
  [OffBaseMoment](OnlineReachabilityPreservers/OffBaseMoment.lean) expresses
  those inequalities as uniform means of the actual bucket statistics.
  [OffBaseAverage](OnlineReachabilityPreservers/OffBaseAverage.lean)
  proves the three off-base powers with no logarithmic loss and combines
  them with the on-base estimate by partitioning the qualifying tuples.
- [OnBaseCounting](OnlineReachabilityPreservers/OnBaseCounting.lean)
  proves the source-restricted bound for the actual systems in Lemma 35
  and counts tuples with their second endpoint on the base. The proof
  groups them by the left branching degree and charges each group to
  important incidences in the induced system.
  [OnBaseAverage](OnlineReachabilityPreservers/OnBaseAverage.lean) sums both
  sides of the dyadic threshold geometrically. Under the inductive incidence
  bound and uniform caps, the resulting expectation is bounded by a constant
  times `ℓ²d² + ℓ^(3/2)d²h^(5/4)` with no logarithmic loss.
- [Regularization](OnlineReachabilityPreservers/Regularization.lean)
  verifies an acyclic upper-cap reduction for Appendices A and B. Splitting
  vertices and consecutive path blocks preserves every incidence and both
  bridge conditions at every size. The new sizes are at most twice their
  original values, and each cap is at most four times the corresponding new average.
- [OfflineMoment](OnlineReachabilityPreservers/OfflineMoment.lean)
  checks the logarithmic second-moment bound and the resulting upper count
  on the actual offline sample. The proof uses the inductive size bound on
  full-bridge-free subfamilies and an ambient sample size at least the degree cap.
- [`lemma20_opt_squared` and `lemma22_hub_count`](OnlineReachabilityPreservers/SteinerCounting.lean)
  prove the terminal-counting lower bounds used in the Steiner application.
  [`lemma29_square_sum`](OnlineReachabilityPreservers/Majorization.lean) proves
  the weak-majorization step used in Appendix A.

Here `p` counts processed requests. For the paper's ordered set of distinct demands,
this is its demand cardinality. The model admits self-pairs and unreachable pairs.
Theorem 9 holds for an arbitrary pointwise DAG budget. Keep every original
vertex and request, and for each condensation edge put an auxiliary edge
between every pair of vertices in its two components. The auxiliary graph
is acyclic. The original connectors handle requests within a component,
and each purchased auxiliary edge needs at most one original representative.
This preserves all budget parameters and adds at most `2n` edges. Direct
SCC contraction can lower the number of endpoints, so the earlier contracted
construction uses a budget monotone in the projected counts.
[Exact Theorem 9 bound](OnlineReachabilityPreservers/DagOriginalLabels.lean#L108)
· [Online prefix guarantee](OnlineReachabilityPreservers/DagOriginalLabels.lean#L66)
· [Change in endpoint count under contraction](OnlineReachabilityPreservers/DagOriginalLabels.lean#L124)
· [Contracted variant](OnlineReachabilityPreservers/DagReduction.lean#L202).

The algorithms are executable bounded searches on finite sets. The graph searches
iterate at most `n` times over finite vertex and edge sets, with a deterministic
minimum choice. SCC labels, internal trees, and crossing representatives depend
only on the input graph and can be precomputed. The [Steiner replay](OnlineReachabilityPreservers/SteinerDistanceReplay.lean)
also bounds weighted capacity-table construction and reuse, graph searches, and
original weight reads by a polynomial at fixed height. A separate native
implementation replays each Section 5 prefix on the original unary
graph and the same fair tape. Its work bound charges the native
transition counts, the bit requests and each written input symbol.

## Source and verification

The [statement map](STATEMENT_MAP.md) records the paper's claims, dependencies,
and remaining proofs. The [source notes](SOURCE_NOTES.md) record exact discrepancies.
[SourceAudit](OnlineReachabilityPreservers/SourceAudit.lean) verifies the counterexample
and corrected tail inequality for Lemma 25 and the recurrence discrepancy in Theorem 38.
[SplitAudit](OnlineReachabilityPreservers/SplitAudit.lean) checks that the path
split printed in Lemmas 23 and 39 can introduce a forbidden bridge in a general
path system.
An exact half-four maximizer on four vertices and three paths has nine
incidences. An allowed balanced degree split followed by the printed
mean-width midpoint split creates a forbidden half-four bridge on that
maximizer. The replacement cleaning proof still applies at cutoff four.
[Exact maximum](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L86)
· [Forbidden bridge after the printed split](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L146).
At the same budgets the full maximum is nine. With the interpretation of
subpaths as disjoint subsequences, the two opposite spanning rows of a
full maximizer can split into a full four-bridge.
[Exact full maximum](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L169)
· [Bridge after disjoint subsequence splits](OnlineReachabilityPreservers/ExtremalMeanSplitAudit.lean#L247).
For four vertices and five paths at any cutoff of at least three, the full
extremum equals eleven and the half extremum equals twelve. Both witnesses
have distinct nonempty rows. Both upper bounds also apply with fewer vertices
or paths.
[Full upper bound](OnlineReachabilityPreservers/FourVertexBridgeExtrema.lean#L289)
· [Full witness](OnlineReachabilityPreservers/FourVertexBridgeExtrema.lean#L316)
· [Half upper bound](OnlineReachabilityPreservers/HalfSaturatedComparisons.lean#L183)
· [Half witness](OnlineReachabilityPreservers/FourVertexBridgeExtrema.lean#L372).

At full cutoff three, the exact number of distinct nonempty simple rows
on \(n\) available vertex labels can be any \(p\le n+2\lfloor n/2\rfloor\lceil n/2\rceil\).
The longer rows have distinct first steps and these steps contain no
transitive directed triangle. Both orientations across two balanced
parts, together with the singletons, attain the bound at cutoff three.
[Upper bound for every full cutoff from three](OnlineReachabilityPreservers/FullThreeLiteralFeasibility.lean#L178)
· [Exact cutoff-three feasibility](OnlineReachabilityPreservers/FullThreeLiteralFeasibility.lean#L313).

The same row capacity holds at half cutoff three, and bounds every
higher half cutoff. For consecutive comparisons, a transitive triangle
puts its shortcut before the final step. Opposite arrows between two
starting vertices with a common target would force both orders of the
same two rows. A doubled edge therefore has disjoint out-neighborhoods.
Deleting its endpoints removes at most two links per other vertex.
The total number of consecutive comparisons is at most
\(2\lfloor n/2\rfloor\lceil n/2\rceil\). This also bounds mass above
the nonempty row count. Exact half-three feasibility follows by using
the existing full-three construction.
[Consecutive-step count](OnlineReachabilityPreservers/HalfThreeLiteralCapacity.lean#L302)
· [Mass bound](OnlineReachabilityPreservers/HalfThreeLiteralCapacity.lean#L318)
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




Put \(q=\min(n,p)\). A literal full system of mass \(M\) at cutoff
\(k\ge3\) has a distinct nonempty full witness of mass \(W\) within both
budgets, with all-size exclusion and \(\min(k,q)M\le2qW\). When \(p\le n\),
retaining whole rows improves the right side to \(qW\). These inequalities
concern incidence mass. The witness mass is at most \(M\).
[All-size mass bound](OnlineReachabilityPreservers/LiteralFullCutoffComparison.lean#L78)
· [Whole-row restriction](OnlineReachabilityPreservers/LiteralFullCutoffComparison.lean#L13).

For full exclusion at every size, the exact capacity is
\(n+\max(2(n-1),\lfloor n^2/4\rfloor)\) for \(n\ge1\), and zero when
\(n=0\). Each longer row supplies a distinct first arc. In the graph of these
selected arcs, deleting any arc destroys reachability between its
endpoints. The upper bound uses two connector trees per
strongly connected component and Mantel's theorem on the condensation.
A bidirectional star or one-way balanced bipartite arcs, together with
singletons, attain the bound. A finite cutoff covering either entire
budget has the same exact feasibility condition.
[All-size capacity](OnlineReachabilityPreservers/AllSizeLiteralFeasibility.lean#L112)
· [Finite cutoff covering a budget](OnlineReachabilityPreservers/AllSizeLiteralFeasibility.lean#L137).

At every full cutoff of at least three, simple indexed rows of length
at least three contribute \(o(n^2)\) incidences uniformly in the row budget. The first
three vertices give edge-disjoint tripartite triangles. Full-three
exclusion rules out any additional triangle, so triangle removal bounds
the number of long rows. The squared-length bound then controls their
mass. The total mass is at most \(2p+o(n^2)\).
[Long-row mass](OnlineReachabilityPreservers/FullThreeLongRows.lean#L173)
· [Total mass](OnlineReachabilityPreservers/FullThreeLongRows.lean#L198).

For \(p\le\lfloor n^2/4\rfloor\), one-way bipartite pairs attain mass \(2p\)
with exactly \(p\) distinct nonempty rows and full exclusion at every
size. Together with the upper bound, this gives mass \(2p+o(n^2)\) for
every full cutoff of at least three. If the starting mass satisfies
\(M>8p\) and \(M\ge\eta n^2\) for fixed \(\eta>0\), the starting lower
length cap forces every output row to be long. For any fixed positive
integer \(r\) and sufficiently large \(n\), such full outputs within the
vertex budget have mass below \(M/r\). The half-side density bound below
excludes those starting parameters at unbounded vertex budgets.
[Pair-capacity mass bound](OnlineReachabilityPreservers/FullThreeFrozenMassAudit.lean#L70)
· [Starting-average obstruction](OnlineReachabilityPreservers/FullThreeFrozenMassAudit.lean#L35).

At every full cutoff of at least three, the long-row mass is at most
\(\varepsilon n\sqrt p+C_\varepsilon n\) for every \(\varepsilon>0\). The
proof uses three blocks of width \(\lfloor L/3\rfloor\) in each row of
length \(L\) and counts a packing of edge-disjoint triangles. This gives
\(o(n\sqrt p)\) uniformly over outputs within both original budgets as
\(p\) grows. For outputs subject to the starting lower length cap,
\(M\ge\eta n\sqrt p\) and \(M>8p\) now suffice for the same conditional
obstruction to constant retention. The half-side bound below also
excludes these starting parameters at unbounded path budgets.
[Uniform mass bound](OnlineReachabilityPreservers/FullThreeBlockMass.lean#L361)
· [Obstruction at mass of order \(n\sqrt p\)](OnlineReachabilityPreservers/FullThreeBlockMass.lean#L389).

For last-arc half exclusion through size three, the first three vertices
of each long row give a positive bipartite matching at each final vertex.
The matching consists of first-to-middle edges from rows ending at that
vertex.
The original arrival ranks give endpoint weights whose sum is positive
exactly on the matching edges in the graph of all first-to-middle edges.
Conversely, such matchings with pairwise disjoint edge sets give one
distinct three-vertex row per edge on three tagged vertex parts, with
half-bridge exclusion at every size. This characterizes the possible
long-row count up to a factor of three in the vertex budget.
[Extraction from arbitrary rows](OnlineReachabilityPreservers/PositiveMatchingHalfRows.lean#L308)
· [Construction from matching weights](OnlineReachabilityPreservers/PositiveMatchingHalfRows.lean#L138).

Quadratic shifts in dimension \(d\) give explicit half-free families
of distinct length-three rows at every cutoff. The exact counts give
mass of order at least \(n^{2-2/(d+2)}\) for fixed positive \(d\)
and growing box size. The rows have mean length three.
[Quadratic shift witnesses](OnlineReachabilityPreservers/QuadraticShiftHalfRows.lean#L200)
· [Integer-power mass bound](OnlineReachabilityPreservers/QuadraticShiftHalfRows.lean#L237).

Splitting each row into complete contiguous triples preserves the
exclusions through size three. For original lengths \(L_i\), this gives
exactly \(\sum_i\lfloor L_i/3\rfloor\) triples, at least one fifth of
the long-row mass. They yield positive matching families in half mode
and induced matching families in full mode. In particular, a half input
with \(M\ge\eta n^2\) and \(M>8p\) would give at least \(\eta n/8\)
positive matchings each of size at least \(\eta n/8\) in a bipartite
graph with parts of size \(n\). The matchings have disjoint edge sets.
[Half mass reduction](OnlineReachabilityPreservers/ThreeBlockMatchingReduction.lean#L66)
· [Full mass reduction](OnlineReachabilityPreservers/ThreeBlockMatchingReduction.lean#L81)
· [Necessary matching sizes](OnlineReachabilityPreservers/ThreeBlockMatchingReduction.lean#L143).

For every half cutoff of at least three, arbitrary simple indexed rows
have \(M\le8(n+p)\) or \(M^3\le1024(np)^2\). The count uses upstream
vertices on later-arriving branches, with no regularity assumption.
For each fixed \(\eta>0\), mass \(M\ge\eta n\sqrt p\) therefore forces
\(p\ge\delta n^2\) for a positive \(\delta\) once \(p\) is sufficiently
large. In particular, the strengthened lower-cap obstruction would
still require quadratic path density on the half side.
[Half-three mass bound](OnlineReachabilityPreservers/HalfThreeUpstreamMass.lean#L347)
· [Necessary path density](OnlineReachabilityPreservers/HalfThreeUpstreamMass.lean#L378).

Positive matching fibers on two \(n\)-vertex sides with at most \(n\)
colors have \(o(n^2)\) edges. Sort each matching by its left weights.
A later left endpoint and an earlier right endpoint have no edge
between them. In a dense regular pair of parts, this forces each
retained matching edge near the end of the order on its left part or
near the beginning on its right part. Counting those extremes once
per part gives the bound. For simple indexed input, the contiguous
triple reduction gives \(o(n^2)\) long-row mass and total mass at most
\(2p+o(n^2)\) for every half cutoff of at least three. When \(M>8p\), mass is \(o(n^2)\) as \(n\)
grows and \(o(n\sqrt p)\) as \(p\) grows. This rules out both stated
density regimes for counterexamples to the original-average Lemma 39.
The general comparison with the literal \(H\) benchmark remains open.
[Positive matching density](OnlineReachabilityPreservers/PositiveMatchingDensity.lean#L174)
· [Half long-row mass](OnlineReachabilityPreservers/PositiveMatchingDensity.lean#L249)
· [Total mass](OnlineReachabilityPreservers/PositiveMatchingDensity.lean#L275)
· [High mean and large vertex budgets](OnlineReachabilityPreservers/PositiveMatchingDensity.lean#L288)
· [High mean and large row budgets](OnlineReachabilityPreservers/PositiveMatchingDensity.lean#L301).

For each fixed \(\delta>0\), when \(p\ge\delta n^2\) and \(n\) is
sufficiently large, simple indexed half families have mass at most \((2+\varepsilon)p\) for
any fixed \(\varepsilon>0\). Within the one-way pair capacity, an all-size
full-free witness of exactly \(p\) distinct pairs comes within a factor
\(1+\varepsilon\) of the half maximum. For large \(n\), the
positive-density result also chooses an exact literal half maximizer
from any feasible half family and gives a distinct nonempty full-free
witness within both budgets.
It keeps at least \(M/8\) and all four starting-average caps, with full
exclusion at every size. These results use half cutoff at least three.
[Relative mass bound](OnlineReachabilityPreservers/DensePathBudgetFrozenFull.lean#L14)
· [Near-sharp pair witness](OnlineReachabilityPreservers/DensePathBudgetFrozenFull.lean#L29)
· [Original-average caps at the maximum](OnlineReachabilityPreservers/DensePathBudgetFrozenFull.lean#L51).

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

The half long-row mass is also \(o(n\sqrt p)\) as \(p\) grows, uniformly
in the vertex budget and for all half cutoffs of at least three. This
applies to every simple indexed family. Keep the rows of length at least
three in arrival order, and call their count \(p'\). If their mass is a
fixed positive fraction of \(n\sqrt p\), then \(p'\) grows and the
upstream bound gives \(p'\ge\delta n^2\) for some \(\delta>0\). Their mass
is at least \(3p'\), which contradicts the quadratic path-density bound
with a sufficiently small error. Consequently total mass is at most
\(2p+o(n\sqrt p)\). The long-row estimate also holds uniformly within
both smaller output budgets.
[Long rows at the \(n\sqrt p\) scale](OnlineReachabilityPreservers/HalfThreeLongMassScale.lean#L13)
· [Smaller budgets](OnlineReachabilityPreservers/HalfThreeLongMassScale.lean#L107)
· [Total mass](OnlineReachabilityPreservers/HalfThreeLongMassScale.lean#L132).

For large vertex budgets relative to the path budget, a hexagonal grid
gives degree three on at most \((2w-1)^2\) vertices. Its \(3(2w-1)\)
indexed rows have length between \(w\) and \(2w-1\) for \(w\ge1\). Orient the
three line families down, right, and up-left. A two-step detour along
the other two directions cannot follow the river's direction. This
gives full exclusion through size three and mass three times the
number of vertices.
[Full-three exclusion](OnlineReachabilityPreservers/FullThreeHexGrid.lean#L117)
· [Degree and length](OnlineReachabilityPreservers/FullThreeHexGrid.lean#L137)
· [Budgets and incidence mass](OnlineReachabilityPreservers/FullThreeHexGrid.lean#L252).

At cutoff three, take positive path budget \(p\), \(8p\le n\), and
\(p(p-1)\le108n\). If the exact-count literal half family is feasible,
its attained maximum \(M\) has a literal full-three witness within both
budgets, retaining at least \(M/8\) and meeting all four original-average
caps. Low mass uses the existing construction. If \(M>8n\), the degree
moment gives \(M\le12n\) and \(p^2>40n\). A hexagonal grid of width
\(\lceil M/(4p)\rceil\) fits, and disjoint copies give the retention bound.
[Copying finite regular witnesses](OnlineReachabilityPreservers/FullThreeHexGridCleaning.lean#L69)
· [Hexagonal grid witness](OnlineReachabilityPreservers/FullThreeHexGridCleaning.lean#L173)
· [Literal maximum at large vertex budgets](OnlineReachabilityPreservers/FullThreeHexGridCleaning.lean#L186).

Listing both directions of each horizontal and vertical line gives a
degree-four square grid with \(4w\) indexed rows of length \(w\) on
\(w^2\) vertices. It excludes full bridges through size three. For a
feasible exact-count literal half-three maximum, \(0<p\le n\) and
\(p(p-1)\le208n\) suffice for a literal full-three witness retaining
at least \(M/8\), with both budgets and all four original-average caps.
At width two, every arrival permutation of the eight directed sides
contains a half-four bridge. The latest directed side is the river and
the other three sides give the detour.
[Full-three square](OnlineReachabilityPreservers/FullThreeSquareGrid.lean#L86)
· [Half-four obstruction in every order](OnlineReachabilityPreservers/FullThreeSquareGrid.lean#L132)
· [Literal comparison through size three](OnlineReachabilityPreservers/FullThreeSquareGrid.lean#L222).

At cutoff three and comparable positive budgets, the witness-average
form of Lemma 39 holds with its literal half benchmark. For a field of
size \(q\), the affine lines with directions \((1,s,s^2)\) give \(q^3\)
distinct simple rows on \(q^3\) vertices, each row and vertex carrying
\(q\) incidences. Two lines share at most one vertex. Three distinct
lines cannot meet at three distinct corners, by the first three
Vandermonde moments. For \(n\le Cp\) and \(p\le Cn\), choose a field of
power-of-two order whose cube fits the smaller budget and whose fourth
power fits the input mass \(M\). The full-three output fits both
budgets and keeps mass between \(M/[16(8C)^2]\) and \(M\), with the four
caps at its own averages. A single row of length \(\min(n,M)\) suffices
when the smaller budget is below eight or \(M<16\).
[Regular full-three construction](OnlineReachabilityPreservers/WengerThreeRows.lean#L128)
· [Comparable-budget witness](OnlineReachabilityPreservers/WengerThreeRows.lean#L242).

A simultaneous count of the earlier-row and upstream-vertex choices
sharpens the half estimate to \((M-2(n+p))_+^3\le48(np)^2\) at positive
budgets. In particular, for \(n=p=q^3\) with a finite field of order
\(q\ge11\), the literal half-three maximum lies between \(q^4\) and
\(4q^4\). The regular line family gives a full-three witness of mass
exactly \(q^4\) on the exact original budgets. Its degree and length
\(q\) satisfy all four caps at the starting averages of that half
maximum. This proves the starting-average case of the literal Lemma 39
at these budgets and cutoff three.
[Sharper half mass](OnlineReachabilityPreservers/HalfThreeUpstreamMass.lean#L324)
· [Starting-average witness at the literal maximum](OnlineReachabilityPreservers/FrozenWengerThree.lean#L90).

The equal field-cube conclusion holds for every finite field. At
orders two through four the ordered-pair count bounds the half
mass by \(4q^4\). At orders of at least five the latest-common-vertex
bound gives the same estimate. The full-three witness uses the exact
budgets and has mass \(q^4\) in \([M/4,M]\), with all four
starting-average caps.
[Starting-average witness at any field cube](OnlineReachabilityPreservers/AllFieldCubeFrozenFullThree.lean#L48).

Keeping the latest common vertex in each pair of intersecting rows
allows the count to use the original incidences. At cutoff three this
extends the starting-average literal Lemma 39 case to every equal
budget \(n=p\ge256^3\). With \(q=2^{\lfloor\log_8 n\rfloor}\), the
literal half maximum satisfies \(q^4\le M\), \(nq\le4M\), and
\(M\le4nq\). The full-three field witness has mass \(q^4\), fits both
budgets, and satisfies all four starting-average caps. It retains at
least \(M/32\). At the exact field cubes above, the factor four still
applies.
[Counting the latest common vertices](OnlineReachabilityPreservers/HalfThreeUpstreamMass.lean#L541)
· [Starting-average witness at large equal budgets](OnlineReachabilityPreservers/EqualBudgetFrozenFullThree.lean#L44).

The starting-average result at cutoff three also holds for unequal
budgets. Let \(b=\min(n,p)\) and \(a=\max(n,p)\). When \(b\ge512^3\)
and \(64a\le65b\), the literal half maximum exists at the exact budgets.
With \(q=2^{\lfloor\log_8 b\rfloor}\), the full-three field witness
uses \(q^3\) vertices and rows, meets all four starting-average caps,
and has mass \(q^4\) between \(M/32\) and \(M\).
[Starting-average witness at nearby budgets](OnlineReachabilityPreservers/NearBudgetFrozenFullThree.lean#L71).

When \(b=\min(n,p)\ge1024^3\) and \(2\max(n,p)\le3b\), a regular
full-three witness meets both budgets, satisfies the four starting-average
caps, and retains at least \(M/16\) at the literal half maximum.
Restricting the layers and slopes of the next larger field handles
sizes between the exact field cubes.
[Starting-average witness at comparable large budgets](OnlineReachabilityPreservers/ComparableFrozenFullThree.lean#L124).

Independent layer and slope widths extend the starting-average
conclusion at cutoff three to \(\max(n,p)\le2\min(n,p)\)
when \(\min(n,p)\ge8192^3\). The full witness meets both budgets
and all four starting caps, with mass in \([M/16,M]\) at the literal
half maximum.
[Starting-average witness at ratio at most two](OnlineReachabilityPreservers/FactorTwoFrozenFullThree.lean#L220).

For a finite field of order \(q\ge5\), cutoff three also admits the
starting-average conclusion at \((n,p)=(q^4,q^5)\) and \((q^5,q^4)\).
A quadratic incidence construction and its transpose give exact-budget
full-three witnesses of mass \(q^6\), between a quarter and all of the
literal half maximum, with all four starting-average caps.
[Quadratic construction](OnlineReachabilityPreservers/QuadraticThreeRows.lean#L152)
· [Starting-average witness at quadratic budgets](OnlineReachabilityPreservers/QuadraticThreeRows.lean#L205).

For \(q\ge16\), start from either quadratic budget pair \((N,P)\).
The same cutoff-three result holds for \(N\le n\le9N/8\) and
\(P\le p\le9P/8\). Restrict the construction to \(q-1\) layers.
The full witness fits both budgets, has mass \(q^5(q-1)\) between
\(M/4\) and \(M\), and meets the four starting-average caps.
[Starting-average witness near quadratic budgets](OnlineReachabilityPreservers/QuadraticBudgetFrozenFullThree.lean#L120).

An affine Hermitian construction gives the cutoff-three
starting-average conclusion at \((q^7,q^8)\) and \((q^8,q^7)\)
for a finite field of order \(q\ge3\). In both orientations the
full witness uses the exact budgets and has mass \(q^{10}\) between
\(M/4\) and \(M\) at the literal half maximum.
[Hermitian construction and its transpose](OnlineReachabilityPreservers/HermitianThreeRows.lean#L305)
· [Starting-average witness at Hermitian budgets](OnlineReachabilityPreservers/HermitianThreeRows.lean#L376).

For prime \(q\) and any \(k\ge2\), a moment-curve construction gives
\(q^k\) distinct simple rows on \(q^k\) vertices. Each row has length \(q\),
and each vertex has degree \(q\). The mass is \(q^{k+1}\), and the rows exclude full
bridges through \(k\). If \(q\le k\), they exclude every full bridge.
[Regular rows at a prescribed cutoff](OnlineReachabilityPreservers/PrimeMomentFullRows.lean#L575).

At equal positive budgets \(n=p\) and any fixed cutoff \(k\ge4\), a
distinct nonempty full witness keeps at least the literal half maximum
divided by \(C_k n^{3/10-1/k}\). Its mass is at most the half maximum,
and it meets all four caps at its own averages. At cutoff four this
gives a loss factor \(O(n^{1/20})\). Bertrand's postulate chooses a prime
whose \(k\)-th power fits both budgets. Disjoint singleton rows extend
the construction to the exact budgets for comparison with the half
maximum. The witness uses the regular rows themselves.
[Equal-budget half and full comparison](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L70).

For any fixed positive integer ratio bound \(A\), the same loss exponent
holds when \(\max(n,p)\le A\min(n,p)\) and the literal half maximum is
feasible. The loss factor uses \(\max(n,p)^{3/10-1/k}\), and its
constant may depend on \(A,k\). At large budgets, the prime moment
witness reserves at least half the vertex budget. A disjoint family on
those spare vertices supplies the extra rows for the comparison with
the exact half maximum. The returned witness is regular at its own averages.
[Comparable-budget half and full comparison](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L165).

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
[Sixth-root regular block](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L278)
· [All-size full witness at comparable budgets](OnlineReachabilityPreservers/DiagonalMomentComparison.lean#L328).


At either cutoff below two and feasible positive literal budgets, use
\(\min(p,n!)\) distinct spanning permutations. They give at least a
third of the unrestricted maximum and satisfy the four caps at both
the starting and the witness averages, in both exclusion modes.
[Literal boundary construction](OnlineReachabilityPreservers/LiteralShortCutoff.lean#L121).

At \(2(t+1)t^2\) vertices and \(t^3\) paths, the cited slope-ordered
lattice satisfies the all-arcs-earlier exclusion at every size. Its
\((t+1)t^3\) mass is at least a constant times \(t^{1/10}\) times
the last-arc half-four maximum at the same budgets.
[Polynomial gap](OnlineReachabilityPreservers/OrderedLatticeAsymptoticGap.lean#L70)
· [Unbounded-factor corollary](OnlineReachabilityPreservers/OrderedLatticeAsymptoticGap.lean#L129).
With three layers, four slopes and three starts or more, two three-bridges
force opposite arrival orders on a pair of lattice lines. Every reordering
of the complete lattice therefore contains a half-three bridge.
[Arrival-order obstruction](OnlineReachabilityPreservers/OrderedLatticeBridgeAudit.lean#L160).
The comparison also holds at the exact positive-slope dimensions of
Theorem 29 of Bridge Girth. On \(2\ell^3\) vertices with \(\ell^3\) lines,
the \(\ell^4\) lattice mass is at least a constant times \(\ell^{1/10}\)
times the last-arc half-four maximum.
[Positive-slope comparison](OnlineReachabilityPreservers/PositiveSlopeLattice.lean#L68).
[LocalOnlineLimit](OnlineReachabilityPreservers/LocalOnlineLimit.lean) proves
Theorem 38 for arbitrary simple paths with no half-bridge through size four.
One exponent slack depends only on the vertex count and tends to zero.
[LocalOfflineBound](OnlineReachabilityPreservers/LocalOfflineBound.lean) proves
Theorem 43 for arbitrary simple paths excluding full bridges through size
four, with the exact limiting exponent and a constant that works for every
vertex and path count.

Build from the repository root with `lake build OnlineReachabilityPreservers`.
The library is included in the repository's module index, declaration audit,
and kernel replay.

The companion PaperLab includes an interactive trace and a source-linked
proof map. Unrestricted half-bridge cleaning at the original averages
remains open from cutoff five. At the witness's own averages it remains
open from cutoff six. For positive budgets and \(k\ge2\), full cleaning
with the original averages now holds when \(4k\ge3\min(n,p)\).
It also holds when \(n\le p\) and \(5k\ge3n\), or when the original mass
is at least \(256n\) and \(5k\ge2\min(n,p)\).
At any full cutoff, keep each row’s prefix up to the original cap
\(\lfloor4M/p\rfloor\). If the resulting mass is at least \(3M/5\),
starting-average cleaning keeps at least \(M/16\). A truncated mass
of at least \(8M/15\) suffices for \(M/128\). The indexed witnesses and
the feasible literal witnesses at \(k\ge2\) preserve the cutoff and both budgets.
[Truncation and the starting averages](OnlineReachabilityPreservers/FrozenFullLengthCapped.lean#L84)
· [Literal witness for \(k\ge2\)](OnlineReachabilityPreservers/FrozenFullLengthCapped.lean#L135).
At the witness's own averages it holds when
\(Ck\ge\min(n,p)\), with a loss factor linear in the fixed positive
integer \(C\). At positive budgets and every full cutoff, select rows
of comparable length. Split only vertices in a dense group, and use
a spanning row in the sparse case. The four output-average caps hold
within both budgets. The witness retains at least \(M/(32(1+\lfloor\log_2 n\rfloor))\)
for indexed rows and \(M/(576(1+\lfloor\log_2 n\rfloor))\) for feasible
literal rows at \(k\ge2\). Both witnesses preserve the input cutoff.
At finite full cutoffs from seven, the remaining original-average cases
and a general constant-factor output-average bound are still open.
At positive feasible literal half budgets and \(k\ge4\), a distinct nonempty full witness
within both budgets controls the literal last-arc \(H\) within
\(O(n^{7/50+o(1)})\). The general constant-factor comparison in Lemma 39
remains open.
[Original-average bound](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L561)
· [Cutoff and density conditions](OnlineReachabilityPreservers/FrozenFullSupportFraction.lean#L702)
· [Output-average bound](OnlineReachabilityPreservers/FrozenFullNearCutoff.lean#L239)
· [Logarithmic indexed bound](OnlineReachabilityPreservers/FullLengthBucketCleaning.lean#L237)
· [Logarithmic literal bound](OnlineReachabilityPreservers/FullLengthBucketCleaning.lean#L270)
· [Literal half and full comparison](OnlineReachabilityPreservers/HalfFullLatticeComparison.lean#L213).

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

The variable-length entry computes the graph's decoding allowance from
its supplied words and sizes each demand from its own pair. Endpoints may
use different lengths, including leading zero bits and empty words for
zero. An invalid graph consumes no random bits. Successful traces retain
the same seed, graph, history and prefix inclusion as the typed solver.
Theorem 21 has the same expected competitive bound on each fixed feasible
trace. Recorded input work is cubic in the vertex and row counts and the
actual supplied bits, including on rejection. Total recorded work is
polynomial in those dimensions at the height chosen for fixed
\(\varepsilon\). Native execution time still requires a separate proof.
[Variable-length entry](OnlineReachabilityPreservers/SteinerBinaryVariableWordInput.lean#L175)
· [Rejected graph](OnlineReachabilityPreservers/SteinerBinaryVariableWordInput.lean#L186)
· [Exact refinement](OnlineReachabilityPreservers/SteinerBinaryVariableWordInput.lean#L207)
· [Cubic input work](OnlineReachabilityPreservers/SteinerBinaryVariableWordInput.lean#L270)
· [Variable-length Theorem 21](OnlineReachabilityPreservers/SteinerBinaryVariableWordInput.lean#L355).

The compact typed session keeps the first occurrence of each non-self
request. With the same seed, its graph agrees pointwise with the complete
replay on each feasible prefix, including repeated and self requests. Its
history contains at most \(n^2\) pairs. Self requests and repeats return the
current graph after at most a membership scan. After a feasible prefix
with a duplicate-free arc list, recorded work for a feasible arrival is
polynomial in \(n\) at fixed height, independently of the number of prior arrivals. Theorem 21
retains prefix inclusion and its expectation over the uniform finite seed.
[Exact graph refinement](OnlineReachabilityPreservers/SteinerBinaryCompactArrivals.lean#L126)
· [History bound](OnlineReachabilityPreservers/SteinerBinaryCompactArrivals.lean#L147)
· [Per-arrival work](OnlineReachabilityPreservers/SteinerBinaryCompactArrivals.lean#L160)
· [Repeated and self requests](OnlineReachabilityPreservers/SteinerBinaryCompactArrivals.lean#L227)
· [Compact-arrival Theorem 21](OnlineReachabilityPreservers/SteinerBinaryCompactArrivals.lean#L245).

The compact variable-word session checks the graph before drawing any
bits, then stores a duplicate-free arc list for the same graph and the
same seed. On one request it accepts exactly two endpoint values in
range and advances the compact state at those values. At fixed height,
with a feasible stored prefix and distinct history, recorded work per
feasible request is polynomial in the vertex count and the two current
word lengths. The same bound covers invalid endpoint values. At fixed
height, the one-time startup bound is polynomial in the vertex count,
supplied arc-row count and actual endpoint bit count, including on rejection.
[Graph rejection](OnlineReachabilityPreservers/SteinerBinaryCompactWordSession.lean#L84)
· [Accepted graph and seed](OnlineReachabilityPreservers/SteinerBinaryCompactWordSession.lean#L103)
· [Exact request step](OnlineReachabilityPreservers/SteinerBinaryCompactWordSession.lean#L67)
· [Recorded request work](OnlineReachabilityPreservers/SteinerBinaryCompactWordSession.lean#L169)
· [Recorded startup work](OnlineReachabilityPreservers/SteinerBinaryCompactWordSession.lean#L210).

The full compact word trace has the same graph and seed position as the
previous word solver on every accepted feasible trace for each stream.
It stores first non-self occurrences in reverse arrival order, with
at most \(n^2\) pairs. At fixed \(\varepsilon\), Theorem 21 preserves
accepted-prefix inclusion, bounds total recorded work by a polynomial in
the actual input size, and retains the competitive bound under the fair
bit stream.
[Compact variable-word service](OnlineReachabilityPreservers/SteinerBinaryCompactWordOnline.lean#L48)
· [Exact graph and history](OnlineReachabilityPreservers/SteinerBinaryCompactWordOnline.lean#L78)
· [Recorded total work](OnlineReachabilityPreservers/SteinerBinaryCompactWordOnline.lean#L239)
· [Compact variable-word Theorem 21](OnlineReachabilityPreservers/SteinerBinaryCompactWordOnline.lean#L295).

The compact solver can draw its seed from a finite list of bits. Each
draw takes the next bit. An invalid graph leaves the tape intact. With
valid graph words, initialization succeeds exactly when the tape covers
the seed budget. It uses precisely that prefix and leaves the suffix
untouched, even if service later rejects a demand. The result and
recorded tally equal those of the stream solver on the same prefix.
On accepted feasible traces, the polynomial recorded bound is
independent of the unused suffix length.
[Exact finite-tape sampler](OnlineReachabilityPreservers/SteinerBinarySeedTape.lean#L46)
· [Graph rejection](OnlineReachabilityPreservers/SteinerBinarySeedTape.lean#L113)
· [Exact tape result](OnlineReachabilityPreservers/SteinerBinarySeedTape.lean#L153)
· [Recorded work](OnlineReachabilityPreservers/SteinerBinarySeedTape.lean#L187).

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
The [later prefix machine](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixMachine.lean#L270)
mounts the native sampler and both phases. On feasible revealed prefixes,
it returns the [exact edge set](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixOutput.lean#L268)
for every finite tape.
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

One native run now takes the two demand keys and a capacity table
with signed flows, finds the ordered shortest residual path, and applies it to
every signed word. Its leading flag records whether a route was
found. An unreachable demand returns the original table with a
false flag. A diagonal demand succeeds with an empty path and the
same words. The table grows by at most one symbol per row, and a
uniform polynomial bounds transitions in the original input length.
The typed bounded augmentation loop also agrees with the metered
result at every fuel budget, including the exact sent count.
[Bounded source loop](OnlineReachabilityPreservers/SteinerUnaryAugmentOnceMachine.lean#L27)
· [Preserved keys and capacities](OnlineReachabilityPreservers/SteinerUnaryAugmentOnceMachine.lean#L38)
· [Exact metered result and count](OnlineReachabilityPreservers/SteinerUnaryAugmentOnceMachine.lean#L53)
· [Success and failure frames](OnlineReachabilityPreservers/SteinerUnaryAugmentOnceMachine.lean#L88)
· [Diagonal case](OnlineReachabilityPreservers/SteinerUnaryAugmentOnceMachine.lean#L97)
· [Native search and update](OnlineReachabilityPreservers/SteinerUnaryAugmentOnceMachine.lean#L258)
· [Output length](OnlineReachabilityPreservers/SteinerUnaryAugmentOnceMachine.lean#L755)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryAugmentOnceMachine.lean#L781)
· [Original-frame transition polynomial](OnlineReachabilityPreservers/SteinerUnaryAugmentOnceMachine.lean#L842).

The native augmentation loop saves the original demand keys and
uses them for every unit step. The input supplies a unary fuel
budget and the initial signed flow table. The loop stops at the
first missing residual path or when the fuel has been consumed.
It writes the exact unary count and final table of the metered
augmentation loop. The table grows by at most the original row
count per unit, giving a uniform transition polynomial in the
original framed input length.
[Fuel, demand, and input table](OnlineReachabilityPreservers/SteinerUnaryAugmentationsMachine.lean#L19)
· [Count and final table](OnlineReachabilityPreservers/SteinerUnaryAugmentationsMachine.lean#L24)
· [Native bounded loop](OnlineReachabilityPreservers/SteinerUnaryAugmentationsMachine.lean#L146)
· [Count and table growth](OnlineReachabilityPreservers/SteinerUnaryAugmentationsMachine.lean#L736)
· [Original-frame transition bound](OnlineReachabilityPreservers/SteinerUnaryAugmentationsMachine.lean#L763)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryAugmentationsMachine.lean#L769)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryAugmentationsMachine.lean#L806).

A native cut test takes one candidate arc and the raw graph and
source that define the reachable side. It runs a query for each
endpoint against the same graph. Its flag is true exactly when the
tail is reachable and the head is unreachable. A diagonal query
counts as reached. The native transition bound includes both
queries, the copies, and the discarded path words.
[Original graph and candidate arc](OnlineReachabilityPreservers/SteinerUnaryCutArcMachine.lean#L29)
· [Exact outgoing-cut predicate](OnlineReachabilityPreservers/SteinerUnaryCutArcMachine.lean#L47)
· [Native two-query test](OnlineReachabilityPreservers/SteinerUnaryCutArcMachine.lean#L163)
· [Original-frame transition bound](OnlineReachabilityPreservers/SteinerUnaryCutArcMachine.lean#L553)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryCutArcMachine.lean#L557)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryCutArcMachine.lean#L624)
· [Shared source-and-graph frame](OnlineReachabilityPreservers/SteinerUnaryCutArcMachine.lean#L639).

The native cut scan tests the original arc rows against one saved
residual graph. It retains every outgoing-cut occurrence in the
original order, including duplicates. The same list is produced
by the bit-metered cut from the corresponding signed flow table.
The native output uses the original unary endpoint words and is
no longer than the original row stream. One transition polynomial
charges all queries and copies in the original input length.
[Exact outgoing cut as a set](OnlineReachabilityPreservers/SteinerUnaryCutRowsMachine.lean#L14)
· [Exact metered cut from a signed table](OnlineReachabilityPreservers/SteinerUnaryCutRowsMachine.lean#L39)
· [Residual graph and original arc stream](OnlineReachabilityPreservers/SteinerUnaryCutRowsMachine.lean#L67)
· [Native cut stream scan](OnlineReachabilityPreservers/SteinerUnaryCutRowsMachine.lean#L182)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryCutRowsMachine.lean#L710)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryCutRowsMachine.lean#L742)
· [Output frame length bound](OnlineReachabilityPreservers/SteinerUnaryCutRowsMachine.lean#L758)
· [Exact handoff from the residual scan](OnlineReachabilityPreservers/SteinerUnaryCutRowsMachine.lean#L769).

One native run now computes the outgoing cut directly from the
original arc stream, a signed flow table, and the source. It derives
the residual graph, restores the exact cut-query frame, and returns
the original outgoing arc occurrences in order. A complete table
with the stated values gives exactly the outgoing cut of the residual
reachable side. The residual scan and copies add a linear charge to
the cut scan's transition bound in the original input length.
[Exact cut of a complete decoded table](OnlineReachabilityPreservers/SteinerUnaryFlowCutMachine.lean#L10)
· [Unprocessed source, arcs, and table](OnlineReachabilityPreservers/SteinerUnaryFlowCutMachine.lean#L33)
· [Native combined cut run](OnlineReachabilityPreservers/SteinerUnaryFlowCutMachine.lean#L155)
· [Original-frame overhead](OnlineReachabilityPreservers/SteinerUnaryFlowCutMachine.lean#L579)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryFlowCutMachine.lean#L582)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryFlowCutMachine.lean#L625)
· [Cut stream length](OnlineReachabilityPreservers/SteinerUnaryFlowCutMachine.lean#L639).

The native bounded separator runs the augmentations and subtracts
their successful-step count from the saved unary supply. Reaching
the supply gives the empty answer. Falling short starts the outgoing
cut scan on the final signed table and marks the returned cut, even
if its arc list is empty. With zero initial flows, the selected list
agrees exactly with the metered separator from the original unsigned
capacity words. Both branches have a uniform polynomial transition
bound in the original framed input length.
[Exact bounded separator source](OnlineReachabilityPreservers/SteinerUnaryBoundedSeparatorMachine.lean#L11)
· [Exact metered result from a supplied table](OnlineReachabilityPreservers/SteinerUnaryBoundedSeparatorMachine.lean#L17)
· [Exact metered separator from zero](OnlineReachabilityPreservers/SteinerUnaryBoundedSeparatorMachine.lean#L47)
· [Source, arcs, supply, target, and table](OnlineReachabilityPreservers/SteinerUnaryBoundedSeparatorMachine.lean#L77)
· [Native bounded separator](OnlineReachabilityPreservers/SteinerUnaryBoundedSeparatorMachine.lean#L244)
· [Exact marked and empty output cases](OnlineReachabilityPreservers/SteinerUnaryBoundedSeparatorMachine.lean#L799)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryBoundedSeparatorMachine.lean#L817)
· [Original-frame transition polynomial](OnlineReachabilityPreservers/SteinerUnaryBoundedSeparatorMachine.lean#L911)
· [Zero-flow separator polynomial](OnlineReachabilityPreservers/SteinerUnaryBoundedSeparatorMachine.lean#L930).

The first stage of native clipped powers consumes one available bit
position per decrement of the binary exponent. The exact candidate
is a one-hot word when its high bit fits the supplied width. The run
returns an empty word when the width is exhausted first, even if the
exponent itself is exponentially larger than the input. The reference
clipped operation compares this candidate against the supplied ceiling
and keeps the original ceiling word on a tie, including its padding.
[Exact bounded one-hot word](OnlineReachabilityPreservers/SteinerBinaryClippedPowerWork.lean#L143)
· [Exact metered clipped word](OnlineReachabilityPreservers/SteinerBinaryClippedPowerWork.lean#L172)
· [Exponent and supplied-width frame](OnlineReachabilityPreservers/SteinerBinaryPowerCandidateMachine.lean#L29)
· [Native bounded decrement loop](OnlineReachabilityPreservers/SteinerBinaryPowerCandidateMachine.lean#L130)
· [Marked candidate or empty result](OnlineReachabilityPreservers/SteinerBinaryPowerCandidateMachine.lean#L508)
· [Exact native run](OnlineReachabilityPreservers/SteinerBinaryPowerCandidateMachine.lean#L568)
· [Quadratic transition polynomial](OnlineReachabilityPreservers/SteinerBinaryPowerCandidateMachine.lean#L593).

The complete native clipped power saves the original ceiling word.
When a candidate fits the width, it compares the two words and
returns the candidate exactly when its value is strictly smaller.
A tie or a missing candidate returns the original ceiling bits,
including high zero padding. The result matches the metered word
exactly. The comparison and copies add a linear charge to the
bounded exponent run in the original input length.
[Original exponent and ceiling frame](OnlineReachabilityPreservers/SteinerBinaryClippedPowerMachine.lean#L11)
· [Exact metered output](OnlineReachabilityPreservers/SteinerBinaryClippedPowerMachine.lean#L15)
· [Native clipped power](OnlineReachabilityPreservers/SteinerBinaryClippedPowerMachine.lean#L153)
· [Transition bound](OnlineReachabilityPreservers/SteinerBinaryClippedPowerMachine.lean#L604)
· [Exact native run](OnlineReachabilityPreservers/SteinerBinaryClippedPowerMachine.lean#L607)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerBinaryClippedPowerMachine.lean#L672).

The native binary word reader takes a unary address and a stream
of delimited binary cells. It skips whole cells and writes the
selected word with a leading delimiter. An empty selected word
still has that delimiter, and a missing address gives the empty
answer. At a natural row-major address the returned word matches
the metered binary load read exactly, including its high zero
padding. Reads and cleanup take linear time in the original frame.
[Address and delimited cell stream](OnlineReachabilityPreservers/SteinerUnaryBitWordLookupMachine.lean#L15)
· [Empty cell and missing address formats](OnlineReachabilityPreservers/SteinerUnaryBitWordLookupMachine.lean#L19)
· [Exact metered row-major read](OnlineReachabilityPreservers/SteinerUnaryBitWordLookupMachine.lean#L27)
· [Native delimited word reader](OnlineReachabilityPreservers/SteinerUnaryBitWordLookupMachine.lean#L109)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryBitWordLookupMachine.lean#L475)
· [Uniform linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryBitWordLookupMachine.lean#L497)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryBitWordLookupMachine.lean#L510).

One native run now computes the row-major address from the unary
base, row, and column. It passes the exact product of base and row
to the saved column-and-table frame. The reader then returns the
same optional binary word as the metered read at that address.
The original input length bounds the generated address and all
copies by a polynomial.
[Two factors, column, and table frame](OnlineReachabilityPreservers/SteinerUnaryLoadAddressMachine.lean#L11)
· [Exact metered row-major result](OnlineReachabilityPreservers/SteinerUnaryLoadAddressMachine.lean#L19)
· [Native address and read machine](OnlineReachabilityPreservers/SteinerUnaryLoadAddressMachine.lean#L141)
· [Original-frame transition bound](OnlineReachabilityPreservers/SteinerUnaryLoadAddressMachine.lean#L526)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryLoadAddressMachine.lean#L530)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryLoadAddressMachine.lean#L576).

The native thin capacity computation tests an arc against the active
rows. An inactive arc receives the zero word. For an active arc it
reads the row-major load and returns the same clipped power word as
the bit-metered capacity builder, including the original ceiling bits
on a tie. A missing cell uses exponent zero, as in the metered read.
[Exact ordered capacity words](OnlineReachabilityPreservers/SteinerUnaryThinCapacityCellMachine.lean#L25)
· [Width bound](OnlineReachabilityPreservers/SteinerUnaryThinCapacityCellMachine.lean#L56)
· [Decoded thin capacity](OnlineReachabilityPreservers/SteinerUnaryThinCapacityCellMachine.lean#L64)
· [Native capacity machine](OnlineReachabilityPreservers/SteinerUnaryThinCapacityCellMachine.lean#L261)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryThinCapacityCellMachine.lean#L683)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinCapacityCellMachine.lean#L755).

The native row builder takes a unary arc key and the shared active
arcs, base, load table, and ceiling. It constructs the cell query,
keeps the original key, and emits the exact clipped capacity with an
empty nonnegative flow. Consecutive row words after the vertex header
have the signed table format consumed by the bounded separator.
[Shared thin state frame](OnlineReachabilityPreservers/SteinerUnaryThinCapacityRowMachine.lean#L31)
· [Exact signed table grammar](OnlineReachabilityPreservers/SteinerUnaryThinCapacityRowMachine.lean#L54)
· [Equality to the metered signed table](OnlineReachabilityPreservers/SteinerUnaryThinCapacityRowMachine.lean#L76)
· [Native row machine](OnlineReachabilityPreservers/SteinerUnaryThinCapacityRowMachine.lean#L276)
· [Signed row length bound](OnlineReachabilityPreservers/SteinerUnaryThinCapacityRowMachine.lean#L104)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryThinCapacityRowMachine.lean#L723)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinCapacityRowMachine.lean#L769).

The native thin table builder takes the vertex header, ordered keys,
and one shared copy of the active arcs, load table, and ceiling.
For every supplied key it restores the shared state around the row
call and appends the exact signed row. The result preserves all keys
in order, including repeated rows, and has a quadratic length bound
in the original input frame.
[Single-copy input frame](OnlineReachabilityPreservers/SteinerUnaryThinCapacityTableMachine.lean#L21)
· [Exact ordered signed table](OnlineReachabilityPreservers/SteinerUnaryThinCapacityTableMachine.lean#L27)
· [Quadratic output bound](OnlineReachabilityPreservers/SteinerUnaryThinCapacityTableMachine.lean#L86)
· [Native table builder](OnlineReachabilityPreservers/SteinerUnaryThinCapacityTableMachine.lean#L246)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryThinCapacityTableMachine.lean#L777)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinCapacityTableMachine.lean#L811).

One native execution builds the signed thin table and forms the
bounded separator's input. The empty word represents no cut, including
the diagonal. A lone marker represents a present empty cut. The decoded
result gives the outgoing arc set of the reference thin violation side
when the supplied arcs equal the demand interval, the keys cover every
vertex pair, the load table decodes correctly, and both the ceiling
value and the unary supply equal the original graph's arc count.
[Exact metered prepared cut](OnlineReachabilityPreservers/SteinerUnaryThinPreparedSeparatorMachine.lean#L40)
· [Decoded thin violation result](OnlineReachabilityPreservers/SteinerUnaryThinPreparedSeparatorMachine.lean#L61)
· [Original prepared input frame](OnlineReachabilityPreservers/SteinerUnaryThinPreparedSeparatorMachine.lean#L127)
· [Marked ordered cut encoding](OnlineReachabilityPreservers/SteinerUnaryThinPreparedSeparatorMachine.lean#L137)
· [Native table and separator machine](OnlineReachabilityPreservers/SteinerUnaryThinPreparedSeparatorMachine.lean#L288)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryThinPreparedSeparatorMachine.lean#L648)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinPreparedSeparatorMachine.lean#L700).

An original arc belongs to a demand interval exactly when the source
reaches its tail and its head reaches the target. The native test
runs both searches on the same supplied graph. Filtering the original
rows by their flags gives the exact ordered metered interval, including
repeated occurrences.
[Interval membership criterion](OnlineReachabilityPreservers/SteinerUnaryIntervalArcMachine.lean#L11)
· [Exact flag on an original arc](OnlineReachabilityPreservers/SteinerUnaryIntervalArcMachine.lean#L35)
· [Exact ordered metered interval](OnlineReachabilityPreservers/SteinerUnaryIntervalArcMachine.lean#L68)
· [Native interval test](OnlineReachabilityPreservers/SteinerUnaryIntervalArcMachine.lean#L210)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryIntervalArcMachine.lean#L608)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryIntervalArcMachine.lean#L670).

The native interval loop scans the original arc stream and uses the
same graph and demand for each endpoint test. It restores the shared
search frame before the next arc and appends retained occurrences in
order. The final output is the exact interval arc stream in the format
used by the prepared thin separator.
[Original graph and demand frame](OnlineReachabilityPreservers/SteinerUnaryIntervalRowsMachine.lean#L22)
· [Exact ordered interval output](OnlineReachabilityPreservers/SteinerUnaryIntervalRowsMachine.lean#L27)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryIntervalRowsMachine.lean#L88)
· [Native interval loop](OnlineReachabilityPreservers/SteinerUnaryIntervalRowsMachine.lean#L255)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryIntervalRowsMachine.lean#L902)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryIntervalRowsMachine.lean#L932).

The original-graph thin cut computes the ordered interval and inserts
that exact stream into the separator prefix and capacity frame. It
returns the same optional ordered cut as the metered original-graph
computation. With complete pair keys, a decoded load table, and the
ceiling and supply equal to the graph's arc count, a returned cut has
the outgoing arc set of the reference thin violation side.
[Exact metered cut on the original graph](OnlineReachabilityPreservers/SteinerUnaryThinCutMachine.lean#L16)
· [Reference outgoing cut set](OnlineReachabilityPreservers/SteinerUnaryThinCutMachine.lean#L31)
· [Original graph and load frame](OnlineReachabilityPreservers/SteinerUnaryThinCutMachine.lean#L70)
· [Marked ordered cut encoding](OnlineReachabilityPreservers/SteinerUnaryThinCutMachine.lean#L80)
· [Native original-graph thin cut](OnlineReachabilityPreservers/SteinerUnaryThinCutMachine.lean#L249)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryThinCutMachine.lean#L641)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinCutMachine.lean#L693).

The native load cell update selects a unary address, increments the
selected little-endian word at its original width, and re-encodes
the entire table. An address beyond the table preserves every cell.
The result is exactly the original metered binary load update at
the corresponding row-major address.
[Fixed-width cell replacement](OnlineReachabilityPreservers/SteinerUnaryBitWordIncrementMachine.lean#L11)
· [Exact metered binary load update](OnlineReachabilityPreservers/SteinerUnaryBitWordIncrementMachine.lean#L28)
· [Unchanged table length](OnlineReachabilityPreservers/SteinerUnaryBitWordIncrementMachine.lean#L53)
· [Native fixed-width increment](OnlineReachabilityPreservers/SteinerUnaryBitWordIncrementMachine.lean#L117)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryBitWordIncrementMachine.lean#L444)
· [Uniform linear transition bound](OnlineReachabilityPreservers/SteinerUnaryBitWordIncrementMachine.lean#L466).

The native row-major update computes the base times the row, adds the
column as a unary tally, and updates the corresponding fixed-width
load. Its complete output table agrees with the metered binary update
and has the same encoded length as the original table.
[Row-major update frame](OnlineReachabilityPreservers/SteinerUnaryLoadIncrementMachine.lean#L11)
· [Exact metered address update](OnlineReachabilityPreservers/SteinerUnaryLoadIncrementMachine.lean#L19)
· [Preserved table length](OnlineReachabilityPreservers/SteinerUnaryLoadIncrementMachine.lean#L26)
· [Native row-major update](OnlineReachabilityPreservers/SteinerUnaryLoadIncrementMachine.lean#L148)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryLoadIncrementMachine.lean#L538)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryLoadIncrementMachine.lean#L584).

The native cut load update shares one unary base across the cut's
ordered arc stream. Each occurrence updates the table returned by
the preceding call. The empty cut preserves the original table, and
a repeated occurrence advances its load again. The encoded table size
stays constant over the whole update.
[Ordered update fold](OnlineReachabilityPreservers/SteinerUnaryThinCutLoadUpdateMachine.lean#L20)
· [Exact metered cut equivalence](OnlineReachabilityPreservers/SteinerUnaryThinCutLoadUpdateMachine.lean#L27)
· [Unchanged table length](OnlineReachabilityPreservers/SteinerUnaryThinCutLoadUpdateMachine.lean#L40)
· [Base, cut, and original table frame](OnlineReachabilityPreservers/SteinerUnaryThinCutLoadUpdateMachine.lean#L50)
· [Native ordered cut update](OnlineReachabilityPreservers/SteinerUnaryThinCutLoadUpdateMachine.lean#L245)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryThinCutLoadUpdateMachine.lean#L824)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinCutLoadUpdateMachine.lean#L850).

One prepared thin load step runs the separator on the current
table. A returned cut updates each listed load and returns the complete
new table after a marker. An absent cut returns the empty word. A
present empty cut still returns a marked table. The new table has the
same encoded size as the original, and each child input fits within
the original step frame.
[Exact prepared load step](OnlineReachabilityPreservers/SteinerUnaryThinPreparedLoadStepMachine.lean#L20)
· [Equality to the metered step](OnlineReachabilityPreservers/SteinerUnaryThinPreparedLoadStepMachine.lean#L25)
· [Preserved table length](OnlineReachabilityPreservers/SteinerUnaryThinPreparedLoadStepMachine.lean#L41)
· [Prepared request and table frame](OnlineReachabilityPreservers/SteinerUnaryThinPreparedLoadStepMachine.lean#L55)
· [Exact optional result frame](OnlineReachabilityPreservers/SteinerUnaryThinPreparedLoadStepMachine.lean#L61)
· [Native separator and update](OnlineReachabilityPreservers/SteinerUnaryThinPreparedLoadStepMachine.lean#L237)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryThinPreparedLoadStepMachine.lean#L704)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinPreparedLoadStepMachine.lean#L783).

The prepared thin load loop uses the new table for each separator
query. It stops at the first absent cut or when it has used the unary
fuel. The result contains the number of applied cuts and the complete
load table. The decoded state and count agree with the reference thin
cover loop for a feasible demand when the active rows enumerate its
interval without duplicates, the pair keys are complete, both the
ceiling value and supply equal the graph's arc count, and the stated
load-width invariants hold.
[Repeated prepared load updates](OnlineReachabilityPreservers/SteinerUnaryThinPreparedLoadLoopMachine.lean#L11)
· [Equality to the metered loop](OnlineReachabilityPreservers/SteinerUnaryThinPreparedLoadLoopMachine.lean#L22)
· [Decoded thin cover loop](OnlineReachabilityPreservers/SteinerUnaryThinPreparedLoadLoopMachine.lean#L56)
· [Fuel and separated state frame](OnlineReachabilityPreservers/SteinerUnaryThinPreparedLoadLoopMachine.lean#L103)
· [Exact count and table frame](OnlineReachabilityPreservers/SteinerUnaryThinPreparedLoadLoopMachine.lean#L109)
· [Native prepared thin load loop](OnlineReachabilityPreservers/SteinerUnaryThinPreparedLoadLoopMachine.lean#L321)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryThinPreparedLoadLoopMachine.lean#L959)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinPreparedLoadLoopMachine.lean#L992).

The original-graph thin load loop computes the demand interval once.
It inserts the ordered interval in both places in the prepared request
and keeps that interval for all iterations. The output agrees with the
metered original-graph loop, including the full final table and update
count. The decoded theorem gives the reference thin cover state on a
feasible demand with duplicate-free original arcs and the stated
table and width invariants.
[Original-graph load loop](OnlineReachabilityPreservers/SteinerUnaryThinLoadLoopMachine.lean#L11)
· [Equality to the metered original-graph loop](OnlineReachabilityPreservers/SteinerUnaryThinLoadLoopMachine.lean#L16)
· [Decoded reference state and update count](OnlineReachabilityPreservers/SteinerUnaryThinLoadLoopMachine.lean#L32)
· [Original graph, demand, and fuel frame](OnlineReachabilityPreservers/SteinerUnaryThinLoadLoopMachine.lean#L76)
· [Native original-graph thin load loop](OnlineReachabilityPreservers/SteinerUnaryThinLoadLoopMachine.lean#L259)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryThinLoadLoopMachine.lean#L652)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinLoadLoopMachine.lean#L704).

For a positive unary arc count \(m\), the thin load fuel machine
returns \(m(\lfloor\log_2 m\rfloor+1)+1\) tallies by measuring the
bit width, multiplying by \(m\), and adding one. An empty graph
receives one tally. The fuel is at most \(m^2+1\).
[Reference thin load fuel](OnlineReachabilityPreservers/SteinerUnaryThinLoadFuelMachine.lean#L14)
· [Exact bit-width formula](OnlineReachabilityPreservers/SteinerUnaryThinLoadFuelMachine.lean#L17)
· [Quadratic fuel bound](OnlineReachabilityPreservers/SteinerUnaryThinLoadFuelMachine.lean#L27)
· [Native fuel computation](OnlineReachabilityPreservers/SteinerUnaryThinLoadFuelMachine.lean#L139)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryThinLoadFuelMachine.lean#L502)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinLoadFuelMachine.lean#L539).

The fractional thin step prepares its fuel from the supplied arc
count and runs the original-graph loop. Its result gives the exact
number of cuts and the complete updated table. For a feasible demand
on distinct original arcs, the ceiling value and supply must equal
the graph's arc count and the pair keys must be complete. With an
exactly decoded starting table, room for \(\lfloor\log_2 m\rfloor+1\) in
the load width, and all graph loads bounded by \(\lfloor\log_2 m\rfloor+1\),
the decoded result is the reference thin cover state with its cut
coverage and update-count bounds.
[Fractional thin step](OnlineReachabilityPreservers/SteinerUnaryThinLoadStepMachine.lean#L11)
· [Decoded coverage and update bound](OnlineReachabilityPreservers/SteinerUnaryThinLoadStepMachine.lean#L16)
· [Arc count and original graph frame](OnlineReachabilityPreservers/SteinerUnaryThinLoadStepMachine.lean#L56)
· [Native fractional thin step](OnlineReachabilityPreservers/SteinerUnaryThinLoadStepMachine.lean#L194)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryThinLoadStepMachine.lean#L584)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinLoadStepMachine.lean#L641).

The native binary right shift drops the low bits of the sample and
preserves every high digit, including padding. A shift at least as
large as the sample width gives the empty word. The computation uses
the width-limited power candidate and is polynomial in the bit lengths
of the shift and sample.
[Exact metered suffix](OnlineReachabilityPreservers/SteinerBinaryShiftRightMachine.lean#L11)
· [Native output and metered equality](OnlineReachabilityPreservers/SteinerBinaryShiftRightMachine.lean#L32)
· [Native bounded right shift](OnlineReachabilityPreservers/SteinerBinaryShiftRightMachine.lean#L145)
· [Exact native execution](OnlineReachabilityPreservers/SteinerBinaryShiftRightMachine.lean#L550)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerBinaryShiftRightMachine.lean#L584).

The native thin rounding test shifts the sample right by the stored
load and compares the resulting word to the original factor. Its one
bit agrees exactly with the metered strict inequality. The transition
bound uses the supplied bit lengths for all exponents.
[Exact metered rounding output](OnlineReachabilityPreservers/SteinerBinaryThinRoundingTestMachine.lean#L15)
· [Reference rounding inequality](OnlineReachabilityPreservers/SteinerBinaryThinRoundingTestMachine.lean#L19)
· [Native shift and comparison](OnlineReachabilityPreservers/SteinerBinaryThinRoundingTestMachine.lean#L135)
· [Exact native execution](OnlineReachabilityPreservers/SteinerBinaryThinRoundingTestMachine.lean#L508)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerBinaryThinRoundingTestMachine.lean#L551).

The native rounding row reads the current binary load at the
row-major address and passes its exact digits to the strict
rounding comparison. A missing cell has zero load. The result agrees
with the original metered row flag, and a decoded table gives the
reference inequality for the associated arc.
[Indexed rounding decision](OnlineReachabilityPreservers/SteinerUnaryThinRoundingRowMachine.lean#L15)
· [Metered row flag equality](OnlineReachabilityPreservers/SteinerUnaryThinRoundingRowMachine.lean#L19)
· [Decoded rounding decision](OnlineReachabilityPreservers/SteinerUnaryThinRoundingRowMachine.lean#L33)
· [Sample and shared-table input](OnlineReachabilityPreservers/SteinerUnaryThinRoundingRowMachine.lean#L60)
· [Native row query](OnlineReachabilityPreservers/SteinerUnaryThinRoundingRowMachine.lean#L229)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryThinRoundingRowMachine.lean#L659)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinRoundingRowMachine.lean#L722).

The native sample record keeps the original endpoint words while
it builds the row-major load request from the shared factor and
load table. A passing rounding test emits exactly those endpoint
words. A failing test gives an empty result. The emitted key is
bounded by the supplied record length.
[Original keyed sample record](OnlineReachabilityPreservers/SteinerUnaryThinRoundingPacketMachine.lean#L24)
· [Shared factor and load frame](OnlineReachabilityPreservers/SteinerUnaryThinRoundingPacketMachine.lean#L28)
· [Exact selected key](OnlineReachabilityPreservers/SteinerUnaryThinRoundingPacketMachine.lean#L38)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryThinRoundingPacketMachine.lean#L43)
· [Native sample record machine](OnlineReachabilityPreservers/SteinerUnaryThinRoundingPacketMachine.lean#L238)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryThinRoundingPacketMachine.lean#L718)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinRoundingPacketMachine.lean#L778).

The ordered native rounding scan restores the same load table and
factor around each supplied sample. It emits every qualifying arc
occurrence in the original order. The result agrees with the
metered scan when the binary base decodes to the vertex count and the
binary endpoint labels decode to the supplied keys. The output fits
within the original sample stream.
[One shared rounding frame](OnlineReachabilityPreservers/SteinerUnaryThinRoundedRowsMachine.lean#L38)
· [Exact metered rounded arc list](OnlineReachabilityPreservers/SteinerUnaryThinRoundedRowsMachine.lean#L49)
· [Decoded reference selection](OnlineReachabilityPreservers/SteinerUnaryThinRoundedRowsMachine.lean#L70)
· [Exact selected arc encoding](OnlineReachabilityPreservers/SteinerUnaryThinRoundedRowsMachine.lean#L95)
· [Selected stream length bound](OnlineReachabilityPreservers/SteinerUnaryThinRoundedRowsMachine.lean#L678)
· [Native ordered scan](OnlineReachabilityPreservers/SteinerUnaryThinRoundedRowsMachine.lean#L263)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryThinRoundedRowsMachine.lean#L773)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinRoundedRowsMachine.lean#L801).

The native rounded service query uses the selected rows as the input to
certified directed reachability. It returns their original order and
duplicates with one miss bit. A diagonal demand is served by the
zero-hop path. The exact clock accounts for both mounted computations,
the saved arc stream, and path cleanup.
[Original service request](OnlineReachabilityPreservers/SteinerUnaryThinRoundedServiceMachine.lean#L76)
· [Append the current table to the request](OnlineReachabilityPreservers/SteinerUnaryThinRoundedServiceMachine.lean#L81)
· [Returned miss bit and ordered arcs](OnlineReachabilityPreservers/SteinerUnaryThinRoundedServiceMachine.lean#L96)
· [Exact reachability flag](OnlineReachabilityPreservers/SteinerUnaryThinRoundedServiceMachine.lean#L18)
· [Metered service equality](OnlineReachabilityPreservers/SteinerUnaryThinRoundedServiceMachine.lean#L31)
· [Native service machine](OnlineReachabilityPreservers/SteinerUnaryThinRoundedServiceMachine.lean#L228)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryThinRoundedServiceMachine.lean#L628)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinRoundedServiceMachine.lean#L685).

One thin arrival now runs the original-graph fractional update and
rounds that same demand on the updated load table. The result carries
the miss bit and ordered rounded arcs, then the update count and entire
table. The native polynomial includes both subroutines and the
transfers. For an encoded feasible reference state, the result agrees
with the metered binary routine. The decoded load table covers every
reference cut for the demand.
[Native input frame](OnlineReachabilityPreservers/SteinerUnaryThinDemandMachine.lean#L22)
· [Rounded graph, miss bit, update count and table](OnlineReachabilityPreservers/SteinerUnaryThinDemandMachine.lean#L28)
· [Exact table handoff](OnlineReachabilityPreservers/SteinerUnaryThinDemandMachine.lean#L48)
· [Native one-arrival machine](OnlineReachabilityPreservers/SteinerUnaryThinDemandMachine.lean#L243)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryThinDemandMachine.lean#L646)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinDemandMachine.lean#L717)
· [Decoded fractional and rounded outputs](OnlineReachabilityPreservers/SteinerUnaryThinDemandMachine.lean#L741)
· [Equality to the metered binary result](OnlineReachabilityPreservers/SteinerUnaryThinDemandMachine.lean#L781).

A native demand frame has two fixed fragments with one slot for the
latest table. The fractional loop preserves the complete encoded table
length at every checked demand, including when it applies zero cuts.
The exact answer framing exposes the service record and cut count
before the table needed by the next arrival.
[Two sides of the fractional request](OnlineReachabilityPreservers/SteinerUnaryThinLoadStepMachine.lean#L662)
· [Exact fractional input with a supplied load table](OnlineReachabilityPreservers/SteinerUnaryThinLoadStepMachine.lean#L668)
· [Invariance of the encoded table length](OnlineReachabilityPreservers/SteinerUnaryThinLoadStepMachine.lean#L684)
· [Exact native demand frame with a supplied table](OnlineReachabilityPreservers/SteinerUnaryThinDemandMachine.lean#L833)
· [Returned service record, cut count and table](OnlineReachabilityPreservers/SteinerUnaryThinDemandMachine.lean#L843).

The chronological native thin runner carries one load table across the
supplied arrivals. It returns the miss bit, ordered rounded arcs and
cut count of each arrival, followed by the final table. A prefix yields
the same records and state as when it is run before a continuation.
The table length stays fixed, yielding a uniform polynomial in the
supplied request frames and initial table.
[Starting table and ordered request frames](OnlineReachabilityPreservers/SteinerUnaryThinTraceMachine.lean#L29)
· [Chronological result](OnlineReachabilityPreservers/SteinerUnaryThinTraceMachine.lean#L40)
· [Exact prefix and continuation](OnlineReachabilityPreservers/SteinerUnaryThinTraceMachine.lean#L50)
· [Decoded final load table](OnlineReachabilityPreservers/SteinerUnaryThinTraceMachine.lean#L63)
· [Native trace machine](OnlineReachabilityPreservers/SteinerUnaryThinTraceMachine.lean#L224)
· [Exact native trace execution](OnlineReachabilityPreservers/SteinerUnaryThinTraceMachine.lean#L836)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinTraceMachine.lean#L874).

For the weighted capacity calculation, separately framed ordinary words
can now be added and returned as ordinary low-bit-first digits. The
native result is exactly the word of the metered adder, including the
incoming carry and any high zero padding.
[Native two-word sum](OnlineReachabilityPreservers/SteinerRawBinaryWordSumMachine.lean#L60)
· [Exact reusable binary digits](OnlineReachabilityPreservers/SteinerRawBinaryWordSumMachine.lean#L193)
· [Uniform linear transition bound](OnlineReachabilityPreservers/SteinerRawBinaryWordSumMachine.lean#L229).

The native weighted candidate step compares the current divisor
multiple with the numerator. A strict deficit advances the quotient
and adds the divisor to the multiple. The output keeps both original
words when the current multiple reaches the numerator. The step has a
uniform linear clock.
[Exact metered candidate step](OnlineReachabilityPreservers/SteinerBinaryCeilingDivisionStepMachine.lean#L19)
· [Strict numeric comparison](OnlineReachabilityPreservers/SteinerBinaryCeilingDivisionStepMachine.lean#L29)
· [Candidate word length bounds](OnlineReachabilityPreservers/SteinerBinaryCeilingDivisionStepMachine.lean#L52)
· [Native exact execution](OnlineReachabilityPreservers/SteinerBinaryCeilingDivisionStepMachine.lean#L779)
· [Uniform linear clock](OnlineReachabilityPreservers/SteinerBinaryCeilingDivisionStepMachine.lean#L818).

The native capped division keeps the fixed numerator and divisor and
repeats the exact candidate step up to the supplied unary cap. It
returns the metered quotient word and can stop as soon as the divisor
multiple reaches the numerator. For a positive cost and its represented
weighted load, the result is the rounded capacity clipped at the flow supply.
The clock accounts for growth in both candidate words.
[Unary cap and binary candidate frame](OnlineReachabilityPreservers/SteinerBinaryCeilingDivisionLoopMachine.lean#L22)
· [Exact native capped quotient](OnlineReachabilityPreservers/SteinerBinaryCeilingDivisionLoopMachine.lean#L740)
· [Decoded rounded weighted capacity](OnlineReachabilityPreservers/SteinerBinaryCeilingDivisionLoopMachine.lean#L768)
· [Uniform native transition polynomial](OnlineReachabilityPreservers/SteinerBinaryCeilingDivisionLoopMachine.lean#L776).

One native weighted charge adds the previous power to the numerator.
It compares the incremented remainder with the fixed cost. The
remainder and power advance exactly as in the metered routine,
including reset and doubling at the boundary. For a represented load
and positive cost the result represents one additional charge.
[Exact weighted charge input](OnlineReachabilityPreservers/SteinerBinaryWeightedChargeMachine.lean#L17)
· [Decoded charge increment and widths](OnlineReachabilityPreservers/SteinerBinaryWeightedChargeMachine.lean#L30)
· [Exact native weighted charge](OnlineReachabilityPreservers/SteinerBinaryWeightedChargeMachine.lean#L777)
· [Uniform linear clock](OnlineReachabilityPreservers/SteinerBinaryWeightedChargeMachine.lean#L817).

The native weighted capacity query gives free attachments the supplied
ceiling. It uses the clipped quotient for paid pairs and the zero word
for absent pairs. Metered agreement uses one shared injective vertex
code and requires the query labels to be the exact words for its
ordered endpoints. The decoded result uses a represented pair, positive
edge costs, and a ceiling word equal to the flow supply.
[Weighted capacity input frame](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityCellMachine.lean#L63)
· [Exact metered capacity word](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityCellMachine.lean#L20)
· [Decoded clipped weighted capacity](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityCellMachine.lean#L36)
· [Native capacity selection](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityCellMachine.lean#L603)
· [Uniform native transition polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityCellMachine.lean#L657).

A weighted capacity word is now framed with the original ordered
endpoints and zero initial flow. The same row encoding is used by the
native signed residual network. Concatenating these records in input
order gives its full table after the vertex header.
[Weighted signed-row input](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityRowMachine.lean#L32)
· [Exact metered ordered zero-flow table](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityRowMachine.lean#L49)
· [Exact signed residual encoding](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityRowMachine.lean#L80)
· [Bounded signed row length](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityRowMachine.lean#L554)
· [Native signed row construction](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityRowMachine.lean#L569)
· [Uniform signed-row polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityRowMachine.lean#L605).

The native weighted table scan keeps the original vertex header and
processes each supplied row in order. It emits the exact signed
residual frame with an outer tag on each symbol. The whole output fits
within twice the original input length, and the clock includes the
row computations and final copy.
[Vertex header and ordered row requests](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityTableMachine.lean#L31)
· [Exact signed residual table](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityTableMachine.lean#L36)
· [Uniform output length bound](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityTableMachine.lean#L579)
· [Native signed-table execution](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityTableMachine.lean#L593)
· [Uniform table transition polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityTableMachine.lean#L627).

The native weighted separator builds the signed table and runs the
bounded residual search. Its answer is the exact ordered cut of the
metered computation. With a complete pair table representing costs
and charges, matching injective labels, positive paid costs and the
encoded supply, a returned cut has exactly the reference violation's arcs. A present
empty cut carries the same marker as any other returned cut. The
transition polynomial includes the table construction and the search.
[Exact ordered metered cut](OnlineReachabilityPreservers/SteinerUnaryWeightedSeparatorMachine.lean#L15)
· [Decoded weighted network violation](OnlineReachabilityPreservers/SteinerUnaryWeightedSeparatorMachine.lean#L42)
· [Separator input](OnlineReachabilityPreservers/SteinerUnaryWeightedSeparatorMachine.lean#L102)
· [Marked optional cut](OnlineReachabilityPreservers/SteinerUnaryWeightedSeparatorMachine.lean#L108)
· [Cut stream length bound](OnlineReachabilityPreservers/SteinerUnaryWeightedSeparatorMachine.lean#L114)
· [Native weighted separation](OnlineReachabilityPreservers/SteinerUnaryWeightedSeparatorMachine.lean#L564)
· [Uniform separator transition polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedSeparatorMachine.lean#L614).

The native cut charge tests an ordered key against the cut and runs
one arithmetic charge on a selected paid row. Membership gives one
charge even for repeated occurrences of the key. The encoded key,
paid tag and cost are preserved. Every absent row or paid row outside
the cut returns its stored words in the same order and with the same
padding. The answer uses the stored row format and the transition
bound is linear in the supplied update frame.
[Exact metered state update](OnlineReachabilityPreservers/SteinerUnaryWeightedStateRowMachine.lean#L21)
· [Stored weighted row](OnlineReachabilityPreservers/SteinerUnaryWeightedStateRowMachine.lean#L53)
· [Cut and state update frame](OnlineReachabilityPreservers/SteinerUnaryWeightedStateRowMachine.lean#L57)
· [Stored row length bound](OnlineReachabilityPreservers/SteinerUnaryWeightedStateRowMachine.lean#L99)
· [Native selected and unchanged rows](OnlineReachabilityPreservers/SteinerUnaryWeightedStateRowMachine.lean#L728)
· [Uniform linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedStateRowMachine.lean#L801).

The native weighted update reads one copy of the cut and uses it for
every supplied row in order. The row model retains the key and
binary label sequences. With positive represented costs, represented
charges and the stated width bounds, it stores the next reference
charge at every supplied paid key. The native unary table fits in
twice the previous stored length, and the clock includes restoring
the cut for reuse.
[Exact metered table charge](OnlineReachabilityPreservers/SteinerUnaryWeightedStateTableMachine.lean#L15)
· [Decoded charge vector and word widths](OnlineReachabilityPreservers/SteinerUnaryWeightedStateTableMachine.lean#L29)
· [Stable ordered state table](OnlineReachabilityPreservers/SteinerUnaryWeightedStateTableMachine.lean#L55)
· [Shared cut and stored rows](OnlineReachabilityPreservers/SteinerUnaryWeightedStateTableMachine.lean#L59)
· [Updated table length bound](OnlineReachabilityPreservers/SteinerUnaryWeightedStateTableMachine.lean#L760)
· [Native ordered table update](OnlineReachabilityPreservers/SteinerUnaryWeightedStateTableMachine.lean#L775)
· [Uniform table transition polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedStateTableMachine.lean#L803).

The native capacity adapter takes a unary supply and one stored row
from the current table. It returns the original directed key and the
division request with the stored numerator, fixed cost, and empty
quotient candidate. An absent row supplies the zero-budget request.
The adapter consumes the stored remainder and power fields while
keeping the cost and numerator padding intact.
[Exact paid and absent division requests](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityStateMachine.lean#L20)
· [Stored row and unary supply input](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityStateMachine.lean#L26)
· [Returned directed key and division frame](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityStateMachine.lean#L31)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityStateMachine.lean#L559)
· [Native extraction and framing](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityStateMachine.lean#L576)
· [Uniform linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityStateMachine.lean#L635).

The native capacity frame builder combines one stored row with the
supplied free attachments, ceiling word and unary supply. It uses the
original directed key in the signed row and its attachment query,
then places the division frame after the free-capacity data. The
output is exactly the existing signed capacity builder's input.
[Shared attachment and ceiling frame](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityFrameMachine.lean#L41)
· [Exact capacity-row frame decomposition](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityFrameMachine.lean#L47)
· [Stored row and shared data input](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityFrameMachine.lean#L68)
· [Frame length bound](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityFrameMachine.lean#L546)
· [Native capacity frame construction](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityFrameMachine.lean#L556)
· [Uniform linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityFrameMachine.lean#L585).

The native packet scan uses one shared copy of the weighted query
context to reframe the current stored table. It emits the complete
ordered stream of the existing capacity requests. Appending that
stream to the fixed separator prefix gives the exact input expected
by the weighted separator. The output length and native transition
count are both bounded by quadratic polynomials in the compact frame.
[Shared capacity query context](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityPacketsMachine.lean#L21)
· [Compact table and context input](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityPacketsMachine.lean#L40)
· [Exact ordered separator input](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityPacketsMachine.lean#L51)
· [Packet stream length bound](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityPacketsMachine.lean#L725)
· [Native capacity packet scan](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityPacketsMachine.lean#L744)
· [Uniform packet-scan polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedCapacityPacketsMachine.lean#L775).

The native separator now takes the current compact table with the
fixed request fields. It rebuilds the capacity packets, calls the
weighted separator, and returns its exact marked optional cut
with one additional alphabet tag. The typed cut agreement uses the
same representation assumptions as the weighted separator above.
The combined clock accounts for the quadratic bound on the rebuilt
request and the native separator's transition polynomial.
[Compact stored separator input](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredSeparatorMachine.lean#L16)
· [Fixed fields and current table splice](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredSeparatorMachine.lean#L22)
· [Exact marked ordered cut](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredSeparatorMachine.lean#L44)
· [Cut stream length](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredSeparatorMachine.lean#L57)
· [Native compact-table separation](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredSeparatorMachine.lean#L526)
· [Uniform compact separation polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredSeparatorMachine.lean#L584).

One native weighted round separates on the current compact table
and applies a reported cut to that table. Coverage returns the
original table. A reported empty cut retains its marker. The output
contains the ordered report and the exact next stored table. With
matching bounded injective labels, the row model agrees with one
separation in the metered weighted loop.
[Exact one-round metered result](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredStepMachine.lean#L18)
· [Fixed fields and current table splice](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredStepMachine.lean#L54)
· [Ordered cut report and next table](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredStepMachine.lean#L704)
· [Round output length bound](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredStepMachine.lean#L714)
· [Native weighted round](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredStepMachine.lean#L735)
· [Uniform round transition polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredStepMachine.lean#L816).

Repeated cut charges preserve the row count, and each row keeps the
same key and cost width bounds. For `k` supplied cuts, each remainder
and power width increases by at most `k`. With initial power width
`p`, the numerator width increases by at most `k * (p + k + 1)`.
If the initial table length and number of cuts are at most `X`, the
compact table length is at most `X * (X * (2 * X + 1) + 7 * X + 6)`.
These bounds also hold for arbitrary supplied words.
[Width bounds on a stored row](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredBounds.lean#L8)
· [One cut's width growth](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredBounds.lean#L60)
· [Encoded table length from word widths](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredBounds.lean#L154)
· [Exact row count across cuts](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredBounds.lean#L173)
· [Word widths across chronological cuts](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredBounds.lean#L183)
· [Cubic bound for the stored table](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredBounds.lean#L208).

The native weighted loop uses a supplied unary round budget for one
prepared request. It reuses the fixed request fields and passes the
table from each charge to the next separation. It stops on coverage
or when the budget is exhausted. The report contains each ordered
cut in chronological order, including a reported empty cut, and the
final stored table. The transition polynomial includes the cubic
table bound and the cost of returning the accumulated reports.
[Exact chronological metered result](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredLoopMachine.lean#L36)
· [Final table as the fold of the reports](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredLoopMachine.lean#L65)
· [Fixed request and current table splice](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredLoopMachine.lean#L107)
· [Report and final table length bound](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredLoopMachine.lean#L983)
· [Native bounded weighted loop](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredLoopMachine.lean#L1009)
· [Uniform loop transition polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredLoopMachine.lean#L1053).

The stored trace model gives each demand its own list of free arcs
and starts it from the preceding demand's final table. It returns the
same ordered cuts and stored rows as the metered trace with matching
injective vertex labels. With the reference scale and round limit,
a simple list of positive-cost paid arcs, a complete represented
pair table, and valid ceiling, labels and widths, the rows represent
the reference final charges and the chronological cuts decode to its
sequence of cut sets. The final table is the fold of all the reported
cuts under the shared charge update.
[Single demand correspondence](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredTrace.lean#L17)
· [Chronological instance](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredTrace.lean#L44)
· [Arbitrary request prefix and suffix](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredTrace.lean#L54)
· [Trace table fold and report count](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredTrace.lean#L67)
· [Exact metered trace correspondence](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredTrace.lean#L104)
· [Reference charges and cuts](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredTrace.lean#L141).

The native trace reads the initial table once and handles the prepared
requests in order. Each child receives the latest table with that
request's supplied fields and unary allowances. The machine preserves
every reported cut, including empty cuts, and returns them in a single
archive before the final table. Both the output length and the number
of native transitions are polynomial in the supplied frame length.
[Native trace machine](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredTraceMachine.lean#L199)
· [Initial table and request frames](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredTraceMachine.lean#L27)
· [Exact archive and final table](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredTraceMachine.lean#L38)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredTraceMachine.lean#L917)
· [Exact native trace](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredTraceMachine.lean#L927)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredTraceMachine.lean#L935).

The native table initializer takes ordered keys and their optional
cost words. It preserves absent rows and initializes each paid row
with empty remainder, unit power, and a numerator equal to its cost.
The resulting stable table agrees exactly with the metered initial
rows when supplied their cost words. For an input of \(X\) symbols the
initializer returns at most \(3X\) symbols in at most \(6X+2\)
transitions.
[Agreement with the metered initial table](OnlineReachabilityPreservers/SteinerUnaryWeightedInitialTableMachine.lean#L17)
· [Optional cost frame](OnlineReachabilityPreservers/SteinerUnaryWeightedInitialTableMachine.lean#L46)
· [Native initializer](OnlineReachabilityPreservers/SteinerUnaryWeightedInitialTableMachine.lean#L116)
· [Exact output length bound](OnlineReachabilityPreservers/SteinerUnaryWeightedInitialTableMachine.lean#L374)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryWeightedInitialTableMachine.lean#L404)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedInitialTableMachine.lean#L425).

The unary converter saves the remainder of each halving and returns
the resulting bits in low-bit-first order. Its word agrees with the
metered encoder at the exact bit width, and decoding the word gives
the original value. Zero produces the empty word. For \(X\) input
tallies the transition bound is \(4X+2\).
[Exact metered word](OnlineReachabilityPreservers/SteinerUnaryBinaryWordMachine.lean#L20)
· [Decoded value](OnlineReachabilityPreservers/SteinerUnaryBinaryWordMachine.lean#L34)
· [Native converter](OnlineReachabilityPreservers/SteinerUnaryBinaryWordMachine.lean#L70)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryBinaryWordMachine.lean#L249)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryBinaryWordMachine.lean#L264).

The native weighted controls take the sum of the paid costs in unary.
They compute the exact round limit, the low-bit-first ceiling, and
the unary supply \(\max(1,\text{total})\). The fields match the metered
weighted cover, including the zero-total case. Their combined length
is at most \(X^2+2X+5\) when the total has \(X\) tallies.
[Exact reference fuel arithmetic](OnlineReachabilityPreservers/SteinerUnaryWeightedControlsMachine.lean#L13)
· [Exact metered fields](OnlineReachabilityPreservers/SteinerUnaryWeightedControlsMachine.lean#L30)
· [Native control machine](OnlineReachabilityPreservers/SteinerUnaryWeightedControlsMachine.lean#L169)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryWeightedControlsMachine.lean#L501)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryWeightedControlsMachine.lean#L526)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedControlsMachine.lean#L539).

The zero-start trace model uses a distinct complete pair table.
Its optional prices count each paid arc once and produce the exact
reference control fields. For simple paid arcs of positive cost, the
returned rows represent the reference run's final charges, and the
outputs decode to its chronological cut sets. In the forest built
from the original unit-cost graph, the total paid price, unary scale,
unary round allowance, and control frame length are polynomial in the
vertex count at fixed height.
[Sum over exactly the paid arcs](OnlineReachabilityPreservers/SteinerUnaryWeightedTraceFromZero.lean#L47)
· [Exact reference control frame](OnlineReachabilityPreservers/SteinerUnaryWeightedTraceFromZero.lean#L59)
· [Zero-start cut and charge correspondence](OnlineReachabilityPreservers/SteinerUnaryWeightedTraceFromZero.lean#L133)
· [Forest total, scale, and fuel bounds](OnlineReachabilityPreservers/SteinerUnaryWeightedTraceFromZero.lean#L174)
· [Forest control frame bound](OnlineReachabilityPreservers/SteinerUnaryWeightedTraceFromZero.lean#L203).

The native price scan reads ordered unary keys and optional unary
prices. It passes absent rows through and converts every present
price to its exact binary word at its own width. The same scan tallies
the prices and places that unary total after a reserved boundary.
Each output part fits within the input length \(X\), and the scan
uses at most \(8X+3\) transitions.
[Input price frame](OnlineReachabilityPreservers/SteinerUnaryWeightedPriceWordsMachine.lean#L21)
· [Exact output parts](OnlineReachabilityPreservers/SteinerUnaryWeightedPriceWordsMachine.lean#L30)
· [Native price scan](OnlineReachabilityPreservers/SteinerUnaryWeightedPriceWordsMachine.lean#L199)
· [Both output size bounds](OnlineReachabilityPreservers/SteinerUnaryWeightedPriceWordsMachine.lean#L577)
· [Input length at bounded prices](OnlineReachabilityPreservers/SteinerUnaryWeightedPriceWordsMachine.lean#L585)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryWeightedPriceWordsMachine.lean#L616)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedPriceWordsMachine.lean#L639).

One native startup machine now converts the supplied unary prices,
initializes the stable weighted table, and derives the three controls
from the accumulated total. The output contains the exact control
fields followed by a distinct boundary and the zero-charge table.
The polynomial includes all three calls and their tape transfers.
For a price frame of \(X\) symbols, the combined output has length
at most \(X^2+5X+6\).
[Unary price input](OnlineReachabilityPreservers/SteinerUnaryWeightedBootMachine.lean#L21)
· [Exact controls and table](OnlineReachabilityPreservers/SteinerUnaryWeightedBootMachine.lean#L25)
· [Native startup machine](OnlineReachabilityPreservers/SteinerUnaryWeightedBootMachine.lean#L176)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryWeightedBootMachine.lean#L525)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryWeightedBootMachine.lean#L544)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedBootMachine.lean#L578).

The native request assembler reads the eight fields for a weighted
demand and writes the chronological host’s request packet for the
existing loop. It copies the supply word into both required positions
and preserves the order
of the paid and free arc streams. In the chronological frame, these
packets follow the stable initial table. With an input of \(X\)
symbols and a supply field of length \(S\), a packet has length
\(X+S+9\), and the transition bound is \(5X+12\).
[Exact loop packet](OnlineReachabilityPreservers/SteinerUnaryWeightedRequestFieldsMachine.lean#L112)
· [Exact chronological frame](OnlineReachabilityPreservers/SteinerUnaryWeightedRequestFieldsMachine.lean#L143)
· [Order of input fields](OnlineReachabilityPreservers/SteinerUnaryWeightedRequestFieldsMachine.lean#L196)
· [Native request assembler](OnlineReachabilityPreservers/SteinerUnaryWeightedRequestFieldsMachine.lean#L322)
· [Exact packet length](OnlineReachabilityPreservers/SteinerUnaryWeightedRequestFieldsMachine.lean#L564)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryWeightedRequestFieldsMachine.lean#L572)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedRequestFieldsMachine.lean#L608).

A native framer reads the startup output, paid arc list, and vertex
count. It keeps one copy of the fixed weighted fields. The remaining
input gives each demand's source, target, and free arcs in order.
The output is the exact input
of the chronological weighted solver, including its initial table
and every request packet. With \(X\) symbols supplied, the output
has length at most \(2X^2+10X\), and the transition bound is
\(26X^2+62X+8\).
[Compact input](OnlineReachabilityPreservers/SteinerUnaryWeightedSharedTraceFrameMachine.lean#L42)
· [Exact chronological input](OnlineReachabilityPreservers/SteinerUnaryWeightedSharedTraceFrameMachine.lean#L48)
· [Native framer](OnlineReachabilityPreservers/SteinerUnaryWeightedSharedTraceFrameMachine.lean#L225)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryWeightedSharedTraceFrameMachine.lean#L1240)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryWeightedSharedTraceFrameMachine.lean#L1257)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedSharedTraceFrameMachine.lean#L1303).

One native machine now runs the weighted trace from a supplied unary
price table, shared paid arcs, and prepared demands. Startup feeds
the framer, whose output tape is the chronological solver's input
tape. The exact output is the combined ordered cut archive and final
weighted table. Both the output length and transition count are
polynomial in the supplied frame length. These bounds apply to the
weighted component with this prepared input.
[Unary price and demand input](OnlineReachabilityPreservers/SteinerUnaryWeightedNativeTraceMachine.lean#L10)
· [Exact output](OnlineReachabilityPreservers/SteinerUnaryWeightedNativeTraceMachine.lean#L17)
· [Composed native machine](OnlineReachabilityPreservers/SteinerUnaryWeightedNativeTraceMachine.lean#L156)
· [Archive and final table length bound](OnlineReachabilityPreservers/SteinerUnaryWeightedNativeTraceMachine.lean#L498)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryWeightedNativeTraceMachine.lean#L567)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedNativeTraceMachine.lean#L628).

Relabeling the weighted graph by a vertex bijection preserves the
exact separator cut. The proof transports a terminal flow and uses
the canonical residual cut, so it also applies when the labels change
the augmenting paths. The same bijection preserves the supply and
round limit and transports every chronological cut and the final
charges.
[Canonical separator under relabeling](OnlineReachabilityPreservers/SteinerWeightedNetworkRelabel.lean#L62)
· [Weighted request cut](OnlineReachabilityPreservers/SteinerWeightedNetworkRelabel.lean#L107)
· [Unchanged scale](OnlineReachabilityPreservers/SteinerWeightedNetworkRelabel.lean#L132)
· [Unchanged round limit](OnlineReachabilityPreservers/SteinerWeightedNetworkRelabel.lean#L139)
· [Chronological trace and final charges](OnlineReachabilityPreservers/SteinerWeightedNetworkRelabel.lean#L176).

The prepared input for the original metric forest uses the same
finite vertex indices as the metered solver. Every ordered index pair
appears once in the price table. Present prices are the positive
original-graph hop lengths of paid links and are at most the original
vertex count. Each request has its own free arcs and indexed
terminals. The resulting cut sets and final charges agree with the
original forest's weighted run under the vertex equivalence. At fixed
height, the prepared frame length and the native run on that frame
are polynomial in the original vertex and demand counts.
[Exact arithmetic forest labels](OnlineReachabilityPreservers/SteinerBinaryForestLabelsWork.lean#L124)
· [Paid links](OnlineReachabilityPreservers/SteinerUnaryWeightedForestInput.lean#L61)
· [Original graph price bound](OnlineReachabilityPreservers/SteinerUnaryWeightedForestInput.lean#L77)
· [Original forest cuts and final charges](OnlineReachabilityPreservers/SteinerUnaryWeightedForestInput.lean#L96)
· [Prepared frame bound](OnlineReachabilityPreservers/SteinerUnaryWeightedForestInput.lean#L149)
· [Native solver on the prepared forest frame](OnlineReachabilityPreservers/SteinerUnaryWeightedForestInput.lean#L182).

A native distance classifier consumes the unary vertex cap and one
lookup result. Missing or out-of-range distances return the absent
mark. A valid zero returns the free mark, and a valid positive
distance returns the paid mark and exact unary price. In the original
graph a hop result is accepted exactly when the pair is reachable.
For \(X\) input symbols, the output has at most \(X\) symbols and
the transition bound is \(2X+1\).
[Classifier input](OnlineReachabilityPreservers/SteinerUnaryMetricPriceMachine.lean#L15)
· [Exact result encoding](OnlineReachabilityPreservers/SteinerUnaryMetricPriceMachine.lean#L23)
· [Native classifier](OnlineReachabilityPreservers/SteinerUnaryMetricPriceMachine.lean#L77)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryMetricPriceMachine.lean#L349)
· [Reachability correspondence](OnlineReachabilityPreservers/SteinerUnaryMetricPriceMachine.lean#L375)
· [Output length](OnlineReachabilityPreservers/SteinerUnaryMetricPriceMachine.lean#L385)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryMetricPriceMachine.lean#L401).

A native graph query now computes and classifies the metric price of
one supplied directed pair. It reads the original graph, obtains the
exact hop lookup result, then feeds that result and the preserved
vertex cap to the classifier. Duplicate graph rows represent the same
arc set. For an input of \(X\) symbols, the output length is at most
\(X\), and the clock adds \(4X+5\) to the existing graph lookup bound.
[Original graph and pair input](OnlineReachabilityPreservers/SteinerUnaryGraphMetricPriceMachine.lean#L16)
· [Exact classified hop result](OnlineReachabilityPreservers/SteinerUnaryGraphMetricPriceMachine.lean#L21)
· [Composed native machine](OnlineReachabilityPreservers/SteinerUnaryGraphMetricPriceMachine.lean#L94)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryGraphMetricPriceMachine.lean#L309)
· [Exact original graph run](OnlineReachabilityPreservers/SteinerUnaryGraphMetricPriceMachine.lean#L320)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphMetricPriceMachine.lean#L362).

An indexed candidate in the forest layer can be tested using the
shape of its two histories and at most one directed history query per
level. A candidate that passes those checks uses one additional
query for the exact hop price between its original labels. This
recovers the paid links and the always-free zero-cost links. Each
demand supplies its source and sink attachments in its free arc list.
[Structural history queries](OnlineReachabilityPreservers/SteinerForestMetricQueries.lean#L107)
· [History query count](OnlineReachabilityPreservers/SteinerForestMetricQueries.lean#L206)
· [Exact copied forest membership](OnlineReachabilityPreservers/SteinerForestMetricQueries.lean#L214)
· [Exact local hop price](OnlineReachabilityPreservers/SteinerForestMetricQueries.lean#L233)
· [Paid links and prices](OnlineReachabilityPreservers/SteinerForestMetricQueries.lean#L286)
· [Zero-cost forest links](OnlineReachabilityPreservers/SteinerForestMetricQueries.lean#L299).

The native history gate reads the classified history lookups and the
final price word. It keeps that word exactly when every lookup is
present. A zero-distance lookup counts as present, and an absent
ancestor makes the candidate absent even if its final price exists.
The output agrees with the exact local forest price when supplied
the candidate's classified queries. For \(X\) input symbols, the
output has at most \(X\) symbols and the clock is \(2X+1\).
[History and price frame](OnlineReachabilityPreservers/SteinerUnaryForestHistoryGateMachine.lean#L21)
· [Native history gate](OnlineReachabilityPreservers/SteinerUnaryForestHistoryGateMachine.lean#L69)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryForestHistoryGateMachine.lean#L272)
· [Output length](OnlineReachabilityPreservers/SteinerUnaryForestHistoryGateMachine.lean#L312)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestHistoryGateMachine.lean#L323)
· [Exact price for the classified history](OnlineReachabilityPreservers/SteinerUnaryForestHistoryGateMachine.lean#L335).

The candidate machine runs every original-graph history lookup and
the final price lookup, then passes their exact output words to the
history gate. It consumes the candidate's supplied graph-query
packets. For a structural forest candidate at height \(h\), at most
\(h+1\) packets are needed. The frame is polynomial in the original
graph size at fixed height, and the native execution time and output
length are polynomial in the supplied frame.
[Ordered graph-query input](OnlineReachabilityPreservers/SteinerUnaryForestArcPriceMachine.lean#L26)
· [Native candidate machine](OnlineReachabilityPreservers/SteinerUnaryForestArcPriceMachine.lean#L127)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryForestArcPriceMachine.lean#L608)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryForestArcPriceMachine.lean#L615)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestArcPriceMachine.lean#L670)
· [Graph-query frame length](OnlineReachabilityPreservers/SteinerUnaryForestArcPriceMachine.lean#L698)
· [Exact local forest price](OnlineReachabilityPreservers/SteinerUnaryForestArcPriceMachine.lean#L714).

The arithmetic forest decoder recovers the layer, root, direction,
and history from the canonical numeric rank. The decoded history has
at most \(h\) original labels, all within the original vertex range.
The source or sink leaf test uses the correct direction, full depth,
and last original label. An empty history uses the root label.
[Recursive history decoder](OnlineReachabilityPreservers/SteinerForestRankFields.lean#L15)
· [Exact history rank inversion](OnlineReachabilityPreservers/SteinerForestRankFields.lean#L23)
· [Arithmetic forest decoder](OnlineReachabilityPreservers/SteinerForestRankFields.lean#L57)
· [Correspondence for every valid index](OnlineReachabilityPreservers/SteinerForestRankFields.lean#L106)
· [Decoded coordinate bounds](OnlineReachabilityPreservers/SteinerForestRankFields.lean#L115)
· [Source and sink leaf test](OnlineReachabilityPreservers/SteinerForestRankFields.lean#L141).

The native unary division routine returns the quotient and remainder
in one frame. It reuses the quotient and product programs, then
cancels the product from the saved dividend. Division by zero returns
quotient zero and the original dividend as the remainder. For \(X\)
input symbols the clock is \(16X+12\), and the result has at most
\(X\) symbols. This supplies the arithmetic used to split a forest
rank into fields.
[Unary input frame](OnlineReachabilityPreservers/SteinerUnaryDivModMachine.lean#L17)
· [Quotient and remainder frame](OnlineReachabilityPreservers/SteinerUnaryDivModMachine.lean#L21)
· [Native division program](OnlineReachabilityPreservers/SteinerUnaryDivModMachine.lean#L155)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryDivModMachine.lean#L548)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryDivModMachine.lean#L561)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryDivModMachine.lean#L586).

The native rank decoder starts with the unary vertex count, history
block size, and numeric rank. It divides successively by the block
size, two, and the vertex count. On a valid index the exact output
contains its layer, original root, direction number, and canonical
bounded history index. The input frame has polynomial size in the
original vertex count at fixed height, and the transition clock is
\(54X+40\) for a frame of \(X\) symbols.
[Input frame](OnlineReachabilityPreservers/SteinerUnaryForestRankIndicesMachine.lean#L37)
· [Output frame](OnlineReachabilityPreservers/SteinerUnaryForestRankIndicesMachine.lean#L41)
· [Native rank decoder](OnlineReachabilityPreservers/SteinerUnaryForestRankIndicesMachine.lean#L164)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryForestRankIndicesMachine.lean#L505)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryForestRankIndicesMachine.lean#L513)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestRankIndicesMachine.lean#L551)
· [Numeric fields on the original forest](OnlineReachabilityPreservers/SteinerUnaryForestRankIndicesMachine.lean#L562)
· [Frame size at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestRankIndicesMachine.lean#L601)
· [Exact native output for a valid index](OnlineReachabilityPreservers/SteinerUnaryForestRankIndicesMachine.lean#L610).

The native history decoder reads a unary history rank and its supplied
descending block sizes. At each positive rank it removes one tally,
divides by the next block size, archives the quotient label, and
continues with the remainder. Each label gets its own terminating
mark, including zero. The output is the exact original label sequence
for every bounded history on its canonical block table. Its length
is at most the input rank, the supplied frame has polynomial size at
fixed height, and the native clock is \(18X^2+36X+2\) for \(X\) input
symbols.
[Canonical descending blocks](OnlineReachabilityPreservers/SteinerUnaryForestHistoryUnrankMachine.lean#L13)
· [History label format](OnlineReachabilityPreservers/SteinerUnaryForestHistoryUnrankMachine.lean#L40)
· [Native prefix transfer](OnlineReachabilityPreservers/SteinerStackPrefixMove.lean#L118)
· [Native history decoder](OnlineReachabilityPreservers/SteinerUnaryForestHistoryUnrankMachine.lean#L154)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryForestHistoryUnrankMachine.lean#L417)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryForestHistoryUnrankMachine.lean#L502)
· [Quadratic transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestHistoryUnrankMachine.lean#L527)
· [Frame size at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestHistoryUnrankMachine.lean#L549)
· [Exact original history labels](OnlineReachabilityPreservers/SteinerUnaryForestHistoryUnrankMachine.lean#L557).

The native table builder starts from the unary height and vertex
count. It runs the existing history-count program once at each
height down through zero and emits the full descending block table,
including the top count. It retains both operands across a counting
call and marks each returned field. The output size and native
transition count are polynomial in the input length at fixed height.
[Input frame](OnlineReachabilityPreservers/SteinerUnaryHistoryTableMachine.lean#L13)
· [Canonical descending output](OnlineReachabilityPreservers/SteinerUnaryHistoryTableMachine.lean#L17)
· [Native history table builder](OnlineReachabilityPreservers/SteinerUnaryHistoryTableMachine.lean#L149)
· [Output size at fixed height](OnlineReachabilityPreservers/SteinerUnaryHistoryTableMachine.lean#L423)
· [Composed transition bound](OnlineReachabilityPreservers/SteinerUnaryHistoryTableMachine.lean#L511)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryHistoryTableMachine.lean#L515)
· [Fixed-height transition polynomial](OnlineReachabilityPreservers/SteinerUnaryHistoryTableMachine.lean#L548).

The complete native vertex decoder reads only the unary original
vertex count, height, and numeric index. It computes the full block
table, uses the top count to split the rank, and uses the lower
counts to recover every original history label. The returned unary
fields preserve the layer, root, direction, and ordered history of
the indexed forest vertex. On valid ranks the frame size and
transition count are polynomial in the original vertex count at fixed
height.
[Original unary input](OnlineReachabilityPreservers/SteinerUnaryForestVertexDecodeMachine.lean#L18)
· [Original vertex field format](OnlineReachabilityPreservers/SteinerUnaryForestVertexDecodeMachine.lean#L25)
· [Composed native decoder](OnlineReachabilityPreservers/SteinerUnaryForestVertexDecodeMachine.lean#L186)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryForestVertexDecodeMachine.lean#L612)
· [Composed transition bound](OnlineReachabilityPreservers/SteinerUnaryForestVertexDecodeMachine.lean#L641)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryForestVertexDecodeMachine.lean#L646)
· [Fixed-height transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestVertexDecodeMachine.lean#L709)
· [Original size bound for every valid index](OnlineReachabilityPreservers/SteinerUnaryForestVertexDecodeMachine.lean#L738)
· [Exact native original fields](OnlineReachabilityPreservers/SteinerUnaryForestVertexDecodeMachine.lean#L745).

A pair of decoded records determines the numeric forest arc queries.
Only copied vertices in layer zero can form a metric arc. The
immediate parent step or directed root bridge gives the exact
history checks, followed by the final price endpoints. For valid
ranks these queries use original vertices and there are at most
\(h\) history checks.
The entry and exit tests also recognize the exact demand-local
attachments using the full terminal tag and the copied leaf.
[Numeric history queries](OnlineReachabilityPreservers/SteinerForestRankQueries.lean#L21)
· [Exact forest candidate shape](OnlineReachabilityPreservers/SteinerForestRankQueries.lean#L76)
· [Exact directed price endpoints](OnlineReachabilityPreservers/SteinerForestRankQueries.lean#L93)
· [Query frame for bounded ranks](OnlineReachabilityPreservers/SteinerForestRankQueries.lean#L117)
· [Number and range of queries](OnlineReachabilityPreservers/SteinerForestRankQueries.lean#L133)
· [Original label from the decoded history](OnlineReachabilityPreservers/SteinerForestRankFields.lean#L153)
· [Exact entry arcs](OnlineReachabilityPreservers/SteinerForestRankQueries.lean#L200)
· [Exact exit arcs](OnlineReachabilityPreservers/SteinerForestRankQueries.lean#L231).

The native history comparison checks whether a child extends its
parent by exactly one original label. It compares the encoded
parent prefix, checks that precisely one complete record remains,
and returns its exact unary label with an accept mark. A zero
label is an accepted empty tally word. Every other pair returns
the reject mark. The clock is \(4X+2\) for an input of \(X\) symbols.
[Exact immediate-child predicate](OnlineReachabilityPreservers/SteinerUnaryHistoryChildMachine.lean#L15)
· [Input frame](OnlineReachabilityPreservers/SteinerUnaryHistoryChildMachine.lean#L34)
· [Native comparison](OnlineReachabilityPreservers/SteinerUnaryHistoryChildMachine.lean#L101)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryHistoryChildMachine.lean#L514)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryHistoryChildMachine.lean#L530)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryHistoryChildMachine.lean#L550).

From a supplied orientation, root, and ordered history, the native
path machine writes the exact directed query rows in the existing
unary arc format. It retains the most recent original label to
pair it with the next label and preserves the order of the history.
An empty history produces no rows. The native clock is \(7X\) and
the output has at most \(2X\) symbols for an input of length \(X\).
[Oriented history input](OnlineReachabilityPreservers/SteinerUnaryForestPathQueriesMachine.lean#L18)
· [Ordered unary arc rows](OnlineReachabilityPreservers/SteinerUnaryForestPathQueriesMachine.lean#L22)
· [Native path query program](OnlineReachabilityPreservers/SteinerUnaryForestPathQueriesMachine.lean#L108)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryForestPathQueriesMachine.lean#L413)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryForestPathQueriesMachine.lean#L423)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestPathQueriesMachine.lean#L446).

In a selected metric arc, the final directed price pair is the last
history query. A root bridge has no history queries and uses the
root for both endpoints. The native framer retains the supplied
unary history rows, appends a distinct separator, and writes this
exact price pair. Its clock is \(4X+3\) and its output has at most
\(2X+1\) symbols for an input of length \(X\).
[Price endpoints of a selected arc](OnlineReachabilityPreservers/SteinerForestRankQueries.lean#L287)
· [Native last-row framer](OnlineReachabilityPreservers/SteinerUnaryForestQueryPriceMachine.lean#L116)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryForestQueryPriceMachine.lean#L439)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryForestQueryPriceMachine.lean#L452)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestQueryPriceMachine.lean#L491)
· [Exact native pair for an accepted forest frame](OnlineReachabilityPreservers/SteinerUnaryForestQueryPriceMachine.lean#L502).

The native packet framer reads the original graph and its vertex
cap once, followed by the ordered history and price rows. It
retains both shared words, switches each endpoint pair to the
target-first lookup order, and writes the exact graph lookup
packets with the final price flag. For an input of \(X\) symbols,
its clock is \(3X^2+14X+5\) and its output has at most \(X^2+3X\)
symbols.
[Shared graph input](OnlineReachabilityPreservers/SteinerUnaryForestGraphPacketsMachine.lean#L32)
· [Native packet framer](OnlineReachabilityPreservers/SteinerUnaryForestGraphPacketsMachine.lean#L156)
· [Exact existing lookup format](OnlineReachabilityPreservers/SteinerUnaryForestGraphPacketsMachine.lean#L559)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryForestGraphPacketsMachine.lean#L612)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryForestGraphPacketsMachine.lean#L635)
· [Quadratic transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestGraphPacketsMachine.lean#L671)
· [Exact native framing from the original graph](OnlineReachabilityPreservers/SteinerUnaryForestGraphPacketsMachine.lean#L682).

The native shared-price computation reads one original graph and
its cap with the supplied endpoint rows. It mounts the graph
packet framer and passes the exact packet stream directly to the
native price solver. On a selected structural arc, the result
is the exact classified forest price, after checking all of its
history links. The input includes at most \(h+1\) endpoint rows
at height \(h\) and the composed clock is polynomial in this
shared frame.
[Single-graph input](OnlineReachabilityPreservers/SteinerUnaryForestSharedPriceMachine.lean#L11)
· [Composed native program](OnlineReachabilityPreservers/SteinerUnaryForestSharedPriceMachine.lean#L72)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryForestSharedPriceMachine.lean#L163)
· [Composed transition bound](OnlineReachabilityPreservers/SteinerUnaryForestSharedPriceMachine.lean#L173)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryForestSharedPriceMachine.lean#L177)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestSharedPriceMachine.lean#L203)
· [Exact classified original forest price](OnlineReachabilityPreservers/SteinerUnaryForestSharedPriceMachine.lean#L222)
· [Shared frame size for a structural forest arc](OnlineReachabilityPreservers/SteinerUnaryForestSharedPriceMachine.lean#L234).

The native header check reads two decoded forest vertex records. It
requires copied layer zero and equal roots, and selects an inward,
outward, or root bridge candidate from the two directions. For an
inward candidate it puts the right history first as the proposed
parent. For an outward candidate the left history comes first. The
output retains the common root and both history words for the separate
shape check. The clock is \(5X+15\), and the output fits in \(X\)
symbols.
[Decoded pair format](OnlineReachabilityPreservers/SteinerUnaryForestArcHeaderMachine.lean#L56)
· [Layer, root, and direction predicate](OnlineReachabilityPreservers/SteinerUnaryForestArcHeaderMachine.lean#L34)
· [Native header machine](OnlineReachabilityPreservers/SteinerUnaryForestArcHeaderMachine.lean#L195)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryForestArcHeaderMachine.lean#L699)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryForestArcHeaderMachine.lean#L714)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestArcHeaderMachine.lean#L757).

The native shape check takes that header and tests the histories.
A tree arc requires the proposed child history to extend the parent
by exactly one complete label. A root bridge requires both histories
to be empty. The machine returns the oriented root and complete
child history in the path-query input format, or a rejection mark.
The directed rows and final price endpoints agree with the typed
forest query frame. The native clock is \(8X+12\) and the output has
at most \(X\) symbols for an input of length \(X\).
[Exact selected path](OnlineReachabilityPreservers/SteinerUnaryForestArcShapeMachine.lean#L27)
· [Native shape check](OnlineReachabilityPreservers/SteinerUnaryForestArcShapeMachine.lean#L186)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryForestArcShapeMachine.lean#L647)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryForestArcShapeMachine.lean#L688)
· [Exact handoff from native header](OnlineReachabilityPreservers/SteinerUnaryForestArcShapeMachine.lean#L714)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestArcShapeMachine.lean#L721)
· [Exact directed history rows](OnlineReachabilityPreservers/SteinerForestRankQueries.lean#L329)
· [Exact complete query frame](OnlineReachabilityPreservers/SteinerForestRankQueries.lean#L391).

The composed native endpoint framer reads a selected path or its
rejection marker. On an accepted path it archives the root, writes
the directed history queries, and attaches that root to the history
rows for the final price framer. The final output contains exactly
the history rows and the separately marked directed price pair.
The rejection marker passes through. For an input of \(X\) symbols
the clock is \(22X+15\) and the output has at most \(6X+1\) symbols.
[Exact query frame encoding](OnlineReachabilityPreservers/SteinerUnaryForestPathFrameMachine.lean#L18)
· [Composed native path and price framer](OnlineReachabilityPreservers/SteinerUnaryForestPathFrameMachine.lean#L138)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryForestPathFrameMachine.lean#L396)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryForestPathFrameMachine.lean#L416)
· [Exact row frame for a decoded pair](OnlineReachabilityPreservers/SteinerUnaryForestPathFrameMachine.lean#L460)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestPathFrameMachine.lean#L469).

The native decoded-pair machine puts the header, history shape,
and endpoint framing stages on the same host. Their exact output
words pass directly to the next stage. Every pair of decoded
canonical ranks yields the typed forest query frame or the
rejection marker. For \(X\) input symbols the clock is \(35X+43\)
and the result uses at most \(6X+1\) symbols.
[Native decoded-pair query machine](OnlineReachabilityPreservers/SteinerUnaryForestDecodedQueriesMachine.lean#L94)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryForestDecodedQueriesMachine.lean#L202)
· [Exact native execution and handoffs](OnlineReachabilityPreservers/SteinerUnaryForestDecodedQueriesMachine.lean#L214)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestDecodedQueriesMachine.lean#L233)
· [Exact rows at every pair of canonical decoded ranks](OnlineReachabilityPreservers/SteinerUnaryForestDecodedQueriesMachine.lean#L244).

The native candidate pricing machine takes one original graph,
its cap, and the decoded records of two canonical forest ranks.
It archives the cap and graph while it selects and frames the
directed endpoint queries. A structurally invalid pair returns
absence. For an accepted shape, the same framed rows and archived
graph go to the native price solver. The result is absence or
the exact free or paid weight of the typed copied forest edge.
The bound is \(35X+46\) plus the shared-price clock on a frame
of at most \(6X+1\) symbols.
[One original graph and two canonical decoded ranks](OnlineReachabilityPreservers/SteinerUnaryForestDecodedPriceMachine.lean#L45)
· [Native candidate pricing program](OnlineReachabilityPreservers/SteinerUnaryForestDecodedPriceMachine.lean#L163)
· [Decoded input size at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestDecodedPriceMachine.lean#L443)
· [Unary result length bound](OnlineReachabilityPreservers/SteinerUnaryForestDecodedPriceMachine.lean#L470)
· [Exact native candidate price](OnlineReachabilityPreservers/SteinerUnaryForestDecodedPriceMachine.lean#L490)
· [Exact copied forest weight](OnlineReachabilityPreservers/SteinerUnaryForestDecodedPriceMachine.lean#L559)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestDecodedPriceMachine.lean#L571).

The native pair decoder starts with two original rank words,
each carrying the graph vertex count and forest height. It
preserves the second input during the first decode and archives
the first decoded word during the second decode. A single native
run returns the two intact decoded records in order, with the
exact separator for the candidate query input. Both decodes and
their transfers have a uniform polynomial at fixed height.
[Ordered original rank frames](OnlineReachabilityPreservers/SteinerUnaryForestRankPairMachine.lean#L14)
· [Native pair decoder](OnlineReachabilityPreservers/SteinerUnaryForestRankPairMachine.lean#L120)
· [Input size for two canonical indices](OnlineReachabilityPreservers/SteinerUnaryForestRankPairMachine.lean#L344)
· [Ordered output length bound](OnlineReachabilityPreservers/SteinerUnaryForestRankPairMachine.lean#L336)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryForestRankPairMachine.lean#L353)
· [Exact decoded words for two canonical indices](OnlineReachabilityPreservers/SteinerUnaryForestRankPairMachine.lean#L393)
· [Uniform transition polynomial at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestRankPairMachine.lean#L403).

One native run takes the original graph and a pair of canonical
rank words. It preserves the graph during both decodes, restores
the graph immediately before the exact decoded pair, and runs the
native candidate price solver. The output is the exact copied
forest weight or absence. The input size and execution time are
polynomial at fixed forest height.
[Original graph and canonical rank input](OnlineReachabilityPreservers/SteinerUnaryForestRankPriceMachine.lean#L17)
· [Native rank-to-price program](OnlineReachabilityPreservers/SteinerUnaryForestRankPriceMachine.lean#L111)
· [Original input size at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestRankPriceMachine.lean#L262)
· [Composed transition clock](OnlineReachabilityPreservers/SteinerUnaryForestRankPriceMachine.lean#L284)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryForestRankPriceMachine.lean#L288)
· [Exact native copied forest weight](OnlineReachabilityPreservers/SteinerUnaryForestRankPriceMachine.lean#L316)
· [Uniform polynomial at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestRankPriceMachine.lean#L330).

The native copied-leaf check takes the expected orientation,
height, terminal, and one decoded record. It verifies copied
layer zero and the side, consumes one height tally per marked
history label, and checks the final label against the terminal.
An empty history uses the root. This is the exact copied-leaf
condition in an entry or exit test. The output is one bit and
the clock is \(6X+20\) for \(X\) input symbols.
[Copied leaf predicate](OnlineReachabilityPreservers/SteinerUnaryForestLeafMachine.lean#L19)
· [Exact entry leaf condition](OnlineReachabilityPreservers/SteinerUnaryForestLeafMachine.lean#L24)
· [Exact exit leaf condition](OnlineReachabilityPreservers/SteinerUnaryForestLeafMachine.lean#L30)
· [Native leaf check](OnlineReachabilityPreservers/SteinerUnaryForestLeafMachine.lean#L139)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryForestLeafMachine.lean#L480)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestLeafMachine.lean#L501).

The native terminal tag check verifies layer one for a source
or layer two for a sink. It then uses the height-zero leaf check
on the remaining fields to require the correct orientation, the
terminal as root, and an empty history. The output is the exact
full-tag equality bit. The clock is \(8X+26\).
[Designated source and sink layers](OnlineReachabilityPreservers/SteinerUnaryForestTerminalTagMachine.lean#L17)
· [Exact full terminal tag predicate](OnlineReachabilityPreservers/SteinerUnaryForestTerminalTagMachine.lean#L21)
· [Native terminal tag program](OnlineReachabilityPreservers/SteinerUnaryForestTerminalTagMachine.lean#L127)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryForestTerminalTagMachine.lean#L296)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestTerminalTagMachine.lean#L365).

The joint native attachment check takes the prepared terminal
tag frame and the copied-leaf frame. It runs both checks and
returns their conjunction. A source tag sits on the left for
entry, and a sink tag sits on the right for exit. The exact native
verdict on canonical decoded vertices is membership in the true
request entries or exits. The clock is \(10X+39\).
[Exact entry and exit predicates](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentMachine.lean#L31)
· [Exact typed attachment membership](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentMachine.lean#L42)
· [Prepared endpoint input frames](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentMachine.lean#L56)
· [Native joint checker](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentMachine.lean#L137)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentMachine.lean#L278)
· [Native typed membership bit](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentMachine.lean#L305)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentMachine.lean#L325).

The native attachment framer reads one orientation, height,
and terminal before the ordered decoded pair. It reuses the
terminal for both endpoint checks, places the full tag record
first, and preserves the complete leaf record for the other
check. The output is exactly the joint checker input. Its
clock is \(3X+2\). The added symbols are one terminal tally
word with its side and delimiter.
[One request and ordered decoded pair](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentFrameMachine.lean#L17)
· [Native tag and leaf framer](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentFrameMachine.lean#L120)
· [Exact output length](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentFrameMachine.lean#L401)
· [Output size bound](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentFrameMachine.lean#L410)
· [Exact native framing](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentFrameMachine.lean#L425)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentFrameMachine.lean#L460).

The composed attachment machine checks the complete entry or
exit condition from one terminal and the two decoded records.
The exact output of the framer stays on the input tape of the
joint checker. The result is the original typed request
membership bit on canonical decoded vertices. The combined
clock is \(23X+42\).
[Composed native attachment program](OnlineReachabilityPreservers/SteinerUnaryForestDecodedAttachmentMachine.lean#L68)
· [Exact direct native execution](OnlineReachabilityPreservers/SteinerUnaryForestDecodedAttachmentMachine.lean#L168)
· [Exact typed entry or exit bit](OnlineReachabilityPreservers/SteinerUnaryForestDecodedAttachmentMachine.lean#L175)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestDecodedAttachmentMachine.lean#L186).

The native ranked attachment machine reads one request header
and the two original canonical forest ranks. It retains the
header during both decodes and prepends it directly to their
ordered result. The native checker returns the exact original
entry or exit membership bit. The input size and transition
time are polynomial at fixed forest height.
[One request and two canonical rank words](OnlineReachabilityPreservers/SteinerUnaryForestRankedAttachmentMachine.lean#L34)
· [Native ranked attachment program](OnlineReachabilityPreservers/SteinerUnaryForestRankedAttachmentMachine.lean#L130)
· [Original frame size at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestRankedAttachmentMachine.lean#L275)
· [Composed clock](OnlineReachabilityPreservers/SteinerUnaryForestRankedAttachmentMachine.lean#L299)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryForestRankedAttachmentMachine.lean#L333)
· [Exact native typed entry or exit membership](OnlineReachabilityPreservers/SteinerUnaryForestRankedAttachmentMachine.lean#L341)
· [Uniform polynomial at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestRankedAttachmentMachine.lean#L365).

The native forest count computes the exact number of canonical
ranks. It counts the histories at the original vertex count and
height, then multiplies by the original root count and both
side and layer factors. The result is the unary size expected
by the native ordered-pair enumerator, including the empty
network at vertex count zero.
[Original height and vertex count](OnlineReachabilityPreservers/SteinerUnaryForestCardinalityMachine.lean#L19)
· [Native forest size computation](OnlineReachabilityPreservers/SteinerUnaryForestCardinalityMachine.lean#L135)
· [Output size at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestCardinalityMachine.lean#L405)
· [Exact forest size in the enumerator format](OnlineReachabilityPreservers/SteinerUnaryForestCardinalityMachine.lean#L428)
· [Uniform polynomial at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestCardinalityMachine.lean#L460).

The native enumeration takes the original graph vertex count
and forest height. The exact forest cap passes directly to the
ordered-pair enumerator. Its output contains one row for each
ordered pair of canonical ranks, in the row order used by the
weighted input tables. For forest size \(N\), the unary row
word has length \(N^3+N^2\).
[Canonical ordered pair rows](OnlineReachabilityPreservers/SteinerUnaryForestPairEnumerationMachine.lean#L10)
· [Native count and pair enumeration](OnlineReachabilityPreservers/SteinerUnaryForestPairEnumerationMachine.lean#L63)
· [Exact unary row length](OnlineReachabilityPreservers/SteinerUnaryForestPairEnumerationMachine.lean#L152)
· [Output size at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestPairEnumerationMachine.lean#L158)
· [Exact native enumeration from original inputs](OnlineReachabilityPreservers/SteinerUnaryForestPairEnumerationMachine.lean#L172)
· [Uniform polynomial at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestPairEnumerationMachine.lean#L200).

The native price packet builder reads the graph and two rank word
prefixes once. Each ordered pair uses copies of those prefixes and
the two original unary ranks. The builder preserves row order and
separates each exact ranked price input with a packet boundary.
For a shared input of \(X\) symbols the output length is at most
\(X^2+X\) and the clock is \(3X^2+10X+8\).
[Source-preserving native word copy](OnlineReachabilityPreservers/SteinerStackWordCopy.lean#L117)
· [Native packet builder](OnlineReachabilityPreservers/SteinerUnaryForestPriceFramesMachine.lean#L138)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryForestPriceFramesMachine.lean#L395)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryForestPriceFramesMachine.lean#L415)
· [Quadratic transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestPriceFramesMachine.lean#L452)
· [Canonical enumeration as input](OnlineReachabilityPreservers/SteinerUnaryForestPriceFramesMachine.lean#L480)
· [Exact price packet for every canonical pair](OnlineReachabilityPreservers/SteinerUnaryForestPriceFramesMachine.lean#L523)
· [Exact shared input length](OnlineReachabilityPreservers/SteinerUnaryForestPriceFramesMachine.lean#L534).

The native price loop opens each packet, runs the ranked price
solver, and copies its classified result to the output in the
same order. Every canonical pair returns the exact copied metric
weight, including zero and absence. The result word fits within
the input length, and the complete loop has a uniform polynomial
transition bound at fixed height.
[Native price loop](OnlineReachabilityPreservers/SteinerUnaryForestPriceRowsMachine.lean#L82)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryForestPriceRowsMachine.lean#L287)
· [Exact native stream run](OnlineReachabilityPreservers/SteinerUnaryForestPriceRowsMachine.lean#L345)
· [Uniform polynomial at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestPriceRowsMachine.lean#L375)
· [Exact handoff from the packet builder](OnlineReachabilityPreservers/SteinerUnaryForestPriceRowsMachine.lean#L395)
· [Typed forest weights in canonical order](OnlineReachabilityPreservers/SteinerUnaryForestPriceRowsMachine.lean#L403)
· [Native run on the built packet stream](OnlineReachabilityPreservers/SteinerUnaryForestPriceRowsMachine.lean#L418).

The native price input preprocessor takes the original graph,
its vertex count, and the forest height. It builds the count input from
the two dimensions, enumerates the canonical ranks, and reuses
the dimensions to build both shared prefixes. The prefix is
placed directly before the rank rows for price packet assembly.
The remaining transitions and added symbols are linear in the
original word, beyond the cost and size of enumerating the pairs.
[Original graph and dimensions input](OnlineReachabilityPreservers/SteinerUnaryForestPriceInputMachine.lean#L22)
· [Native shared input preprocessor](OnlineReachabilityPreservers/SteinerUnaryForestPriceInputMachine.lean#L162)
· [Prepared word size](OnlineReachabilityPreservers/SteinerUnaryForestPriceInputMachine.lean#L441)
· [Exact native preprocessor run](OnlineReachabilityPreservers/SteinerUnaryForestPriceInputMachine.lean#L532)
· [Uniform transition polynomial at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestPriceInputMachine.lean#L549).

One native run now starts with only the original graph and its
dimensions and returns the exact classified weight of every
ordered forest pair. Preparation, framing and price evaluation
pass their output tapes directly to the next stage. The time
bound composes the three transition bounds with the proved word
size bounds at fixed forest height.
[Native composition](OnlineReachabilityPreservers/SteinerUnaryForestWeightsMachine.lean#L86)
· [Composed transition bound](OnlineReachabilityPreservers/SteinerUnaryForestWeightsMachine.lean#L209)
· [Bound on the whole price column](OnlineReachabilityPreservers/SteinerUnaryForestWeightsMachine.lean#L215)
· [Uniform native polynomial at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestWeightsMachine.lean#L260)
· [Exact indexed copied weights](OnlineReachabilityPreservers/SteinerUnaryForestWeightsMachine.lean#L281)
· [Exact native run from the original graph](OnlineReachabilityPreservers/SteinerUnaryForestWeightsMachine.lean#L302).

The native price-table preparer reads the ordered keys with their
classified weight stream. It writes every key into the weighted
startup table, includes the exact cost and paid row for positive
weights, and writes one intrinsic free flag per key. The flag is
true exactly for a present zero-weight copied link. The boot and
paid rows match the weighted solver's existing encoding.
For \(X\) input symbols it takes at most \(5X+1\) transitions and
produces at most \(3X\) output symbols.
[Exact positive prices](OnlineReachabilityPreservers/SteinerUnaryForestPriceTableMachine.lean#L43)
· [Exact paid keys](OnlineReachabilityPreservers/SteinerUnaryForestPriceTableMachine.lean#L68)
· [Exact intrinsic free flags](OnlineReachabilityPreservers/SteinerUnaryForestPriceTableMachine.lean#L92)
· [Native table preparer](OnlineReachabilityPreservers/SteinerUnaryForestPriceTableMachine.lean#L280)
· [Linear output bound](OnlineReachabilityPreservers/SteinerUnaryForestPriceTableMachine.lean#L668)
· [Uniform linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestPriceTableMachine.lean#L707)
· [Exact canonical pair and weight streams](OnlineReachabilityPreservers/SteinerUnaryForestPriceTableMachine.lean#L805)
· [Native run with the weighted forest encoding](OnlineReachabilityPreservers/SteinerUnaryForestPriceTableMachine.lean#L815).

The fixed weighted fields now have a single native construction
from the original graph, its vertex count, and the forest height.
The machine prepares a canonical key stream, preserves the original
input for the copied-weight computation, and joins the two exact
streams before the weighted table preparer runs. Its output gives
the solver's boot prices and paid keys for any request list, plus
one intrinsic free flag per canonical key.
[Original graph encoding](OnlineReachabilityPreservers/SteinerUnaryForestPriceFieldsMachine.lean#L29)
· [Combined native machine](OnlineReachabilityPreservers/SteinerUnaryForestPriceFieldsMachine.lean#L157)
· [Bounded output size](OnlineReachabilityPreservers/SteinerUnaryForestPriceFieldsMachine.lean#L444)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryForestPriceFieldsMachine.lean#L461)
· [Uniform fixed-height transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestPriceFieldsMachine.lean#L523)
· [Agreement for every demand list](OnlineReachabilityPreservers/SteinerUnaryForestPriceFieldsMachine.lean#L543).

For one terminal and orientation, the shared framer reuses the
request header and the dimension prefixes for all canonical pairs.
The native attachment loop opens each resulting packet, runs the
ranked attachment check, and emits one exact entry or exit bit per
pair. The order is the same as the copied price and free columns.
[Exact canonical payload](OnlineReachabilityPreservers/SteinerUnaryForestRankedAttachmentFramesMachine.lean#L39)
· [Exact attachment packets](OnlineReachabilityPreservers/SteinerUnaryForestRankedAttachmentFramesMachine.lean#L72)
· [Native shared framing](OnlineReachabilityPreservers/SteinerUnaryForestRankedAttachmentFramesMachine.lean#L89)
· [Native attachment loop](OnlineReachabilityPreservers/SteinerUnaryForestRankedAttachmentRowsMachine.lean#L94)
· [Uniform fixed-height transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestRankedAttachmentRowsMachine.lean#L327)
· [One verdict per candidate](OnlineReachabilityPreservers/SteinerUnaryForestRankedAttachmentRowsMachine.lean#L342)
· [Exact input from the shared framer](OnlineReachabilityPreservers/SteinerUnaryForestRankedAttachmentRowsMachine.lean#L346)
· [Native typed entry or exit column](OnlineReachabilityPreservers/SteinerUnaryForestRankedAttachmentRowsMachine.lean#L354).

One native run now begins with the original dimensions, terminal,
and orientation. It prepares the canonical pairs, changes the
shared prefix separator to the attachment separator, and passes
the live words to the framer and attachment loop. A forest with
\(N\) indexed vertices gives exactly \(N^2\) typed verdict bits.
[Reusable shared-prefix construction](OnlineReachabilityPreservers/SteinerUnaryForestPriceInputMachine.lean#L496)
· [Original terminal input](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentColumnMachine.lean#L22)
· [Combined native program](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentColumnMachine.lean#L118)
· [Exact number of verdicts](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentColumnMachine.lean#L330)
· [Exact native attachment column](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentColumnMachine.lean#L337)
· [Uniform polynomial at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestAttachmentColumnMachine.lean#L379).

The native free-row scan reads the canonical keys and the three
aligned intrinsic, entry, and exit columns. It consumes one bit
from each column per key and keeps that key when any bit is true.
The result is exactly the weighted solver's free list for the
request, with the original key order. For \(X\) input symbols the
clock is \(4X\), and the output has at most \(X\) symbols.
[Native free-row scan](OnlineReachabilityPreservers/SteinerUnaryForestFreeRowsMachine.lean#L105)
· [Linear output size](OnlineReachabilityPreservers/SteinerUnaryForestFreeRowsMachine.lean#L406)
· [Exact native scan](OnlineReachabilityPreservers/SteinerUnaryForestFreeRowsMachine.lean#L416)
· [Linear transition polynomial](OnlineReachabilityPreservers/SteinerUnaryForestFreeRowsMachine.lean#L437)
· [Exact typed ordered free rows](OnlineReachabilityPreservers/SteinerUnaryForestFreeRowsMachine.lean#L476)
· [Exact canonical rank and verdict words](OnlineReachabilityPreservers/SteinerUnaryForestFreeRowsMachine.lean#L518)
· [Native weighted request free rows](OnlineReachabilityPreservers/SteinerUnaryForestFreeRowsMachine.lean#L546).

The per-request free-row machine takes the original dimensions and
terminals with the intrinsic free flags from startup. It produces
the canonical ranks and both attachment columns and passes the
live words to the native selector. The output is the exact free
list of the indexed weighted request, with a quadratic bound on
its serialized length and a fixed-height transition polynomial.
[Request fields and stored flags](OnlineReachabilityPreservers/SteinerUnaryForestRequestFreeMachine.lean#L28)
· [Typed free rows](OnlineReachabilityPreservers/SteinerUnaryForestRequestFreeMachine.lean#L41)
· [Combined native program](OnlineReachabilityPreservers/SteinerUnaryForestRequestFreeMachine.lean#L189)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryForestRequestFreeMachine.lean#L473)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryForestRequestFreeMachine.lean#L508)
· [Uniform polynomial at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestRequestFreeMachine.lean#L588).

The original terminal rank uses the empty history. If \(B\) is
the number of histories of length at most the forest height,
the source rank is \(2(n+s)B\) and the sink rank is
\((2(2n+t)+1)B\). The machine builds the layer and orientation
factor, counts \(B\) from the original dimensions, and computes
the unary product. Both outputs agree exactly with the indexed
weighted request fields.
[Canonical source rank](OnlineReachabilityPreservers/SteinerUnaryForestTerminalRankMachine.lean#L15)
· [Canonical sink rank](OnlineReachabilityPreservers/SteinerUnaryForestTerminalRankMachine.lean#L24)
· [Typed source field](OnlineReachabilityPreservers/SteinerUnaryForestTerminalRankMachine.lean#L47)
· [Typed target field](OnlineReachabilityPreservers/SteinerUnaryForestTerminalRankMachine.lean#L60)
· [Native terminal machine](OnlineReachabilityPreservers/SteinerUnaryForestTerminalRankMachine.lean#L167)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryForestTerminalRankMachine.lean#L466)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryForestTerminalRankMachine.lean#L484)
· [Uniform polynomial at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestTerminalRankMachine.lean#L524).

The shared request framer reads the height, vertex count, source,
and sink once, followed by the stored intrinsic flags. It writes
the two exact terminal-rank inputs and the exact free-row input.
For an input of length \(X\), framing takes at most \(9X\) native
transitions and emits at most \(7X\) symbols.
[Single-copy request input](OnlineReachabilityPreservers/SteinerUnaryForestRequestFramesMachine.lean#L33)
· [Exact child frames](OnlineReachabilityPreservers/SteinerUnaryForestRequestFramesMachine.lean#L40)
· [Native request framer](OnlineReachabilityPreservers/SteinerUnaryForestRequestFramesMachine.lean#L130)
· [Linear size bound](OnlineReachabilityPreservers/SteinerUnaryForestRequestFramesMachine.lean#L452)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryForestRequestFramesMachine.lean#L461)
· [Uniform linear polynomial](OnlineReachabilityPreservers/SteinerUnaryForestRequestFramesMachine.lean#L481).

The native request constructor starts with a single copy of the
original request and dimensions and the stored intrinsic flags.
It writes the exact source rank, sink rank, and free list in the
order expected by the weighted trace. Each field uses the trace's
actual unary symbols and separator. The size and transition bounds
are polynomial at fixed forest height.
[One weighted request word](OnlineReachabilityPreservers/SteinerUnaryForestRequestPacketMachine.lean#L64)
· [Exact insertion into the weighted suffix](OnlineReachabilityPreservers/SteinerUnaryForestRequestPacketMachine.lean#L71)
· [Original request with stored flags](OnlineReachabilityPreservers/SteinerUnaryForestRequestPacketMachine.lean#L79)
· [Native request constructor](OnlineReachabilityPreservers/SteinerUnaryForestRequestPacketMachine.lean#L205)
· [Polynomial output size](OnlineReachabilityPreservers/SteinerUnaryForestRequestPacketMachine.lean#L528)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryForestRequestPacketMachine.lean#L573)
· [Uniform polynomial at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestRequestPacketMachine.lean#L644).

For a chronological list of original requests, the native machine
keeps one copy of the dimensions and one intrinsic flag column.
Each iteration takes the next two labels, constructs that request's
weighted word, and appends it to the accumulated suffix. Repeated
arrivals retain their positions. The output is exactly the request
portion of the weighted solver's input and has a fixed-height
polynomial bound for both size and transitions.
[Compact chronological input](OnlineReachabilityPreservers/SteinerUnaryForestChronologicalRequestsMachine.lean#L24)
· [Prefix order](OnlineReachabilityPreservers/SteinerUnaryForestChronologicalRequestsMachine.lean#L39)
· [Exact weighted solver suffix](OnlineReachabilityPreservers/SteinerUnaryForestChronologicalRequestsMachine.lean#L46)
· [Native chronological program](OnlineReachabilityPreservers/SteinerUnaryForestChronologicalRequestsMachine.lean#L170)
· [Polynomial output size](OnlineReachabilityPreservers/SteinerUnaryForestChronologicalRequestsMachine.lean#L640)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryForestChronologicalRequestsMachine.lean#L677)
· [Uniform polynomial at fixed height](OnlineReachabilityPreservers/SteinerUnaryForestChronologicalRequestsMachine.lean#L716).

The fixed-field adapter takes the computed forest cardinality,
boot prices, paid keys, and intrinsic flags. It writes the exact
weighted startup prefix, with the intrinsic flags in a separate
field for the request loop. It grows the word by one symbol and
takes at most \(3X+1\) native transitions for \(X\) input symbols.
[Calculated input fields](OnlineReachabilityPreservers/SteinerUnaryForestWeightedStartupMachine.lean#L47)
· [Native adapter](OnlineReachabilityPreservers/SteinerUnaryForestWeightedStartupMachine.lean#L131)
· [Exact output length](OnlineReachabilityPreservers/SteinerUnaryForestWeightedStartupMachine.lean#L315)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryForestWeightedStartupMachine.lean#L326)
· [Uniform linear polynomial](OnlineReachabilityPreservers/SteinerUnaryForestWeightedStartupMachine.lean#L353)
· [Agreement with the calculated forest fields](OnlineReachabilityPreservers/SteinerUnaryForestWeightedStartupMachine.lean#L367)
· [Exact prefix of the weighted trace](OnlineReachabilityPreservers/SteinerUnaryForestWeightedStartupMachine.lean#L382).

One native startup now takes the original graph and its dimensions
and computes the weighted prefix and the intrinsic mask. It keeps
the graph while counting the forest vertices, computes the exact
price and paid fields, and joins the live results in the adapter.
The fixed prefix agrees with the solver for every later request
list. The output length and transition clock are polynomial at
fixed forest height.
[Original graph input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalStartupMachine.lean#L41)
· [Combined native machine](OnlineReachabilityPreservers/SteinerUnaryForestOriginalStartupMachine.lean#L188)
· [Polynomial output size](OnlineReachabilityPreservers/SteinerUnaryForestOriginalStartupMachine.lean#L466)
· [Agreement for every request list](OnlineReachabilityPreservers/SteinerUnaryForestOriginalStartupMachine.lean#L504)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryForestOriginalStartupMachine.lean#L516)
· [Uniform fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryForestOriginalStartupMachine.lean#L569).

From one original graph and arrival list, the native assembler
now writes the entire input to the weighted solver. It copies the
dimensions while opening the graph word, preserves the original
arrivals through startup, and passes the computed intrinsic mask
to the chronological request loop. It then joins the exact startup
prefix and exact request words in a tagged copy of the solver's alphabet.
[Original graph and arrivals](OnlineReachabilityPreservers/SteinerUnaryForestOriginalWeightedInputMachine.lean#L29)
· [Exact weighted input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalWeightedInputMachine.lean#L33)
· [Combined native program](OnlineReachabilityPreservers/SteinerUnaryForestOriginalWeightedInputMachine.lean#L154)
· [Polynomial output length](OnlineReachabilityPreservers/SteinerUnaryForestOriginalWeightedInputMachine.lean#L551)
· [Exact native assembly](OnlineReachabilityPreservers/SteinerUnaryForestOriginalWeightedInputMachine.lean#L593)
· [Uniform fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryForestOriginalWeightedInputMachine.lean#L660).

The assembled word now feeds the native weighted solver in the
same run from the original graph and arrivals. The exact output
encodes the chronological cut records and final table of the zero-start
weighted forest phase. The forest refinement identifies their cut sets
and encoded charges with the original network after relabeling. Both the output
length and total transition clock are polynomial at fixed height.
[Combined native weighted phase](OnlineReachabilityPreservers/SteinerUnaryForestOriginalWeightedTraceMachine.lean#L105)
· [Exact zero-start result encoding](OnlineReachabilityPreservers/SteinerUnaryForestOriginalWeightedTraceMachine.lean#L31)
· [Agreement with the forest cuts and charges](OnlineReachabilityPreservers/SteinerUnaryWeightedForestInput.lean#L96)
· [Polynomial result length](OnlineReachabilityPreservers/SteinerUnaryForestOriginalWeightedTraceMachine.lean#L262)
· [Exact native execution from the original trace](OnlineReachabilityPreservers/SteinerUnaryForestOriginalWeightedTraceMachine.lean#L302)
· [Uniform fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryForestOriginalWeightedTraceMachine.lean#L333).

The final-table extractor consumes the weighted trace's cut archive,
recognizes the exact table boundary, and returns each stored row in order
using the capacity packet alphabet. The existing capacity request format
adds one shared context before those rows. Extraction is linear in the
length of the weighted result word.
[Trace result layout](OnlineReachabilityPreservers/SteinerUnaryForestOriginalWeightedTraceMachine.lean#L349)
· [Capacity packet format](OnlineReachabilityPreservers/SteinerUnaryForestWeightedFinalTableMachine.lean#L28)
· [Native final-table extractor](OnlineReachabilityPreservers/SteinerUnaryForestWeightedFinalTableMachine.lean#L105)
· [Linear execution](OnlineReachabilityPreservers/SteinerUnaryForestWeightedFinalTableMachine.lean#L211)
· [Application to the original graph's weighted result](OnlineReachabilityPreservers/SteinerUnaryForestWeightedFinalTableMachine.lean#L244).

One native run turns the compact weighted rows and a shared capacity
context into the signed capacity table. The program assembles each
capacity request, keeps the vertex header, and runs the exact capacity
table machine on the requests in order. The table starts at zero flow.
[Compact input layout](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredCapacitiesMachine.lean#L21)
· [Native capacity program](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredCapacitiesMachine.lean#L110)
· [Result length bound](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredCapacitiesMachine.lean#L265)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredCapacitiesMachine.lean#L286)
· [Uniform polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedStoredCapacitiesMachine.lean#L338).

For the original graph, the rounding context contains the intrinsic
zero-price links and uses the maximum of one and the total paid price
as its scale. The signed table from the final weighted rows gives the
exact clipped rounding units at every copied pair, including pairs
with no forest link. The native certificate takes this context and the
compact weighted table as its input.
[Intrinsic links selected by the startup mask](OnlineReachabilityPreservers/SteinerUnaryForestIntrinsicCapacities.lean#L38)
· [Scale from the original paid prices](OnlineReachabilityPreservers/SteinerUnaryForestIntrinsicCapacities.lean#L58)
· [Exact ordered capacity values](OnlineReachabilityPreservers/SteinerUnaryForestIntrinsicCapacities.lean#L126)
· [Units at copied pairs](OnlineReachabilityPreservers/SteinerUnaryForestIntrinsicCapacities.lean#L181)
· [Execution with the intrinsic context](OnlineReachabilityPreservers/SteinerUnaryForestIntrinsicCapacities.lean#L199).

From the counted forest size and its stored intrinsic mask, the native
selector generates the canonical key stream and prepares two all-false
attachment columns. It returns each permanent free link in key order.
Its clock is cubic in the supplied word length.
[Exact input to the existing selector](OnlineReachabilityPreservers/SteinerUnaryForestIntrinsicFreeMachine.lean#L26)
· [Native selection program](OnlineReachabilityPreservers/SteinerUnaryForestIntrinsicFreeMachine.lean#L144)
· [Exact execution from the mask](OnlineReachabilityPreservers/SteinerUnaryForestIntrinsicFreeMachine.lean#L319)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryForestIntrinsicFreeMachine.lean#L401)
· [Uniform cubic polynomial](OnlineReachabilityPreservers/SteinerUnaryForestIntrinsicFreeMachine.lean#L387).

The original startup result supplies both operands for the rounding
context. The native extractor reads the boot price word and counted
intrinsic mask, drops the paid key list, and restores their order. The
retained fields are tagged copies of the boot and free-link inputs.
[Two retained fields](OnlineReachabilityPreservers/SteinerUnaryForestCapacityStartupFieldsMachine.lean#L52)
· [Native extraction program](OnlineReachabilityPreservers/SteinerUnaryForestCapacityStartupFieldsMachine.lean#L151)
· [Linear extraction](OnlineReachabilityPreservers/SteinerUnaryForestCapacityStartupFieldsMachine.lean#L257)
· [Agreement with the original startup result](OnlineReachabilityPreservers/SteinerUnaryForestCapacityStartupFieldsMachine.lean#L321)
· [Output length](OnlineReachabilityPreservers/SteinerUnaryForestCapacityStartupFieldsMachine.lean#L344).

The rounding controls machine runs the native weighted startup on a
supplied price word and retains its low-first binary ceiling and unary
supply. For the exact original forest prices, both fields encode the
paid scale used in the paper.
[Exact original scale](OnlineReachabilityPreservers/SteinerUnaryWeightedRoundingControlsMachine.lean#L31)
· [Native control program](OnlineReachabilityPreservers/SteinerUnaryWeightedRoundingControlsMachine.lean#L130)
· [Bounded output length](OnlineReachabilityPreservers/SteinerUnaryWeightedRoundingControlsMachine.lean#L278)
· [Exact execution from the price word](OnlineReachabilityPreservers/SteinerUnaryWeightedRoundingControlsMachine.lean#L292)
· [Uniform polynomial](OnlineReachabilityPreservers/SteinerUnaryWeightedRoundingControlsMachine.lean#L339).

The native serializer combines the counted size, intrinsic keys and
both scale fields into the capacity program's vertex header and shared
context. Appending the compact weighted rows gives the exact capacity
input. The serializer preserves order in linear time.
[Exact capacity input after joining the rows](OnlineReachabilityPreservers/SteinerUnaryWeightedRoundingContextMachine.lean#L33)
· [Native context serializer](OnlineReachabilityPreservers/SteinerUnaryWeightedRoundingContextMachine.lean#L148)
· [Exact output length](OnlineReachabilityPreservers/SteinerUnaryWeightedRoundingContextMachine.lean#L244)
· [Linear execution](OnlineReachabilityPreservers/SteinerUnaryWeightedRoundingContextMachine.lean#L251)
· [Uniform bound](OnlineReachabilityPreservers/SteinerUnaryWeightedRoundingContextMachine.lean#L307).

Starting with the native original-graph startup result, the combined
program opens the two operands, preserves the counted size, and
computes both the permanent free keys and the paid scale. It returns
the exact shared prefix for the capacity table in one native run.
[Output context](OnlineReachabilityPreservers/SteinerUnaryForestRoundingContextFromStartup.lean#L25)
· [Combined native program](OnlineReachabilityPreservers/SteinerUnaryForestRoundingContextFromStartup.lean#L207)
· [Polynomial output length](OnlineReachabilityPreservers/SteinerUnaryForestRoundingContextFromStartup.lean#L542)
· [Exact execution from startup](OnlineReachabilityPreservers/SteinerUnaryForestRoundingContextFromStartup.lean#L564)
· [Uniform polynomial](OnlineReachabilityPreservers/SteinerUnaryForestRoundingContextFromStartup.lean#L634).

The original-graph context machine runs native startup on the original
vertex, height and arc fields. It mounts the context constructor so the
startup output tape serves directly as its input. The complete shared
capacity context has a polynomial size and clock at fixed height.
[Original graph encoding](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundingContextMachine.lean#L14)
· [Native program](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundingContextMachine.lean#L64)
· [Prefix length](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundingContextMachine.lean#L159)
· [Exact execution from the original graph](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundingContextMachine.lean#L177)
· [Fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundingContextMachine.lean#L210).

The original weighted trace now feeds its result directly to the native
table extractor. The combined program returns the compact weighted rows
from the original graph and chronological arrivals, in the format
required by the capacity context. Its bound includes the native weighted
solve, a linear scan and restoration of the row order.
[Exact compact result](OnlineReachabilityPreservers/SteinerUnaryForestOriginalFinalTableMachine.lean#L19)
· [Combined native program](OnlineReachabilityPreservers/SteinerUnaryForestOriginalFinalTableMachine.lean#L70)
· [Result length bound](OnlineReachabilityPreservers/SteinerUnaryForestOriginalFinalTableMachine.lean#L157)
· [Exact native run from the original trace](OnlineReachabilityPreservers/SteinerUnaryForestOriginalFinalTableMachine.lean#L171)
· [Fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryForestOriginalFinalTableMachine.lean#L202).

The signed capacity program takes one original graph and its chronological
arrivals. It reads the graph for the shared rounding context, restores the
original trace for the weighted solver, and feeds the compact solver rows
and context to the capacity evaluator. The result encodes the exact clipped
units for every ordered pair in the copied forest. Its output size and clock
are polynomial at fixed height.
[Exact signed result](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacitiesMachine.lean#L17)
· [Native program](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacitiesMachine.lean#L165)
· [Polynomial result length](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacitiesMachine.lean#L471)
· [Exact execution](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacitiesMachine.lean#L499)
· [Fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacitiesMachine.lean#L551).

The capacity-cell adapter keeps the unary vertex count and the exact binary
capacity of each signed row. It preserves row order, empty words and padding.
The output uses the dense cell format for native indexed reads, and the
adapter scans and restores the cells in linear time.
[Capacity-cell format](OnlineReachabilityPreservers/SteinerUnarySignedCapacityCellsMachine.lean#L26)
· [Native program](OnlineReachabilityPreservers/SteinerUnarySignedCapacityCellsMachine.lean#L116)
· [Result length](OnlineReachabilityPreservers/SteinerUnarySignedCapacityCellsMachine.lean#L285)
· [Exact linear execution](OnlineReachabilityPreservers/SteinerUnarySignedCapacityCellsMachine.lean#L301).

The original-trace program now mounts that adapter directly on the signed
capacity tape. It emits the forest size and the ordered binary cells. The
source rank selects the row and the target rank selects its column. At
that address, each copied forest edge has its exact rounding units clipped
at the paper's scale.
[Exact indexed values](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacityCellsMachine.lean#L56)
· [Copied forest edge](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacityCellsMachine.lean#L75)
· [Native program](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacityCellsMachine.lean#L163)
· [Exact execution from the original trace](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacityCellsMachine.lean#L269)
· [Fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacityCellsMachine.lean#L298).

The dyadic rounding test has an equivalent formulation in significant bit
lengths. A forward scan starts at the full tier capacity, carries the
minimum width through the ancestor history, and checks each draw by an
integer comparison. Lean checks the zero-capacity case and proves that the
clipped capacity values give the original forest-leg decisions.
[Exact cutoff comparison](OnlineReachabilityPreservers/SteinerForestHistoryWidths.lean#L55)
· [Root state](OnlineReachabilityPreservers/SteinerForestHistoryWidths.lean#L105)
· [History update](OnlineReachabilityPreservers/SteinerForestHistoryWidths.lean#L137)
· [Forest-leg equivalence](OnlineReachabilityPreservers/SteinerForestHistoryWidths.lean#L165)
· [Forward history recurrence](OnlineReachabilityPreservers/SteinerForestHistoryWidths.lean#L201).

The native significant-width reader scans a low-first binary word and
counts only the positions through its most significant one. It returns
the exact count in unary, including zero for empty or all-zero words.
[Native program](OnlineReachabilityPreservers/SteinerBinarySignificantWidthMachine.lean#L69)
· [Result length](OnlineReachabilityPreservers/SteinerBinarySignificantWidthMachine.lean#L31)
· [Exact linear execution](OnlineReachabilityPreservers/SteinerBinarySignificantWidthMachine.lean#L161).

The native history step takes the current tier, the parent code, the
sample exponent and the two bit lengths. It computes the next ancestor
minimum, spends the available exponent on the parent drop and draw
width, and emits the decision followed by the new code. Lean verifies
the same width recurrence for every supplied packet in linear time.
[Exact step output](OnlineReachabilityPreservers/SteinerUnaryForestHistoryWidthStepMachine.lean#L27)
· [Native program](OnlineReachabilityPreservers/SteinerUnaryForestHistoryWidthStepMachine.lean#L146)
· [Result length](OnlineReachabilityPreservers/SteinerUnaryForestHistoryWidthStepMachine.lean#L563)
· [Exact linear execution](OnlineReachabilityPreservers/SteinerUnaryForestHistoryWidthStepMachine.lean#L572).

The composed history step reads both the capacity and the draw as
low-first binary words. The native width reader supplies both significant
lengths to the history evaluator with the original tier state. At a
nonroot node the output bit equals the original cutoff test, and the
remaining tallies encode the next ancestor minimum.
[Native program](OnlineReachabilityPreservers/SteinerUnaryForestHistoryBitStepMachine.lean#L137)
· [Result length](OnlineReachabilityPreservers/SteinerUnaryForestHistoryBitStepMachine.lean#L462)
· [Exact linear execution](OnlineReachabilityPreservers/SteinerUnaryForestHistoryBitStepMachine.lean#L474)
· [Original cutoff test](OnlineReachabilityPreservers/SteinerUnaryForestHistoryBitStepMachine.lean#L524).

The counted-table reader takes the source and target ranks followed by
the table from the capacity stage. It rearranges the three unary fields
and runs the native row-major reader. A present word keeps its marker and
every binary digit. At a copied forest address, its value is the exact
clipped rounding capacity.
[Counted-table identity](OnlineReachabilityPreservers/SteinerUnaryCountedCapacityReadMachine.lean#L26)
· [Value at a copied forest address](OnlineReachabilityPreservers/SteinerUnaryCountedCapacityReadMachine.lean#L34)
· [Native program](OnlineReachabilityPreservers/SteinerUnaryCountedCapacityReadMachine.lean#L125)
· [Exact polynomial execution](OnlineReachabilityPreservers/SteinerUnaryCountedCapacityReadMachine.lean#L352).

The original-trace capacity query takes both ranks and one graph and
arrival word. It saves the ranks during the capacity computation and
prepends them to the live cell table on the lookup input tape. A present
cell gives the exact marked binary word. A missing address gives an empty
word. Both the result length and the clock are polynomial at fixed height.
[Clipped value of a copied edge](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacityReadMachine.lean#L32)
· [Native program](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacityReadMachine.lean#L135)
· [Polynomial result length](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacityReadMachine.lean#L355)
· [Exact execution from the original trace](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacityReadMachine.lean#L368)
· [Fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCapacityReadMachine.lean#L411).

The original-trace ancestor program preserves the supplied tier state
and draw while it reads the ranked capacity. It feeds the live binary
word to the history step and returns the decision followed by the next
minimum code. With the scale-derived exponent, a permitted tier and the
exact parent code, the comparison gives the original cutoff at a
nonroot node. A missing cell gives an empty output. The program has a
polynomial clock at fixed height.
[Original forest cutoff](OnlineReachabilityPreservers/SteinerUnaryForestOriginalHistoryBitStepMachine.lean#L56)
· [Native program](OnlineReachabilityPreservers/SteinerUnaryForestOriginalHistoryBitStepMachine.lean#L228)
· [Polynomial result length](OnlineReachabilityPreservers/SteinerUnaryForestOriginalHistoryBitStepMachine.lean#L702)
· [Exact execution from the original trace](OnlineReachabilityPreservers/SteinerUnaryForestOriginalHistoryBitStepMachine.lean#L743)
· [Fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryForestOriginalHistoryBitStepMachine.lean#L782).

The forward history scan visits depths one through the node’s depth. It carries
the ancestor minimum and the conjunction of the draw decisions. Lean
proves that the exact capacity words from an original trace and the
supplied draws give the original forest-leg decision. Including the
independent root activation gives the exact selection at that tier.
[Ordered history rows](OnlineReachabilityPreservers/SteinerForestHistoryBitScan.lean#L58)
· [Forward scan equivalence](OnlineReachabilityPreservers/SteinerForestHistoryBitScan.lean#L111)
· [Original capacity words](OnlineReachabilityPreservers/SteinerForestHistoryBitScan.lean#L190)
· [Selection with root activation](OnlineReachabilityPreservers/SteinerForestHistoryBitScan.lean#L207).

The native history loop scans the supplied capacity and draw records in
depth order. It keeps one header and one current ancestor code, calls the
binary cutoff program for each row, and returns the final decision and
minimum code. Lean verifies a quadratic clock in the input length,
including empty histories and a decision that has already failed.
[Framed history records](OnlineReachabilityPreservers/SteinerUnaryForestHistoryBitScanMachine.lean#L25)
· [Original forest-leg output](OnlineReachabilityPreservers/SteinerUnaryForestHistoryBitScanMachine.lean#L42)
· [Native program](OnlineReachabilityPreservers/SteinerUnaryForestHistoryBitScanMachine.lean#L166)
· [Result length](OnlineReachabilityPreservers/SteinerUnaryForestHistoryBitScanMachine.lean#L597)
· [Exact quadratic execution](OnlineReachabilityPreservers/SteinerUnaryForestHistoryBitScanMachine.lean#L607).

The ranked history framer reads one counted table and a sequence of
source ranks, target ranks and binary draws. It preserves the table for
each lookup and emits the capacity and draw in request order. A missing
lookup contributes an empty capacity word. Every canonical copied pair
has a present cell. On the original table and canonical prefix ranks,
the emitted rows are exactly the sequence used by the forest-leg proof.
[Ranked draw frame](OnlineReachabilityPreservers/SteinerUnaryRankedHistoryRowsMachine.lean#L30)
· [Native program](OnlineReachabilityPreservers/SteinerUnaryRankedHistoryRowsMachine.lean#L190)
· [Result length](OnlineReachabilityPreservers/SteinerUnaryRankedHistoryRowsMachine.lean#L675)
· [Exact polynomial execution](OnlineReachabilityPreservers/SteinerUnaryRankedHistoryRowsMachine.lean#L695)
· [Original history order and values](OnlineReachabilityPreservers/SteinerUnaryRankedHistoryRowsMachine.lean#L759).

One native machine now computes the capacity table from the original
graph and chronological arrivals, reuses it across the supplied ranked
draws, and runs the full history scan. The capacity table is computed
once. With the canonical ranked draws and tier state, the output is the
exact original forest-leg decision and minimum. The input still supplies
the rank and draw fields and the test's starting state.
[Canonical supplied input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedHistoryMachine.lean#L57)
· [Original forest-leg output](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedHistoryMachine.lean#L65)
· [Native program](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedHistoryMachine.lean#L224)
· [Polynomial result length](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedHistoryMachine.lean#L613)
· [Exact execution from the original trace](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedHistoryMachine.lean#L637)
· [Fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedHistoryMachine.lean#L709).

The native tier-leg program reads the supplied root draw before the
original-trace history. A unit-capacity comparison accepts the root
precisely when its draw is strictly below two to the tier. The machine
starts the history scan with that decision and returns the joint
verdict and final minimum. The correspondence uses the original draw
values and canonical history ranks at the supplied tier.
[Exact root comparison](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierMachine.lean#L32)
· [Original root and leg selection](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierMachine.lean#L87)
· [Native program](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierMachine.lean#L222)
· [Polynomial result length](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierMachine.lean#L405)
· [Exact execution](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierMachine.lean#L423)
· [Fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierMachine.lean#L475).

The address recurrence adds one and the next label’s remaining block
offset to the parent rank. The orientation determines the order of the
two copied vertex ranks. The root draw starts its trial, root and tier
block. Each nonroot draw adds its side and child-history offset to that
same block. Reading the indexed seed field at these positions gives
exactly the canonical ranked tier input.
[Prefix rank update](OnlineReachabilityPreservers/SteinerForestAncestorAddresses.lean#L13)
· [Exact copied edge addresses](OnlineReachabilityPreservers/SteinerForestAncestorAddresses.lean#L158)
· [Root draw address](OnlineReachabilityPreservers/SteinerForestAncestorAddresses.lean#L194)
· [History draw address](OnlineReachabilityPreservers/SteinerForestAncestorAddresses.lean#L212)
· [Canonical input from indexed words](OnlineReachabilityPreservers/SteinerForestAncestorAddresses.lean#L259).

The native rank update computes the remaining history block from the
vertex count and remaining depth. It multiplies the block size by the
new label and adds that product and one to the parent rank. The returned
tallies give the canonical child rank on an exact prefix extension. Both
the output length and clock are polynomial at fixed height.
[Native input frame](OnlineReachabilityPreservers/SteinerUnaryHistoryRankAdvanceMachine.lean#L27)
· [Canonical prefix rank](OnlineReachabilityPreservers/SteinerUnaryHistoryRankAdvanceMachine.lean#L38)
· [Native program](OnlineReachabilityPreservers/SteinerUnaryHistoryRankAdvanceMachine.lean#L137)
· [Result length](OnlineReachabilityPreservers/SteinerUnaryHistoryRankAdvanceMachine.lean#L479)
· [Exact fixed-height execution](OnlineReachabilityPreservers/SteinerUnaryHistoryRankAdvanceMachine.lean#L508).

The native rank scan reads a whole list of vertex labels. It retains the
vertex count, decreases the remaining depth, and carries each prefix rank
into the next update. For a height-bounded history of valid vertex labels,
the output records give the canonical nonroot prefix ranks in depth order.
The same ranks appear in the copied capacity and seed-address formulas.
The output length and transition count are polynomial at fixed height.
[Input frame](OnlineReachabilityPreservers/SteinerUnaryHistoryRankScanMachine.lean#L32)
· [Native scan](OnlineReachabilityPreservers/SteinerUnaryHistoryRankScanMachine.lean#L778)
· [Canonical prefix ranks](OnlineReachabilityPreservers/SteinerUnaryHistoryRankScanMachine.lean#L865)
· [Exact address correspondence](OnlineReachabilityPreservers/SteinerUnaryHistoryRankScanMachine.lean#L889).

The prepared seed converter turns each early draw from high-first order
into a low-first binary lookup cell. It preserves the row order, every
digit, the divider, and all later fields and unread tape. The low-first
cell represents the exact original draw. The native clock is linear in
the length of the early field.
[Encoded binary cells](OnlineReachabilityPreservers/SteinerSeedEarlyLowCellsMachine.lean#L18)
· [Native conversion](OnlineReachabilityPreservers/SteinerSeedEarlyLowCellsMachine.lean#L255)
· [Exact prepared packet](OnlineReachabilityPreservers/SteinerSeedEarlyLowCellsMachine.lean#L288)
· [Exhausted case](OnlineReachabilityPreservers/SteinerSeedEarlyLowCellsMachine.lean#L317).

The native graph and tape startup samples the exact seed budget and decodes
the seed before converting the early draws into low-first binary cells.
The converter preserves the order and numerical values of those draws,
the later seed fields, and the unread tape. The output distinguishes
sampling exhaustion from decoding exhaustion. Its length and the native
transition bound are polynomial at fixed height. The correspondence
theorem identifies the result with the original typed seed decoder.
[Exact native run](OnlineReachabilityPreservers/SteinerUnaryGraphSeedLowCellsMachine.lean#L287)
· [Fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphSeedLowCellsMachine.lean#L303)
· [Output length](OnlineReachabilityPreservers/SteinerUnaryGraphSeedLowCellsMachine.lean#L339)
· [Typed seed correspondence](OnlineReachabilityPreservers/SteinerUnaryGraphSeedLowCellsMachine.lean#L373).

For a supplied trial, root, tier, direction, and history, the seed positions
select the root draw and the draws at each ancestor in order. The padded
fixed-width cells produce the same acceptance decision and minimum capacity
code as the draws in the original typed decode. This correspondence also
preserves decoder failure.
[Indexed cell input](OnlineReachabilityPreservers/SteinerForestRankedTierSeedCells.lean#L53)
· [Exact fixed-width result](OnlineReachabilityPreservers/SteinerForestRankedTierSeedCells.lean#L78)
· [Decoded seed correspondence](OnlineReachabilityPreservers/SteinerForestRankedTierSeedCells.lean#L103).

The native seed-cell reader uses a supplied list of positions to read the
prepared low-first packet. It keeps the order and repetitions of requests,
returns an empty word for an absent position, and preserves the early-field
divider and every subsequent symbol. The transition count and output length
are polynomial in the complete prepared packet and unary address stream.
[Raw packet framing](OnlineReachabilityPreservers/SteinerSeedLowCellLookupMachine.lean#L48)
· [Ordered lookups](OnlineReachabilityPreservers/SteinerSeedLowCellLookupMachine.lean#L55)
· [Output frame](OnlineReachabilityPreservers/SteinerSeedLowCellLookupMachine.lean#L329)
· [Exact native lookup run](OnlineReachabilityPreservers/SteinerSeedLowCellLookupMachine.lean#L352)
· [Polynomial time](OnlineReachabilityPreservers/SteinerSeedLowCellLookupMachine.lean#L394).

The composed native program takes the original graph and fair tape with a
supplied ordered list of positions. It reads and decodes the exact budget
before accessing those early draws on the live tape. Each reply contains
the selected word and an empty second field in the history-row encoding.
Sampling exhaustion yields an empty result. Decoder exhaustion returns
the external suffix marker and its unread bits. A successful reply keeps
every later seed field and both unread tape suffixes. These are exact
transport and access bounds at fixed height.
[Original input with positions](OnlineReachabilityPreservers/SteinerUnaryGraphSeedLowCellLookupMachine.lean#L113)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryGraphSeedLowCellLookupMachine.lean#L505)
· [Fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphSeedLowCellLookupMachine.lean#L525)
· [Output bound](OnlineReachabilityPreservers/SteinerUnaryGraphSeedLowCellLookupMachine.lean#L542)
· [Original decoder projection](OnlineReachabilityPreservers/SteinerUnaryGraphSeedLowCellLookupMachine.lean#L579).

For a supplied trial, root, tier, direction, and history, the ordered query
list starts with the gate and then includes every nonroot prefix. Its
positions are the exact seed coordinates, with the prefix ranks from the
native history scan. After a successful original decode, the lookup
returns the full list before the preserved suffix. Pairing the replies with
their copied edges gives the same decision and minimum capacity code as
the original typed sample.
[Exact positions](OnlineReachabilityPreservers/SteinerForestSeedPositionBatch.lean#L23)
· [Native history ranks](OnlineReachabilityPreservers/SteinerForestSeedPositionBatch.lean#L65)
· [Matching replies to copied edges](OnlineReachabilityPreservers/SteinerForestSeedPositionBatch.lean#L91)
· [Exact reply and tier result](OnlineReachabilityPreservers/SteinerForestSeedPositionBatch.lean#L112).

Given the unary dimensions, the native root-position program computes
`trial × vertex count + root`, forms the tier index within that root,
and multiplies by twice the history count plus one. With the graph’s
exact history count and proposal width, the result is the canonical
position of the root draw. The tape lengths and transition count are
polynomial in the supplied unary input.
[Root-position correspondence](OnlineReachabilityPreservers/SteinerUnaryForestSeedBaseMachine.lean#L57)
· [Native run](OnlineReachabilityPreservers/SteinerUnaryForestSeedBaseMachine.lean#L478)
· [Polynomial time](OnlineReachabilityPreservers/SteinerUnaryForestSeedBaseMachine.lean#L524)
· [Output frame](OnlineReachabilityPreservers/SteinerUnaryForestSeedBaseMachine.lean#L536).

The native batch accepts a root base, a side offset, and the ordered unary
prefix ranks. It writes the gate query first, then adds the side offset,
one, and each prefix rank. The output is the address prefix of the native
lookup input. Both tape length and transition count are quadratic in the
supplied unary frame. The correspondence identifies these requests with
the exact original decoder positions on the canonical operands.
[Canonical requests](OnlineReachabilityPreservers/SteinerUnaryForestSeedPositionBatchMachine.lean#L24)
· [Rank input wire](OnlineReachabilityPreservers/SteinerUnaryForestSeedPositionBatchMachine.lean#L40)
· [Output frame](OnlineReachabilityPreservers/SteinerUnaryForestSeedPositionBatchMachine.lean#L439)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryForestSeedPositionBatchMachine.lean#L467)
· [Polynomial time](OnlineReachabilityPreservers/SteinerUnaryForestSeedPositionBatchMachine.lean#L511).

One native machine now computes the root base and the prefix ranks, then
uses their live outputs to write the address prefix. The input supplies
the unary seed dimensions, side offset, trial, root, tier, and history
labels. At fixed height the clock and output length are polynomial in this
input. With the canonical dimensions, side offset, and history, the
emitted positions are exactly the corresponding decoder coordinates.
[Canonical address prefix](OnlineReachabilityPreservers/SteinerUnaryForestSeedQueryMachine.lean#L59)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryForestSeedQueryMachine.lean#L459)
· [Fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryForestSeedQueryMachine.lean#L504)
· [Output frame](OnlineReachabilityPreservers/SteinerUnaryForestSeedQueryMachine.lean#L517).

The native query calculation now feeds the original graph-and-tape
startup and lookup. With supplied unary seed dimensions and a trial,
root, tier, side offset, and history labels, the program computes the
positions and uses them to read the corresponding seed cells. On
canonical inputs those cells are the original root and ancestor draws.
The program preserves the startup’s exhaustion responses and the later
fields on success. Its transition count and output size are polynomial
at fixed height.
[Original input and coordinates](OnlineReachabilityPreservers/SteinerUnaryForestSeedLegLookupMachine.lean#L29)
· [Exact source correspondence](OnlineReachabilityPreservers/SteinerUnaryForestSeedLegLookupMachine.lean#L39)
· [Composed native run](OnlineReachabilityPreservers/SteinerUnaryForestSeedLegLookupMachine.lean#L326)
· [Fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryForestSeedLegLookupMachine.lean#L378)
· [Output frame](OnlineReachabilityPreservers/SteinerUnaryForestSeedLegLookupMachine.lean#L395).

The native dimension program takes the original unary graph. It computes
the vertex count, distinct arc count, and proposal width, then uses the
computed vertex tally to count all histories up to the fixed height.
The four exact fields have polynomial transition and output bounds.
[Exact dimension fields](OnlineReachabilityPreservers/SteinerUnaryGraphSeedHistoryDimensionsMachine.lean#L36)
· [Native run on the original graph](OnlineReachabilityPreservers/SteinerUnaryGraphSeedHistoryDimensionsMachine.lean#L356)
· [Fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryGraphSeedHistoryDimensionsMachine.lean#L395)
· [Output frame](OnlineReachabilityPreservers/SteinerUnaryGraphSeedHistoryDimensionsMachine.lean#L418).

The native query framer accepts the four computed dimensions and the
trial, root, tier, direction, and ordered history labels. It writes
the exact input for the native address calculation, including the
direction-dependent history offset and the repeated vertex tally for
ranking. The unary input clock is linear. The output length is linear
in that input at fixed height.
[Graph dimension wire](OnlineReachabilityPreservers/SteinerUnaryForestSeedQueryFrameMachine.lean#L59)
· [Exact native assembly](OnlineReachabilityPreservers/SteinerUnaryForestSeedQueryFrameMachine.lean#L528)
· [Fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryForestSeedQueryFrameMachine.lean#L557)
· [Output frame](OnlineReachabilityPreservers/SteinerUnaryForestSeedQueryFrameMachine.lean#L574).

One native program now reads the gate and history draws for a tier from
the original graph and supplied fair tape using only the leg coordinates.
It computes the dimensions on a live copy of the graph, then uses the
result to build the query while keeping the graph and tape for the reader.
The typed output theorem identifies every position with the original
seed coordinates. The whole stage has polynomial transition and output
bounds at fixed height, including the reader’s exhaustion responses.
[Original input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalSeedLegMachine.lean#L51)
· [Native execution](OnlineReachabilityPreservers/SteinerUnaryForestOriginalSeedLegMachine.lean#L528)
· [Native original reply](OnlineReachabilityPreservers/SteinerUnaryForestOriginalSeedLegMachine.lean#L599)
· [Fixed-height polynomial](OnlineReachabilityPreservers/SteinerUnaryForestOriginalSeedLegMachine.lean#L611)
· [Output frame](OnlineReachabilityPreservers/SteinerUnaryForestOriginalSeedLegMachine.lean#L628).

The native reply framer distinguishes sampling exhaustion, decoder
exhaustion, and returned draws. It gives the first draw a separate
boundary and keeps the later history replies and unread seed fields
as received. Every finite fair tape at canonical leg coordinates has
one of these three input formats. The framer uses linear time and adds
at most one symbol.
[Original input formats](OnlineReachabilityPreservers/SteinerForestSeedReplyFrameMachine.lean#L129)
· [Exact successful root and prefix replies](OnlineReachabilityPreservers/SteinerForestSeedReplyFrameMachine.lean#L104)
· [Native execution](OnlineReachabilityPreservers/SteinerForestSeedReplyFrameMachine.lean#L337)
· [Output length](OnlineReachabilityPreservers/SteinerForestSeedReplyFrameMachine.lean#L365).

The copied vertex block starts at (B(2r+b)), where (B) is the
history count, (r) is the root rank and (b) records the direction.
The unary offset program frames two product terms, runs the existing
native scaled product, and returns that exact offset. At the original
history count, this is the base for all ancestor capacity addresses.
[Canonical offset](OnlineReachabilityPreservers/SteinerUnaryForestCopyRankOffsetMachine.lean#L23)
· [Native execution](OnlineReachabilityPreservers/SteinerUnaryForestCopyRankOffsetMachine.lean#L287)
· [Polynomial time](OnlineReachabilityPreservers/SteinerUnaryForestCopyRankOffsetMachine.lean#L318)
· [Quadratic output length](OnlineReachabilityPreservers/SteinerUnaryForestCopyRankOffsetMachine.lean#L329).

The native address scanner takes a copied block offset, a direction,
and the relative prefix ranks. Starting with rank zero, it adds the
offset and pairs each child with its preceding parent in the direction
required by the capacity table. The result is exactly the ordered
sequence of ancestor address fields. Both its runtime and output
length are quadratic in the supplied unary word.
[Canonical ancestor addresses](OnlineReachabilityPreservers/SteinerUnaryForestCopiedRankPairsMachine.lean#L23)
· [Address fields](OnlineReachabilityPreservers/SteinerUnaryForestCopiedRankPairsMachine.lean#L67)
· [Native execution](OnlineReachabilityPreservers/SteinerUnaryForestCopiedRankPairsMachine.lean#L584)
· [Polynomial time](OnlineReachabilityPreservers/SteinerUnaryForestCopiedRankPairsMachine.lean#L614)
· [Quadratic output length](OnlineReachabilityPreservers/SteinerUnaryForestCopiedRankPairsMachine.lean#L566).

The native join takes the address records and the successful seed
reply. In depth order, it appends each draw to its copied capacity
address, producing the exact ranked-history records. It preserves the
complete root word and later seed fields. A successful original batch
has exactly one nonroot reply per address. The join takes linear time
and its result fits within the input length.
[Exact original requests](OnlineReachabilityPreservers/SteinerUnaryForestRankedDrawJoinMachine.lean#L24)
· [Matching record counts](OnlineReachabilityPreservers/SteinerUnaryForestRankedDrawJoinMachine.lean#L41)
· [Native join](OnlineReachabilityPreservers/SteinerUnaryForestRankedDrawJoinMachine.lean#L516)
· [Output length](OnlineReachabilityPreservers/SteinerUnaryForestRankedDrawJoinMachine.lean#L505).

The native tier framer takes the proposal width, tier, original graph
and arrival trace, and the joined seed reply. It builds the gate
comparison and the ranked-history header, with initial parent code
one above the tier. The root word and ranked draws go to the worker
in its exact alphabet, and the later seed fields follow a separate
boundary. The framing takes linear time and has linear output length.
[Joined input](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierFrameMachine.lean#L56)
· [Exact worker frame](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierFrameMachine.lean#L62)
· [Native execution](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierFrameMachine.lean#L544)
· [Output bound](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierFrameMachine.lean#L529).

The assembled input now runs the native tier worker on the original
graph and ordered arrivals. The worker decides the root gate and
reads the capacities for every ranked draw. Its result carries the
verdict and the capacity code, followed by the retained seed fields.
For cells from the original decoder, Lean identifies the result with
the typed tier computation. The combined stage has polynomial
transition and output bounds at fixed height.
[Decoded sample correspondence](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierJoinedMachine.lean#L64)
· [Native execution](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierJoinedMachine.lean#L354)
· [Polynomial time](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierJoinedMachine.lean#L401)
· [Output frame](OnlineReachabilityPreservers/SteinerUnaryForestRankedTierJoinedMachine.lean#L327).

The copied address program takes the supplied history and vertex
counts, root, direction, and ordered labels. It computes the block
offset and each relative prefix rank, then feeds those live words into
the row and column scan. With the original history and vertex counts
and a canonical root and history, its records are exactly the copied
capacity addresses at all nonroot prefixes.
The transition and output bounds are polynomial at fixed height.
[Input format](OnlineReachabilityPreservers/SteinerUnaryForestCopiedAddressMachine.lean#L35)
· [Original copied addresses](OnlineReachabilityPreservers/SteinerUnaryForestCopiedAddressMachine.lean#L52)
· [Native execution](OnlineReachabilityPreservers/SteinerUnaryForestCopiedAddressMachine.lean#L443)
· [Polynomial time](OnlineReachabilityPreservers/SteinerUnaryForestCopiedAddressMachine.lean#L506)
· [Output bound](OnlineReachabilityPreservers/SteinerUnaryForestCopiedAddressMachine.lean#L519).

The address framer reads the graph dimension word and the original leg
coordinates. It keeps the proposal width and tier, then writes the
exact input for the copied address program. The same wire carries the
dimension program's output and the two operand frames, including their
distinct separators. The native framing is linear in its input and
adds at most the fixed height plus two symbols.
[Exact framed input](OnlineReachabilityPreservers/SteinerUnaryForestCopiedAddressFrameMachine.lean#L31)
· [Native execution](OnlineReachabilityPreservers/SteinerUnaryForestCopiedAddressFrameMachine.lean#L396)
· [Graph dimension handoff](OnlineReachabilityPreservers/SteinerUnaryForestCopiedAddressFrameMachine.lean#L416)
· [Output length](OnlineReachabilityPreservers/SteinerUnaryForestCopiedAddressFrameMachine.lean#L440).

The combined copied-address program starts with one original graph
and leg coordinates. It calculates the dimensions, assembles the
operands and runs the address scan. It returns the exact proposal width
and tier followed by the row and column of each copied capacity edge
on a canonical leg. Both execution time and output length are
polynomial in the input length at fixed height.
[Original input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCopiedAddressMachine.lean#L23)
· [Source addresses](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCopiedAddressMachine.lean#L43)
· [Native execution](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCopiedAddressMachine.lean#L480)
· [Polynomial time](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCopiedAddressMachine.lean#L537)
· [Output bound](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCopiedAddressMachine.lean#L552).

The combined seed reader and reply framer take the original graph, one
leg, and a finite fair tape. The live lookup output flows directly to
the framer on the same tape. For every canonical leg, the typed reply
has the exact original encoding, including both exhaustion cases and
the successful root and prefix words. The combined execution and
output length are polynomial at fixed height.
[Original input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalSeedReplyMachine.lean#L14)
· [Native execution from the original input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalSeedReplyMachine.lean#L188)
· [Reply correspondence](OnlineReachabilityPreservers/SteinerUnaryForestOriginalSeedReplyMachine.lean#L180)
· [Output bound](OnlineReachabilityPreservers/SteinerUnaryForestOriginalSeedReplyMachine.lean#L202).

The original ranked draw program uses two raw views of the same graph
and leg, with the fair tape supplied to the seed reader. A successful
decode supplies one draw for each copied capacity edge. The program
runs the address scan and joins the two streams in depth order, keeping
the width, tier, root word and later seed fields. Both exhaustion
replies bypass the address scan and keep the framed seed-reader response.
The execution and output bounds are polynomial at fixed height.
[Successful decoder correspondence](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedDrawMachine.lean#L40)
· [All original finite tapes](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedDrawMachine.lean#L60)
· [Native execution](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedDrawMachine.lean#L747)
· [Output bound](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedDrawMachine.lean#L761).

One complete native tier now runs from the graph-and-arrival trace and
the draw program's two graph-and-leg views with the finite fair tape. After a
successful decode, it converts the calculated width and supplied tier
to the worker format and feeds it the joined draws and original arrivals.
It returns the exact verdict, capacity code and later seed fields. Both
exhaustion responses pass through. The Lean statements cover every
canonical leg at fixed height with polynomial time and output bounds.
[Original input format](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedTierMachine.lean#L40)
· [Native execution](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedTierMachine.lean#L572)
· [Successful decoder correspondence](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedTierMachine.lean#L583)
· [Output bound](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRankedTierMachine.lean#L601).

The enumeration header now derives all four bounds from the original
graph. It keeps the history count, vertex count and proposal width,
and obtains the trial count by multiplying the vertex bit width by
the height-dependent factor. The empty vertex count uses width one
in the trial formula. The native header has polynomial time and
length bounds at fixed height.
[Enumeration counts](OnlineReachabilityPreservers/SteinerUnaryForestRoundingDimensionsMachine.lean#L21)
· [Native execution](OnlineReachabilityPreservers/SteinerUnaryForestRoundingDimensionsMachine.lean#L484)
· [Polynomial time](OnlineReachabilityPreservers/SteinerUnaryForestRoundingDimensionsMachine.lean#L509)
· [Output bound](OnlineReachabilityPreservers/SteinerUnaryForestRoundingDimensionsMachine.lean#L522).

A native rounding-leg decoder reads a trial, a tier, the vertex count,
the height, and one canonical copied-vertex rank. It recovers the
original root, orientation and ordered history in the coordinate field
used by the tier input. The Lean proof
identifies the output at every original copied vertex and bounds the
rearrangement cost by twice the unary input length.
[Original coordinates](OnlineReachabilityPreservers/SteinerUnaryForestRoundingLegMachine.lean#L47)
· [Native execution](OnlineReachabilityPreservers/SteinerUnaryForestRoundingLegMachine.lean#L404)
· [Execution on original copies](OnlineReachabilityPreservers/SteinerUnaryForestRoundingLegMachine.lean#L442)
· [Polynomial time](OnlineReachabilityPreservers/SteinerUnaryForestRoundingLegMachine.lean#L454)
· [Output bound](OnlineReachabilityPreservers/SteinerUnaryForestRoundingLegMachine.lean#L464).

The copied tree vertices occupy the initial interval of the forest’s
canonical network ranks. The Lean equivalence lists each copy once in
that order, and the decoder correspondence identifies its own root,
direction and history. A native ordinal machine emits the exact rows
for a supplied unary copy count within a quadratic transition bound.
[Copied rank interval](OnlineReachabilityPreservers/SteinerUnaryForestRoundingCopyEnumerationMachine.lean#L24)
· [Copy index](OnlineReachabilityPreservers/SteinerUnaryForestRoundingCopyEnumerationMachine.lean#L64)
· [Leg decoder correspondence](OnlineReachabilityPreservers/SteinerUnaryForestRoundingCopyEnumerationMachine.lean#L111)
· [Native enumeration](OnlineReachabilityPreservers/SteinerUnaryForestRoundingCopyEnumerationMachine.lean#L329)
· [Polynomial time](OnlineReachabilityPreservers/SteinerUnaryForestRoundingCopyEnumerationMachine.lean#L339)
· [Output size](OnlineReachabilityPreservers/SteinerUnaryForestRoundingCopyEnumerationMachine.lean#L350).

The original graph now drives the native copied-rank enumeration.
From the graph header the program multiplies the root and history
counts by the two directions, then emits the complete copied-rank
stream. The vertex count, tier count and trial count are retained in
its header. Both execution and output have polynomial bounds at
fixed height.
[Exact original graph frame](OnlineReachabilityPreservers/SteinerUnaryForestRoundingCopyFrameMachine.lean#L430)
· [Enumeration from the four counts](OnlineReachabilityPreservers/SteinerUnaryForestRoundingCopyFrameMachine.lean#L351)
· [Native execution from the graph](OnlineReachabilityPreservers/SteinerUnaryForestRoundingCopyFrameMachine.lean#L559)
· [Polynomial time](OnlineReachabilityPreservers/SteinerUnaryForestRoundingCopyFrameMachine.lean#L589)
· [Output size](OnlineReachabilityPreservers/SteinerUnaryForestRoundingCopyFrameMachine.lean#L604).

The early-round graph can be reconstructed by enumerating trial and
tier decisions at each nonempty copied history. Each accepted history
supplies its inward or outward parent edge. Zero-weight links
contribute no original arcs, so the expanded decisions give the exact
round graph. The same enumeration preserves all earlier purchases and
the permanent fallback when a prefix misses its last demand.
[Accepted original legs](OnlineReachabilityPreservers/SteinerEarlyLegEnumeration.lean#L81)
· [Exact round graph](OnlineReachabilityPreservers/SteinerEarlyLegEnumeration.lean#L123)
· [Exact prefix miss](OnlineReachabilityPreservers/SteinerEarlyLegEnumeration.lean#L130)
· [Retained purchases](OnlineReachabilityPreservers/SteinerEarlyLegEnumeration.lean#L151)
· [Early online graph](OnlineReachabilityPreservers/SteinerEarlyLegEnumeration.lean#L164).

A native row enumerator repeats an ordered list of framed rows at each
ordinal below a supplied unary bound. It prefixes the ordinal to each
row and keeps the row order within each group. The same component can
add a tier field and then a trial field to the copied ranks. Its time and
output size are bounded by cubic polynomials in the input length.
[Exact row product](OnlineReachabilityPreservers/SteinerUnaryRoundingPrefixRowsMachine.lean#L34)
· [Output row count](OnlineReachabilityPreservers/SteinerUnaryRoundingPrefixRowsMachine.lean#L38)
· [Native execution](OnlineReachabilityPreservers/SteinerUnaryRoundingPrefixRowsMachine.lean#L432)
· [Polynomial time](OnlineReachabilityPreservers/SteinerUnaryRoundingPrefixRowsMachine.lean#L467)
· [Output size](OnlineReachabilityPreservers/SteinerUnaryRoundingPrefixRowsMachine.lean#L510).

The copied-rank frame now feeds both native prefix products. The first
adds the tier to each copied rank and the second adds the trial. The
result carries the vertex count followed by the complete ordered job
list. Each bounded record decodes to its own original leg coordinates.
Lean checks the native run from the graph-derived frame and gives
polynomial time and output bounds.
[Exact job bounds](OnlineReachabilityPreservers/SteinerUnaryForestRoundingJobsMachine.lean#L23)
· [Exact job count](OnlineReachabilityPreservers/SteinerUnaryForestRoundingJobsMachine.lean#L66)
· [Original leg coordinates](OnlineReachabilityPreservers/SteinerUnaryForestRoundingJobsMachine.lean#L33)
· [Native execution](OnlineReachabilityPreservers/SteinerUnaryForestRoundingJobsMachine.lean#L469)
· [Graph-frame interface](OnlineReachabilityPreservers/SteinerUnaryForestRoundingJobsMachine.lean#L515)
· [Polynomial time](OnlineReachabilityPreservers/SteinerUnaryForestRoundingJobsMachine.lean#L527)
· [Output size](OnlineReachabilityPreservers/SteinerUnaryForestRoundingJobsMachine.lean#L543).

A single native program now generates the full job list directly from
the original graph at fixed height. It derives the copied-rank frame
and feeds both native products. Lean identifies every job with its
original trial, tier and copied vertex. Applying the original decision
to these jobs and expanding the accepted legs gives exactly the
original round’s expanded edge set.
[Coverage of original jobs](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundingJobsMachine.lean#L22)
· [Exact accepted legs](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundingJobsMachine.lean#L56)
· [Exact expanded round graph](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundingJobsMachine.lean#L83)
· [Native scheduling from the graph](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundingJobsMachine.lean#L218)
· [Polynomial time](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundingJobsMachine.lean#L247)
· [Output size](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundingJobsMachine.lean#L262).

The native job decoder pops one scheduled record and returns its exact
leg coordinates. The original vertex count and every later record
pass through intact for the next iteration. An empty schedule gives a
finished marker. The Lean run identifies the original coordinates at
every scheduled graph job and gives polynomial time and output bounds
at each fixed height.
[Exact original graph schedule tag](OnlineReachabilityPreservers/SteinerUnaryForestRoundingJobLegMachine.lean#L38)
· [Native execution](OnlineReachabilityPreservers/SteinerUnaryForestRoundingJobLegMachine.lean#L535)
· [Native original job correspondence](OnlineReachabilityPreservers/SteinerUnaryForestRoundingJobLegMachine.lean#L569)
· [Polynomial time](OnlineReachabilityPreservers/SteinerUnaryForestRoundingJobLegMachine.lean#L585)
· [Output size](OnlineReachabilityPreservers/SteinerUnaryForestRoundingJobLegMachine.lean#L595).

The tier packet assembler takes one decoded coordinate word. It emits
both differently tagged copies that the tier worker expects, between
fixed words from the original graph, arrivals and fair tape. Lean checks
that the output matches the original worker input exactly. Both the
transition count and output size have linear bounds.
[Exact original worker input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalTierPacketMachine.lean#L54)
· [Native packet assembly](OnlineReachabilityPreservers/SteinerUnaryForestOriginalTierPacketMachine.lean#L246)
· [Native original packet correspondence](OnlineReachabilityPreservers/SteinerUnaryForestOriginalTierPacketMachine.lean#L314)
· [Polynomial time](OnlineReachabilityPreservers/SteinerUnaryForestOriginalTierPacketMachine.lean#L328)
· [Output size](OnlineReachabilityPreservers/SteinerUnaryForestOriginalTierPacketMachine.lean#L338).

One native tier run now starts with the prepared original graph,
arrival and fair-tape words and one copy of the coordinate word. The
assembler passes its live output directly to the tier worker. The
result is the original verdict, capacity code and following seed
fields, or the exact exhaustion response. The fixed-height transition
and output bounds cover every finite tape at each canonical leg.
[Input encoding](OnlineReachabilityPreservers/SteinerUnaryForestOriginalTierFromPacketMachine.lean#L13)
· [Native original tier](OnlineReachabilityPreservers/SteinerUnaryForestOriginalTierFromPacketMachine.lean#L202)
· [Exact successful decode](OnlineReachabilityPreservers/SteinerUnaryForestOriginalTierFromPacketMachine.lean#L213)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalTierFromPacketMachine.lean#L155)
· [Output size](OnlineReachabilityPreservers/SteinerUnaryForestOriginalTierFromPacketMachine.lean#L231).

The next-job reply can now supply the tier input while keeping the
decoded coordinates available for expansion. The native framer combines
that reply with the original graph, arrival and fair-tape words. It
returns the exact worker packet followed by the unchanged job reply,
including every remaining scheduled record. An empty schedule returns
the finished marker. Both bounds are linear in the framed input length.
[Exact job-decoder reply](OnlineReachabilityPreservers/SteinerUnaryForestScheduledTierFrameMachine.lean#L68)
· [Exact original worker packet](OnlineReachabilityPreservers/SteinerUnaryForestScheduledTierFrameMachine.lean#L83)
· [Native schedule-to-packet framing](OnlineReachabilityPreservers/SteinerUnaryForestScheduledTierFrameMachine.lean#L448)
· [Polynomial time](OnlineReachabilityPreservers/SteinerUnaryForestScheduledTierFrameMachine.lean#L467)
· [Output size](OnlineReachabilityPreservers/SteinerUnaryForestScheduledTierFrameMachine.lean#L477).

The decoded job and prepared original context now drive one native tier
run. The pending job reply stays on a separate tape during the worker
call. Afterward the machine returns the exact tier result followed by
that unchanged reply, including the leg and all later jobs. A finished
stream returns its marker immediately after framing. The proof gives
fixed-height polynomial time and size bounds.
[Input encoding](OnlineReachabilityPreservers/SteinerUnaryForestScheduledTierRunMachine.lean#L22)
· [Native scheduled tier](OnlineReachabilityPreservers/SteinerUnaryForestScheduledTierRunMachine.lean#L392)
· [Finished stream](OnlineReachabilityPreservers/SteinerUnaryForestScheduledTierRunMachine.lean#L373)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestScheduledTierRunMachine.lean#L344)
· [Output size](OnlineReachabilityPreservers/SteinerUnaryForestScheduledTierRunMachine.lean#L439).

The native tier step now starts from the raw job stream. The decoder
receives the scheduler's original words while the machine holds the
graph, arrivals and fair tape on a separate stack. It restores those
fields before calling the tier worker, which returns the tier result
and the untouched later jobs. The empty stream returns the finished
marker. The run and output have fixed-height polynomial bounds.
[Input encoding](OnlineReachabilityPreservers/SteinerUnaryForestRawScheduledTierMachine.lean#L38)
· [Exact scheduler words](OnlineReachabilityPreservers/SteinerUnaryForestRawScheduledTierMachine.lean#L44)
· [Native raw-stream tier](OnlineReachabilityPreservers/SteinerUnaryForestRawScheduledTierMachine.lean#L357)
· [Finished stream](OnlineReachabilityPreservers/SteinerUnaryForestRawScheduledTierMachine.lean#L350)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestRawScheduledTierMachine.lean#L298)
· [Output size](OnlineReachabilityPreservers/SteinerUnaryForestRawScheduledTierMachine.lean#L371).

The leading symbol of the native tier result now has a proved
interpretation. A successful complete seed decode gives the strict
root test together with the original history test. Combining that
verdict with a nonempty history yields exactly the original job's
selected forest arc. The sampling and decoding exhaustion replies
have distinct tags.
[Read the verdict](OnlineReachabilityPreservers/SteinerForestScheduledTierDecision.lean#L31)
· [Sampling exhaustion](OnlineReachabilityPreservers/SteinerForestScheduledTierDecision.lean#L90)
· [Decoding exhaustion](OnlineReachabilityPreservers/SteinerForestScheduledTierDecision.lean#L109)
· [Exact decoded verdict](OnlineReachabilityPreservers/SteinerForestScheduledTierDecision.lean#L130)
· [Original job decision](OnlineReachabilityPreservers/SteinerForestScheduledTierDecision.lean#L176).

The native choice machine starts at the raw job stream and applies this
rule to the actual tier result. It reads a history record boundary,
which is present even when the label is zero. It returns the checked
decision with the exact decoded leg and remaining job stream. A finished
stream and the two forms of exhaustion each have a dedicated marker.
[Native choice](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobChoiceMachine.lean#L383)
· [Exact original decision after decoding](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobChoiceMachine.lean#L451)
· [Finished stream](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobChoiceMachine.lean#L366)
· [Sampling exhaustion](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobChoiceMachine.lean#L488)
· [Decoding exhaustion](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobChoiceMachine.lean#L499)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobChoiceMachine.lean#L362)
· [Output size](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobChoiceMachine.lean#L511).

The decoded history determines the original graph endpoints of the
purchased leg. The parent uses the root when the history has one label.
The inward and outward copies give opposite directed orders. The
graph's canonical arc order makes the native shortest-path routine
choose exactly the route used by the original forest expansion, even
when multiple shortest routes exist.
[Exact endpoints at an original job](OnlineReachabilityPreservers/SteinerForestScheduledLegEndpoints.lean#L27)
· [Canonical shortest route](OnlineReachabilityPreservers/SteinerForestScheduledLegEndpoints.lean#L171)
· [Native canonical route](OnlineReachabilityPreservers/SteinerForestScheduledLegEndpoints.lean#L190)
· [Exact expanded edges](OnlineReachabilityPreservers/SteinerForestScheduledLegEndpoints.lean#L200).

For a selected job the native endpoint parser reads the original root,
side and history records. It takes the last two labels, using the root
as parent for a single-label history. It emits the shortest-path worker's
target and source fields and preserves the exact remaining job stream.
The proof bounds the parser by four times the input length plus fifteen
transitions.
[Exact selected reply](OnlineReachabilityPreservers/SteinerUnaryForestScheduledLegEndpointsMachine.lean#L50)
· [Shortest-path fields](OnlineReachabilityPreservers/SteinerUnaryForestScheduledLegEndpointsMachine.lean#L67)
· [Native endpoint parser](OnlineReachabilityPreservers/SteinerUnaryForestScheduledLegEndpointsMachine.lean#L538)
· [Original selected job](OnlineReachabilityPreservers/SteinerUnaryForestScheduledLegEndpointsMachine.lean#L567).

A selected job now runs the shortest-path machine using the prepared
canonical graph. The endpoint parser supplies the two keys directly.
The original continuation stays on a passive tape during the route
calculation and follows the exact path on output. The proof uses the
original route order and gives a uniform polynomial clock.
[Canonical graph word](OnlineReachabilityPreservers/SteinerUnaryForestScheduledLegPathMachine.lean#L33)
· [Native selected-leg path](OnlineReachabilityPreservers/SteinerUnaryForestScheduledLegPathMachine.lean#L374)
· [Exact original endpoints at the native call](OnlineReachabilityPreservers/SteinerUnaryForestScheduledLegPathMachine.lean#L441)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestScheduledLegPathMachine.lean#L361).

The canonical graph machine now retains the complete vertex header
while ordering the original arc rows and removing duplicates. The
result is the shortest-path worker’s full graph word, including
isolated vertices. The proof gives a uniform polynomial clock and a
cubic output-size bound.
[Canonical graph word](OnlineReachabilityPreservers/SteinerUnaryCanonicalGraphWordMachine.lean#L21)
· [Native normalization with vertex header](OnlineReachabilityPreservers/SteinerUnaryCanonicalGraphWordMachine.lean#L200)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryCanonicalGraphWordMachine.lean#L196)
· [Output size](OnlineReachabilityPreservers/SteinerUnaryCanonicalGraphWordMachine.lean#L239).

The selected leg can now expand from the original graph rows. The
machine normalizes those rows, places the exact canonical graph word
before the selected reply, and runs the original shortest-path rule.
The result contains the exact path and the preserved later job stream.
[Original input](OnlineReachabilityPreservers/SteinerUnaryForestRawScheduledLegPathMachine.lean#L32)
· [Exact graph field](OnlineReachabilityPreservers/SteinerUnaryForestRawScheduledLegPathMachine.lean#L37)
· [Native raw-graph expansion](OnlineReachabilityPreservers/SteinerUnaryForestRawScheduledLegPathMachine.lean#L281)
· [Actual selected job reply](OnlineReachabilityPreservers/SteinerUnaryForestRawScheduledLegPathMachine.lean#L330)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestRawScheduledLegPathMachine.lean#L268).

The scheduled job dispatcher expands a selected history into its exact
original shortest path. Rejection and either kind of seed exhaustion
leave all later job bytes intact, with a distinct outcome marker for
each. An empty schedule ends with its own marker. The dispatch time and
output length have polynomial bounds.
[Original reply and graph input](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobDispatchMachine.lean#L40)
· [Tagged job result](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobDispatchMachine.lean#L51)
· [Exact original dispatch](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobDispatchMachine.lean#L466)
· [Finished schedule](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobDispatchMachine.lean#L403)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobDispatchMachine.lean#L330)
· [Output length](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobDispatchMachine.lean#L519).

One native job now runs directly from the original graph and arrival
frames, the finite fair tape, and the raw schedule. A linear scan
recovers the original graph word from the job input and restores that
input for the chooser. The dispatcher then uses the same graph. The
proof covers every finite tape, with exact source decisions on complete
decodes and separate markers for both exhaustion cases.
[Original job input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalScheduledJobMachine.lean#L38)
· [Exact original graph projection](OnlineReachabilityPreservers/SteinerUnaryForestOriginalScheduledJobMachine.lean#L68)
· [Source outcome on a finite tape](OnlineReachabilityPreservers/SteinerUnaryForestOriginalScheduledJobMachine.lean#L483)
· [Exact native job for every finite tape](OnlineReachabilityPreservers/SteinerUnaryForestOriginalScheduledJobMachine.lean#L552)
· [Exact finished schedule](OnlineReachabilityPreservers/SteinerUnaryForestOriginalScheduledJobMachine.lean#L451)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalScheduledJobMachine.lean#L393)
· [Output length](OnlineReachabilityPreservers/SteinerUnaryForestOriginalScheduledJobMachine.lean#L607).

A linear native scan appends the exact route rows from one job to the
earlier purchases. It keeps the decision or exhaustion marker and the
original later jobs. Lean also checks that the union of the collected
rows over the source schedule equals the graph from the original
rounding step.
[Exact source round graph](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobRouteRowsMachine.lean#L34)
· [Accumulator input and job reply](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobRouteRowsMachine.lean#L74)
· [Native collection of the original job](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobRouteRowsMachine.lean#L402)
· [Exact collected rows on a complete decode](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobRouteRowsMachine.lean#L424)
· [Completion with earlier purchases](OnlineReachabilityPreservers/SteinerUnaryForestScheduledJobRouteRowsMachine.lean#L345).

The native loop processes the supplied original schedule with the same
graph, chronological arrivals, and finite seed tape for every job.
It preserves the order of the accumulated arcs. A shortage stops the
loop with the exact marker, earlier purchases, and later job stream.
On a complete decode it returns the original round's route rows, with a
fixed-height polynomial clock and output bound.
[Exact context and raw schedule](OnlineReachabilityPreservers/SteinerUnaryForestOriginalScheduledRoundMachine.lean#L22)
· [Finite-tape round result](OnlineReachabilityPreservers/SteinerUnaryForestOriginalScheduledRoundMachine.lean#L71)
· [Exact native full original schedule](OnlineReachabilityPreservers/SteinerUnaryForestOriginalScheduledRoundMachine.lean#L870)
· [Native round on a complete decode](OnlineReachabilityPreservers/SteinerUnaryForestOriginalScheduledRoundMachine.lean#L891)
· [Fixed-height polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalScheduledRoundMachine.lean#L629)
· [Polynomial output length](OnlineReachabilityPreservers/SteinerUnaryForestOriginalScheduledRoundMachine.lean#L915).

The encoded context of the original graph, chronological arrivals, and
finite seed tape now suffices for one native round. The machine reads the graph
from that context, generates every original job, and joins their exact
schedule with the restored context. It runs the whole round with
polynomial time and output bounds at fixed height.
[Original graph in the fixed context](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundFromContextMachine.lean#L330)
· [Exact graph-generated schedule handoff](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundFromContextMachine.lean#L11)
· [Native round on every finite tape](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundFromContextMachine.lean#L471)
· [Exact native route rows on a complete decode](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundFromContextMachine.lean#L481)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundFromContextMachine.lean#L165)
· [Output length](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundFromContextMachine.lean#L501).

The round normalizer reads the original vertex count and a live rounding
reply. On completion it sorts and deduplicates the purchased rows, keeping
the original vertex header. For a completely decoded full original schedule,
this is exactly the paper's expanded round graph. Either seed shortage
preserves its exact reply.
[Original count and live round reply](OnlineReachabilityPreservers/SteinerUnaryForestNormalizeRoundMachine.lean#L34)
· [Exact expanded source graph](OnlineReachabilityPreservers/SteinerUnaryForestNormalizeRoundMachine.lean#L45)
· [Native completed-round normalization](OnlineReachabilityPreservers/SteinerUnaryForestNormalizeRoundMachine.lean#L323)
· [Exact shortage passthrough](OnlineReachabilityPreservers/SteinerUnaryForestNormalizeRoundMachine.lean#L376)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestNormalizeRoundMachine.lean#L145)
· [Polynomial output bound](OnlineReachabilityPreservers/SteinerUnaryForestNormalizeRoundMachine.lean#L408).

The native early rounding step copies the original vertex count directly
from the encoded graph, restores the original context, and generates its
schedule. A complete decode returns precisely the expanded rounding graph
in canonical order. Insufficient sampling and decoding retain their exact
status and later-job words. The proofs give polynomial bounds in the
original context length at fixed height.
[Canonical round graph word](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCanonicalRoundMachine.lean#L40)
· [Native machine from the original context](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCanonicalRoundMachine.lean#L153)
· [Exact early graph after complete decoding](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCanonicalRoundMachine.lean#L455)
· [All finite tapes and both shortages](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCanonicalRoundMachine.lean#L496)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCanonicalRoundMachine.lean#L170)
· [Output length](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCanonicalRoundMachine.lean#L552).

The current-round service check reads the supplied last demand and the
canonical round reply. It tests reachability in the just-rounded graph and preserves
that graph while returning a Boolean marker. A diagonal demand has a
successful empty walk. For the last demand of a fully decoded prefix,
a false marker is exactly the paper's condition for fallback. A short
reply passes through unchanged.
[Last demand and exact round reply](OnlineReachabilityPreservers/SteinerUnaryForestCanonicalRoundServiceMachine.lean#L35)
· [Exact current-round miss](OnlineReachabilityPreservers/SteinerUnaryForestCanonicalRoundServiceMachine.lean#L48)
· [Service on a completed graph](OnlineReachabilityPreservers/SteinerUnaryForestCanonicalRoundServiceMachine.lean#L376)
· [Exact shortage passthrough](OnlineReachabilityPreservers/SteinerUnaryForestCanonicalRoundServiceMachine.lean#L437)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestCanonicalRoundServiceMachine.lean#L184)
· [Expanded original rounding graph](OnlineReachabilityPreservers/SteinerUnaryForestCanonicalRoundServiceMachine.lean#L464).

A reverse scan recovers the last demand from the original chronological
arrivals inside the round context. The machine returns the exact
target and source keys used by the service check and preserves the full
input context. An empty arrival list produces an empty key field.
[Original chronological input tags](OnlineReachabilityPreservers/SteinerUnaryForestOriginalLastDemandMachine.lean#L26)
· [Exact newest demand frame](OnlineReachabilityPreservers/SteinerUnaryForestOriginalLastDemandMachine.lean#L112)
· [Matches the service check’s key order](OnlineReachabilityPreservers/SteinerUnaryForestOriginalLastDemandMachine.lean#L118)
· [Native extraction from the original context](OnlineReachabilityPreservers/SteinerUnaryForestOriginalLastDemandMachine.lean#L504)
· [Linear clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalLastDemandMachine.lean#L215)
· [Output length](OnlineReachabilityPreservers/SteinerUnaryForestOriginalLastDemandMachine.lean#L544).

The native prefix worker reads the last request from the original
round context, runs the rounding step, and tests service on its graph.
A complete decode gives the paper's expanded rounding graph for this
prefix and its exact service flag. Either short reply is preserved.
An empty arrival list stops before sampling or service.
[Native service from the original context](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundServiceMachine.lean#L138)
· [Exact graph and flag after complete decoding](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundServiceMachine.lean#L407)
· [Exact shortage reply](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundServiceMachine.lean#L423)
· [Stop on empty arrivals](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundServiceMachine.lean#L436)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundServiceMachine.lean#L155)
· [Output length](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundServiceMachine.lean#L479).

The chronological early-phase recurrence keeps the previously purchased
graph and the persistent fallback flag. A successful round adds its
expanded edges. The first missed demand buys the original graph, and
all later steps keep that graph. The replay agrees with the original
early algorithm at every prefix, including the empty one.
[Exact first-miss recurrence](OnlineReachabilityPreservers/SteinerEarlyPersistentRound.lean#L17)
· [Exact metric purchase update](OnlineReachabilityPreservers/SteinerEarlyPersistentRound.lean#L31)
· [One persistent update](OnlineReachabilityPreservers/SteinerEarlyPersistentRound.lean#L57)
· [Resume a saved prefix](OnlineReachabilityPreservers/SteinerEarlyPersistentRound.lean#L92)
· [Replay from the empty graph](OnlineReachabilityPreservers/SteinerEarlyPersistentRound.lean#L108).

The native graph union keeps the shared original vertex header and
combines the two complete arc words. The result is the canonical
set union of the previous purchases and the current rounding graph.
Its length is bounded by the original vertex count alone.
[Two complete graph words](OnlineReachabilityPreservers/SteinerUnaryForestRoundGraphUnionMachine.lean#L22)
· [Exact native graph union](OnlineReachabilityPreservers/SteinerUnaryForestRoundGraphUnionMachine.lean#L310)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestRoundGraphUnionMachine.lean#L143)
· [Size bound in the original vertex count](OnlineReachabilityPreservers/SteinerUnaryForestRoundGraphUnionMachine.lean#L40).

Starting from an active early state, the native update uses the current
round's service flag. Service adds the canonical union to the purchases.
A miss installs the original graph and sets the fallback flag. Both
shortage replies pass through with their exact status and remaining
job word. Completed states have a uniform size bound in the original
vertex count.
[Original graph, prior purchases, and service reply](OnlineReachabilityPreservers/SteinerUnaryForestRoundAdvanceMachine.lean#L18)
· [The active branch of the original recurrence](OnlineReachabilityPreservers/SteinerUnaryForestRoundAdvanceMachine.lean#L33)
· [Exact native state update](OnlineReachabilityPreservers/SteinerUnaryForestRoundAdvanceMachine.lean#L501)
· [Exact shortage passthrough](OnlineReachabilityPreservers/SteinerUnaryForestRoundAdvanceMachine.lean#L478)
· [Uniform completed-state length](OnlineReachabilityPreservers/SteinerUnaryForestRoundAdvanceMachine.lean#L48)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestRoundAdvanceMachine.lean#L158).

The native context update inserts the next demand into the original
chronological field. The graph, fair tape, and the other encoded fields
stay in their original order. The result is exactly the context of the
new prefix, and it grows by only the serialized demand length.
[Original endpoint fields](OnlineReachabilityPreservers/SteinerUnaryForestOriginalLastDemandMachine.lean#L554)
· [Fixed continuation after the chronological field](OnlineReachabilityPreservers/SteinerUnaryForestOriginalLastDemandMachine.lean#L573)
· [New demand and the prior context](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundAppendMachine.lean#L14)
· [Exact native next-prefix context](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundAppendMachine.lean#L187)
· [Exact context growth](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundAppendMachine.lean#L222)
· [Linear clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoundAppendMachine.lean#L87).

One native active step inserts the next original arrival, rounds and
tests the updated prefix, and advances the purchased graph. The
result carries the exact updated context for reuse on another arrival.
A complete decode agrees with the early recurrence. Either shortage
returns the same updated context and the exact shortage reply.
[Original active-state input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalChronologicalStepMachine.lean#L20)
· [Native chronological step](OnlineReachabilityPreservers/SteinerUnaryForestOriginalChronologicalStepMachine.lean#L165)
· [Exact next prefix after complete decoding](OnlineReachabilityPreservers/SteinerUnaryForestOriginalChronologicalStepMachine.lean#L482)
· [Exact context and either shortage reply](OnlineReachabilityPreservers/SteinerUnaryForestOriginalChronologicalStepMachine.lean#L515)
· [Completed context and state size](OnlineReachabilityPreservers/SteinerUnaryForestOriginalChronologicalStepMachine.lean#L536)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalChronologicalStepMachine.lean#L182).

An actual arrival supplies an original vertex and therefore a scheduled
rounding job. The round's first symbol distinguishes a tape shorter
than the budget from an unsuccessful decode with the full budget. The
same native chronological step has an exact specification for every
finite tape.
[Sampling shortage marker](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCanonicalRoundMachine.lean#L574)
· [Decoding shortage marker](OnlineReachabilityPreservers/SteinerUnaryForestOriginalCanonicalRoundMachine.lean#L588)
· [Exact step reply](OnlineReachabilityPreservers/SteinerUnaryForestOriginalChronologicalStepMachine.lean#L551)
· [Native run on every finite tape](OnlineReachabilityPreservers/SteinerUnaryForestOriginalChronologicalStepMachine.lean#L562).

The native endpoint comparison reads one original demand and returns
whether its endpoints differ. Every symbol after that demand is
preserved. The comparison can identify the first non-self demand for
the exhausted-tape fallback.
[Exact arrival size](OnlineReachabilityPreservers/SteinerUnaryForestOriginalLastDemandMachine.lean#L626)
· [Non-self flag](OnlineReachabilityPreservers/SteinerUnaryForestOriginalLastDemandMachine.lean#L633)
· [Native endpoint comparison](OnlineReachabilityPreservers/SteinerUnaryForestOriginalLastDemandMachine.lean#L662)
· [Linear clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalLastDemandMachine.lean#L816)
· [Exact flag and preserved suffix](OnlineReachabilityPreservers/SteinerUnaryForestOriginalLastDemandMachine.lean#L819).

The native fallback replay emits one canonical graph for each remaining
arrival. After seed exhaustion it buys the original graph at the first
non-self demand. After a permanent miss it emits that graph for every
later arrival. The empty graph always has the original vertex count.
[Exhausted-tape source trace](OnlineReachabilityPreservers/SteinerUnaryForestOriginalFallbackReplayMachine.lean#L31)
· [Permanent miss trace](OnlineReachabilityPreservers/SteinerUnaryForestOriginalFallbackReplayMachine.lean#L38)
· [Original fallback input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalFallbackReplayMachine.lean#L52)
· [Native replay machine](OnlineReachabilityPreservers/SteinerUnaryForestOriginalFallbackReplayMachine.lean#L180)
· [Quadratic clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalFallbackReplayMachine.lean#L582)
· [Exact native replay](OnlineReachabilityPreservers/SteinerUnaryForestOriginalFallbackReplayMachine.lean#L587).

The native arrival frame reads the next two original endpoint fields
and inserts an outer boundary after them. It copies only the current
demand and leaves the later stream intact. Its time bound depends on
the length of this demand alone.
[Native arrival frame](OnlineReachabilityPreservers/SteinerUnaryForestOriginalLastDemandMachine.lean#L897)
· [Exact word, suffix and transition bound](OnlineReachabilityPreservers/SteinerUnaryForestOriginalLastDemandMachine.lean#L969).

One native replay step reads the first demand from the pending stream
and supplies it to the chronological round with the saved purchases
and revealed context. The reply includes that demand, the untouched
pending stream, and the updated context followed by the exact state or
shortage response. The extra transport takes linear time.
[Replay step input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayStepMachine.lean#L20)
· [Exact framed reply](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayStepMachine.lean#L27)
· [Native replay step](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayStepMachine.lean#L147)
· [Fixed-height clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayStepMachine.lean#L161)
· [Native run on every finite tape](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayStepMachine.lean#L424)
· [Pending stream boundary](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayStepMachine.lean#L482).

With a decoded sample, the active replay ends at the first permanent
miss or the end of the arrival stream. It leaves exactly the demands
that have yet to arrive. Appending the original graph for each of
these remaining demands after a miss recovers the original early
purchase trace at every prefix.
[Active replay until a miss](OnlineReachabilityPreservers/SteinerEarlyRoundStop.lean#L16)
· [Exact pending suffix](OnlineReachabilityPreservers/SteinerEarlyRoundStop.lean#L27)
· [Exhausted arrival stream](OnlineReachabilityPreservers/SteinerEarlyRoundStop.lean#L42)
· [State on the first miss](OnlineReachabilityPreservers/SteinerEarlyRoundStop.lean#L65)
· [Exact original prefix trace](OnlineReachabilityPreservers/SteinerEarlyRoundStop.lean#L101).

On a decided response the native replay returns the new purchase
graph. An active response also builds the frame for the next
round. A permanent miss leaves the later stream ready for fallback.
Both shortages leave the current demand at the front of the untreated
stream. Each branch has a linear clock in the response frame.
[Active response frame](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayFeedbackMachine.lean#L29)
· [Permanent miss response](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayFeedbackMachine.lean#L35)
· [Untreated stream after exhaustion](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayFeedbackMachine.lean#L40)
· [Native response machine](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayFeedbackMachine.lean#L151)
· [Linear clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayFeedbackMachine.lean#L475)
· [Actual response after complete decode](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayFeedbackMachine.lean#L569)
· [Actual response after either shortage](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayFeedbackMachine.lean#L617).

The native active replay emits each early purchase in order. It stops
at the first permanent miss, either seed shortage, or the end of the
pending stream. The stopping reason and exact untreated demand suffix
are part of the reply. Each active update moves the next demand from
the pending stream into the saved context, so their combined encoded
length stays fixed. This gives a polynomial clock at fixed height.
[Active replay input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalActiveReplayMachine.lean#L22)
· [Trace, stopping reason, and untouched requests](OnlineReachabilityPreservers/SteinerUnaryForestOriginalActiveReplayMachine.lean#L30)
· [Native chronological loop](OnlineReachabilityPreservers/SteinerUnaryForestOriginalActiveReplayMachine.lean#L172)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalActiveReplayMachine.lean#L524)
· [Exact active trace after decoding](OnlineReachabilityPreservers/SteinerUnaryForestOriginalActiveReplayMachine.lean#L779)
· [Exact untreated stream after exhaustion](OnlineReachabilityPreservers/SteinerUnaryForestOriginalActiveReplayMachine.lean#L840)
· [Run on every finite tape](OnlineReachabilityPreservers/SteinerUnaryForestOriginalActiveReplayMachine.lean#L877).

The completion machine reads the stopped replay's purchases in order.
At the end of the stream it returns those same purchases. After a
permanent miss it appends the original graph for every later demand.
After either shortage it appends empty graphs before the first non-self
demand and the original graph from that demand onward. Both stages use
the same graph encoding.
[Input with the original and empty graphs](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyCompletionMachine.lean#L18)
· [Shared trace encoding](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyCompletionMachine.lean#L29)
· [Native completion machine](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyCompletionMachine.lean#L123)
· [Clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyCompletionMachine.lean#L441)
· [End-of-stream reply](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyCompletionMachine.lean#L445)
· [Exact appended fallback purchases](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyCompletionMachine.lean#L476).

The combined native early replay runs both stages on the prepared input
and emits one canonical purchase graph for every new prefix. The same
fixed tape supplies all decisions. The proof covers complete decoding,
both kinds of exhaustion, and the empty pending stream. Adding the
initial empty graph to the emitted trace recovers the source trace at
every prefix under the early-round recurrence or the bounded-bit fallback.
[Prepared input and fixed tape](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyReplayMachine.lean#L18)
· [Native early replay](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyReplayMachine.lean#L121)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyReplayMachine.lean#L268)
· [Native decoded trace](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyReplayMachine.lean#L348)
· [Exact native replay on every finite tape](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyReplayMachine.lean#L399)
· [Source equality after decoding](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyReplayMachine.lean#L418)
· [Source equality after exhaustion](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyReplayMachine.lean#L431).

The native graph setup uses one raw original graph. It sorts and deduplicates
the arc rows, keeps the original vertex count including isolated vertices,
and builds the original and empty graph fields in the order the early
replay needs. The supplied context and arrival bytes carry through intact.
[Raw input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayGraphSetupMachine.lean#L46)
· [Required graph fields](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayGraphSetupMachine.lean#L51)
· [Native preparation](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayGraphSetupMachine.lean#L200)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayGraphSetupMachine.lean#L480)
· [Preservation of the supplied suffix](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayGraphSetupMachine.lean#L490)
· [Exact input to the full early replay](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayGraphSetupMachine.lean#L544).

The native context setup reads the raw graph and finite tape once. It builds
the fixed price, address, and seed fields with no previous arrivals. It
restores the original graph bytes and leaves incoming demand words unread.
Its output is the exact framed input expected by the graph setup, with
a linear size bound and a linear transition bound at fixed height.
[Original input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayContextSetupMachine.lean#L125)
· [Prepared context](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayContextSetupMachine.lean#L131)
· [Native context scan](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayContextSetupMachine.lean#L217)
· [Linear clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayContextSetupMachine.lean#L505)
· [Exact native output](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayContextSetupMachine.lean#L508)
· [Prepared input size bound](OnlineReachabilityPreservers/SteinerUnaryForestOriginalReplayContextSetupMachine.lean#L557).

The original-input early machine runs both startup stages and then the
full early replay. Its input is the original graph, finite fair tape,
and supplied early arrivals. Starting with empty purchases and no
previous arrivals, it emits exactly one purchase graph per arrival
under the early recurrence or its finite-tape fallback. The proof
composes the clocks using bounds on both intermediate words.
[Native original-input early replay](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyInputMachine.lean#L83)
· [Composite polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyInputMachine.lean#L165)
· [Exact early trace](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyInputMachine.lean#L222).

The native demand test first compares the original endpoints. For a
non-self pair, it tests directed membership in the revealed demand
history. The result flags precisely a first non-self occurrence and
preserves the original input word. The transition bound depends only on
the candidate and history fields, with the suffix carried through untouched.
[Input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalDemandFreshMachine.lean#L19)
· [First-occurrence trace](OnlineReachabilityPreservers/SteinerUnaryForestOriginalDemandFreshMachine.lean#L34)
· [Native test](OnlineReachabilityPreservers/SteinerUnaryForestOriginalDemandFreshMachine.lean#L236)
· [Linear clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalDemandFreshMachine.lean#L423)
· [Exact flag and preserved input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalDemandFreshMachine.lean#L426).

One native phase transition reads the first-occurrence flag and the
remaining early count. It skips repeated and self requests, consumes
one slot for each new early request, and sends new requests after the
cutoff to the late phase. The proof matches the update of the first
occurrence trace and its exact chronological early and late lists.
[Phase update](OnlineReachabilityPreservers/SteinerUnaryForestOriginalDemandPhaseMachine.lean#L15)
· [Agreement with the exact cutoff](OnlineReachabilityPreservers/SteinerUnaryForestOriginalDemandPhaseMachine.lean#L23)
· [Native transition](OnlineReachabilityPreservers/SteinerUnaryForestOriginalDemandPhaseMachine.lean#L108)
· [Exact output and time](OnlineReachabilityPreservers/SteinerUnaryForestOriginalDemandPhaseMachine.lean#L120).

The native early cutoff machine computes the square of the original
vertex count and its sixth power. It uses the square to cap the
bounded fifth-root search on the sixth power, then adds one tally.
This is the formalization’s integer cutoff for Section 5, including zero vertices.
The polynomial clock uses the exact lengths of the three worker inputs.
[Unary vertex count](OnlineReachabilityPreservers/SteinerUnaryEarlyCutoffMachine.lean#L124)
· [Exact cutoff word](OnlineReachabilityPreservers/SteinerUnaryEarlyCutoffMachine.lean#L127)
· [Native cutoff calculation](OnlineReachabilityPreservers/SteinerUnaryEarlyCutoffMachine.lean#L112)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryEarlyCutoffMachine.lean#L302)
· [Exact integer cutoff](OnlineReachabilityPreservers/SteinerUnaryEarlyCutoffMachine.lean#L310).

The native request classifier runs the first-occurrence test and the
phase transition together. Given the current request, revealed history,
and remaining early count, it returns the phase and updated count.
The request, history, and following data are preserved byte for byte.
Only the length of the framed request and history enters the clock.
[Framed request](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRequestPhaseMachine.lean#L21)
· [Exact reply](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRequestPhaseMachine.lean#L26)
· [Native classification](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRequestPhaseMachine.lean#L139)
· [Linear clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRequestPhaseMachine.lean#L290)
· [Exact native phase and quota](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRequestPhaseMachine.lean#L294).

The quota initializer reads the vertex count directly from the original
input and computes its integer cutoff with the native worker. It prefixes
the exact quota frame and preserves the complete graph, finite tape, and
request word. The clock depends only on the original vertex count.
[Vertex header](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyQuotaSetupMachine.lean#L28)
· [Quota frame](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyQuotaSetupMachine.lean#L33)
· [Native initialization](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyQuotaSetupMachine.lean#L121)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyQuotaSetupMachine.lean#L260)
· [Exact original input and quota](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyQuotaSetupMachine.lean#L299).

The native history update receives the selected phase and the remaining
quota. It keeps first-occurrence rows newest first for exact membership
tests. A new early or late request also appears once in the emitted field
for that phase. A skipped request leaves the history intact. Only the
current request is scanned. The prior history, quota, and suffix are
carried through as framed data.
[Exact reverse first-occurrence history](OnlineReachabilityPreservers/SteinerUnaryForestOriginalPhaseHistoryMachine.lean#L31)
· [Classifier reply](OnlineReachabilityPreservers/SteinerUnaryForestOriginalPhaseHistoryMachine.lean#L47)
· [Accepted request and updated history](OnlineReachabilityPreservers/SteinerUnaryForestOriginalPhaseHistoryMachine.lean#L53)
· [Native update](OnlineReachabilityPreservers/SteinerUnaryForestOriginalPhaseHistoryMachine.lean#L171)
· [Request-only clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalPhaseHistoryMachine.lean#L358)
· [Exact native result](OnlineReachabilityPreservers/SteinerUnaryForestOriginalPhaseHistoryMachine.lean#L361).

The next-arrival adapter takes the compact history, remaining quota, and
the original unread stream starting with a complete request. It puts that
request into the native classifier's exact input format. The remaining
stream is preserved byte for byte, and its length adds no transitions to
the adapter's bound.
[Unread stream format](OnlineReachabilityPreservers/SteinerUnaryForestOriginalNextArrivalMachine.lean#L20)
· [Native adapter](OnlineReachabilityPreservers/SteinerUnaryForestOriginalNextArrivalMachine.lean#L112)
· [Exact output and transition bound](OnlineReachabilityPreservers/SteinerUnaryForestOriginalNextArrivalMachine.lean#L278).

The combined next-arrival step mounts the adapter, classifier, and history
update. It emits the phase decision and the accepted request, then returns
the updated history and quota in the input format for the following arrival.
For each original prefix, the emitted early and late rows are the respective
increments of the chronological take and drop of the distinct non-self requests.
The linear clock is independent of the unread tail.
[Exact output format](OnlineReachabilityPreservers/SteinerUnaryForestOriginalClassifiedArrivalMachine.lean#L17)
· [Chronological increment](OnlineReachabilityPreservers/SteinerUnaryForestOriginalClassifiedArrivalMachine.lean#L25)
· [Native composition](OnlineReachabilityPreservers/SteinerUnaryForestOriginalClassifiedArrivalMachine.lean#L123)
· [Linear clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalClassifiedArrivalMachine.lean#L176)
· [Exact native step](OnlineReachabilityPreservers/SteinerUnaryForestOriginalClassifiedArrivalMachine.lean#L179).

The arrival gate checks whether any unread symbol remains. For an encoded
arrival list, this detects whether another request is available. It
restores the complete history and quota and leaves the unread word in
place after one peek. Its transition bound depends only on the history
length and remaining quota.
[Availability reply](OnlineReachabilityPreservers/SteinerUnaryForestOriginalUnreadGateMachine.lean#L20)
· [Native gate](OnlineReachabilityPreservers/SteinerUnaryForestOriginalUnreadGateMachine.lean#L81)
· [Exact native result](OnlineReachabilityPreservers/SteinerUnaryForestOriginalUnreadGateMachine.lean#L153)
· [Frontier word length](OnlineReachabilityPreservers/SteinerUnaryForestOriginalUnreadGateMachine.lean#L202)
· [Empty raw arrival list](OnlineReachabilityPreservers/SteinerUnaryForestOriginalUnreadGateMachine.lean#L212).

The native routing loop takes the original arrival list and early quota
and emits the two chronological request lists and one phase decision per
arrival, including ignored self requests and duplicates. The exact output
agrees with the chronological take and drop at the cutoff. The program
can also start at a supplied revealed prefix. Appending future arrivals
leaves each earlier phase decision intact. The total transition bound
is quadratic in the encoded input length.
[Prefix stability](OnlineReachabilityPreservers/SteinerUnaryForestOriginalArrivalStreamMachine.lean#L37)
· [Chronological early and late lists](OnlineReachabilityPreservers/SteinerUnaryForestOriginalArrivalStreamMachine.lean#L46)
· [Output from an empty history](OnlineReachabilityPreservers/SteinerUnaryForestOriginalArrivalStreamMachine.lean#L111)
· [Native routing loop](OnlineReachabilityPreservers/SteinerUnaryForestOriginalArrivalStreamMachine.lean#L238)
· [Quadratic clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalArrivalStreamMachine.lean#L603)
· [Exact native routing](OnlineReachabilityPreservers/SteinerUnaryForestOriginalArrivalStreamMachine.lean#L607)
· [Routing reply size](OnlineReachabilityPreservers/SteinerUnaryForestOriginalArrivalStreamMachine.lean#L651).

The route initializer takes the original encoded graph, finite tape and
arrivals. It computes the integer cutoff from the vertex count and runs the
complete routing loop from an empty history. The reply keeps the original
graph and tape byte for byte, followed by the chronological phase flags, the
accepted early and late requests, and the final compact history and quota.
The execution and output size are polynomial in the original input length.
[Preserved context and routing reply](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedInputMachine.lean#L23)
· [Original word fields](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedInputMachine.lean#L29)
· [Native composition](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedInputMachine.lean#L153)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedInputMachine.lean#L286)
· [Exact run from the original input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedInputMachine.lean#L298)
· [Quadratic output size](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedInputMachine.lean#L395).

The early replay adapter reads the complete routing reply. It prepares the
original graph, finite tape and accepted early requests on the live tape.
Separate archives retain the original context, chronological phase flags,
late rows, final history, and quota. The exact preparation takes at most
three transitions per input symbol.
[Routed reply format](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedEarlyPrepareMachine.lean#L23)
· [Exact early input and late remainder](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedEarlyPrepareMachine.lean#L41)
· [Replay input size](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedEarlyPrepareMachine.lean#L81)
· [Native adapter](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedEarlyPrepareMachine.lean#L156)
· [Prepared tapes](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedEarlyPrepareMachine.lean#L177)
· [Exact run on the original routing reply](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedEarlyPrepareMachine.lean#L338).

The composed machine starts with the original graph, finite tape and full
arrival list. It computes the cutoff and classifies the requests into early
and late phases. It runs the early algorithm on exactly the accepted early
requests. Its live tape contains
the purchase graph after each such request, including the fallback on
either kind of shortage. The original context, phase flags, and late data
remain available on separate tapes. The combined clock is polynomial in
the original input length at fixed height.
[Exact early purchase trace](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedEarlyReplayMachine.lean#L19)
· [Native composition](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedEarlyReplayMachine.lean#L101)
· [Exact live trace and archives](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedEarlyReplayMachine.lean#L117)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedEarlyReplayMachine.lean#L239)
· [Exact run on the full original input](OnlineReachabilityPreservers/SteinerUnaryForestOriginalRoutedEarlyReplayMachine.lean#L250).

The native interval loop accepts a separate ordered list of candidate
pairs and keeps the pairs that pass both reachability searches in the
original graph. A diagonal candidate tests its vertex even if the graph
has no self arc there. Testing all vertices returns a list whose length is
the exact interval size. With a nondecreasing list of sampled vertices,
the first passing vertex is the least eligible hub used by the
formalization. The paper permits any eligible sampled hub.
[Diagonal test](OnlineReachabilityPreservers/SteinerUnaryIntervalArcMachine.lean#L691)
· [Native candidate loop](OnlineReachabilityPreservers/SteinerUnaryIntervalRowsMachine.lean#L958)
· [Polynomial bound](OnlineReachabilityPreservers/SteinerUnaryIntervalRowsMachine.lean#L989)
· [Exact native interval vertices](OnlineReachabilityPreservers/SteinerUnaryIntervalRowsMachine.lean#L1014)
· [Interval cardinality](OnlineReachabilityPreservers/SteinerUnaryIntervalRowsMachine.lean#L1031)
· [Exact first sampled hub](OnlineReachabilityPreservers/SteinerUnaryIntervalRowsMachine.lean#L1042).

The native summary reads the diagonal row word returned by the interval
loop. It gives the exact occurrence count and the first vertex when the
word is nonempty. It also handles an empty word. The transition bound is
linear in the row word length.
[Exact summary encoding](OnlineReachabilityPreservers/SteinerUnaryIntervalVertexSummaryMachine.lean#L19)
· [Input from the interval loop](OnlineReachabilityPreservers/SteinerUnaryIntervalVertexSummaryMachine.lean#L25)
· [Native summary](OnlineReachabilityPreservers/SteinerUnaryIntervalVertexSummaryMachine.lean#L95)
· [Exact size of one vertex row](OnlineReachabilityPreservers/SteinerUnaryIntervalVertexSummaryMachine.lean#L280)
· [Exact native summary and linear bound](OnlineReachabilityPreservers/SteinerUnaryIntervalVertexSummaryMachine.lean#L336).

The combined native query runs the exact interval search on the original
graph and passes its output directly to the summary. With all vertices as
candidates, the returned tally is the interval cardinality. With a
nondecreasing sampled list, the returned optional vertex is the exact
selected hub. The native query has a polynomial transition bound.
[Native composition](OnlineReachabilityPreservers/SteinerUnaryIntervalVertexQueryMachine.lean#L76)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryIntervalVertexQueryMachine.lean#L154)
· [Exact native query](OnlineReachabilityPreservers/SteinerUnaryIntervalVertexQueryMachine.lean#L173)
· [Interval cardinality from the original graph](OnlineReachabilityPreservers/SteinerUnaryIntervalVertexQueryMachine.lean#L208)
· [Selected sampled hub from the original graph](OnlineReachabilityPreservers/SteinerUnaryIntervalVertexQueryMachine.lean#L218).

Given the unary threshold and the two interval replies, the native routing
test returns the sampled hub when one is present. With an empty sampled
reply it distinguishes a thin request from a thick request without a hub,
including equality with the threshold as thin. The test preserves its framed
suffix and the transition bound depends only on the preceding fields.
[Late route and threshold rule](OnlineReachabilityPreservers/SteinerUnaryLateIntervalRouteMachine.lean#L22)
· [Input and reply encodings](OnlineReachabilityPreservers/SteinerUnaryLateIntervalRouteMachine.lean#L34)
· [Native routing test](OnlineReachabilityPreservers/SteinerUnaryLateIntervalRouteMachine.lean#L122)
· [Exact native run and linear bound](OnlineReachabilityPreservers/SteinerUnaryLateIntervalRouteMachine.lean#L295).

The late query machine supplies both interval replies to the routing test.
It takes the original graph and demand in each of two prepared query fields,
with all vertices in one field and a nondecreasing sample in the other. It
also takes the unary thickness threshold. The reply uses the exact interval
cardinality and selected hub from that graph.
Its polynomial bound excludes the preserved opaque suffix.
[Interval reply length bound](OnlineReachabilityPreservers/SteinerUnaryIntervalVertexQueryMachine.lean#L254)
· [Prepared input](OnlineReachabilityPreservers/SteinerUnaryLateIntervalQueryMachine.lean#L20)
· [Native late query](OnlineReachabilityPreservers/SteinerUnaryLateIntervalQueryMachine.lean#L121)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryLateIntervalQueryMachine.lean#L375)
· [Exact late routing reply](OnlineReachabilityPreservers/SteinerUnaryLateIntervalQueryMachine.lean#L385).

The native candidate encoder doubles each supplied unary rank into the two
fields of its diagonal probe, retaining the supplied order and any repeated
ranks. The all-vertex machine starts with the original dimension in unary
and returns exactly the candidates in increasing vertex order. The first
machine takes linear time in the rank stream length. The second takes
quadratic time in the dimension.
[Exact diagonal encoding](OnlineReachabilityPreservers/SteinerUnaryVertexCandidateRowsMachine.lean#L27)
· [Rank-stream encoder](OnlineReachabilityPreservers/SteinerUnaryVertexCandidateRowsMachine.lean#L129)
· [Exact linear native run](OnlineReachabilityPreservers/SteinerUnaryVertexCandidateRowsMachine.lean#L295)
· [All-vertex encoder](OnlineReachabilityPreservers/SteinerUnaryVertexCandidateRowsMachine.lean#L115)
· [Exact quadratic native run](OnlineReachabilityPreservers/SteinerUnaryVertexCandidateRowsMachine.lean#L369).

The seed hub worker reads the decoder's unary hub field. It returns the
accepted ranks in draw order, including repeats, and skips the rejection
counts. A second native machine feeds those ranks to the diagonal encoder.
Both leave the following fields on the input tape byte for byte, with a
linear transition bound in the hub field length alone.
[Native decoder input field](OnlineReachabilityPreservers/SteinerUnarySeedHubRanksMachine.lean#L20)
· [Exact accepted-rank run](OnlineReachabilityPreservers/SteinerUnarySeedHubRanksMachine.lean#L222)
· [Native composition](OnlineReachabilityPreservers/SteinerUnarySeedHubRanksMachine.lean#L299)
· [Exact diagonal rows for the accepted draws](OnlineReachabilityPreservers/SteinerUnarySeedHubRanksMachine.lean#L392).

The native ordering worker tests each vertex against the diagonal draw
rows, then retains the corresponding probes in increasing vertex order.
The input supplies the prepared membership query and a copy of the ordered
probe rows. The output represents exactly the accepted draw set, with one
row per sampled vertex, in quadratic time in that input length.
[Increasing vertex order](OnlineReachabilityPreservers/SteinerUnarySeedHubOrderMachine.lean#L23)
· [Exact sampled set](OnlineReachabilityPreservers/SteinerUnarySeedHubOrderMachine.lean#L27)
· [Prepared input](OnlineReachabilityPreservers/SteinerUnarySeedHubOrderMachine.lean#L36)
· [Native ordering composition](OnlineReachabilityPreservers/SteinerUnarySeedHubOrderMachine.lean#L140)
· [Exact native output and bound](OnlineReachabilityPreservers/SteinerUnarySeedHubOrderMachine.lean#L361).

From the unary vertex count and the decoder's unary hub field, the native
preparation machine builds the all-vertex and accepted-draw rows, assembles
the membership query, and returns the exact ordered sample. The following
fields stay on the input tape byte for byte, and the clock is polynomial in
the encoded dimension and hub prefix.
[Exact input](OnlineReachabilityPreservers/SteinerUnarySeedHubPreparationMachine.lean#L21)
· [Native preparation](OnlineReachabilityPreservers/SteinerUnarySeedHubPreparationMachine.lean#L148)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnarySeedHubPreparationMachine.lean#L391)
· [Exact ordered sample and preserved trailer](OnlineReachabilityPreservers/SteinerUnarySeedHubPreparationMachine.lean#L397).

The native late interval decision now reads one original graph and one
request, together with both prepared probe lists and the unary thickness
threshold. It assembles and runs the two searches, returns the exact
routing choice, and keeps the reversed graph and request words on separate
tapes for later service. Its polynomial clock excludes the preserved trailer.
[One-graph input](OnlineReachabilityPreservers/SteinerUnaryLateIntervalOriginalMachine.lean#L27)
· [Native framing and query](OnlineReachabilityPreservers/SteinerUnaryLateIntervalOriginalMachine.lean#L147)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryLateIntervalOriginalMachine.lean#L385)
· [Exact reply and retained words](OnlineReachabilityPreservers/SteinerUnaryLateIntervalOriginalMachine.lean#L396).

The native graph reader extracts the unary vertex count from the same
original graph word. It keeps two copies of that count for probe preparation,
archives the complete graph in reverse order, and leaves the following
fields untouched. It takes one transition per graph symbol and one to
consume the boundary.
[Exact original graph fields](OnlineReachabilityPreservers/SteinerUnaryLateGraphDimensionMachine.lean#L20)
· [Native reader](OnlineReachabilityPreservers/SteinerUnaryLateGraphDimensionMachine.lean#L73)
· [Exact run and retained tapes](OnlineReachabilityPreservers/SteinerUnaryLateGraphDimensionMachine.lean#L177).

The native late decision builds both probe lists from one original graph
and the decoder's unary hub field. Given the request and unary thickness
threshold, it returns the exact routing choice for the set of accepted
draws, even if the draws contain repeats in arbitrary order. The graph,
request, and following fields remain available for service. The polynomial
clock is measured in the encoded prefix, excluding the following fields.
[Original graph and decoded hub input](OnlineReachabilityPreservers/SteinerUnaryLateIntervalDecodedMachine.lean#L21)
· [Native probe preparation and routing](OnlineReachabilityPreservers/SteinerUnaryLateIntervalDecodedMachine.lean#L163)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryLateIntervalDecodedMachine.lean#L580)
· [Exact route and retained fields](OnlineReachabilityPreservers/SteinerUnaryLateIntervalDecodedMachine.lean#L587).

The native threshold frame computes the graph's cutoff using the existing
integer fifth-root calculation. It replaces the unary dimension with the
exact threshold and its two markers, leaving the following fields intact.
The transition bound is polynomial in the original dimension.
[Exact threshold field](OnlineReachabilityPreservers/SteinerUnaryLateThresholdFrameMachine.lean#L22)
· [Native threshold framing](OnlineReachabilityPreservers/SteinerUnaryLateThresholdFrameMachine.lean#L84)
· [Output length bound](OnlineReachabilityPreservers/SteinerUnaryLateThresholdFrameMachine.lean#L204)
· [Exact native run](OnlineReachabilityPreservers/SteinerUnaryLateThresholdFrameMachine.lean#L212).

The native late decision computes the paper's integer cutoff from the
original graph, builds its probes from the decoder's unary hub field, and
classifies the original request. Its output still includes the reversed
graph and request for service and preserves the following fields. The
polynomial transition bound depends on the graph, hub field and request.

[Original input](OnlineReachabilityPreservers/SteinerUnaryLateIntervalPaperCutoffMachine.lean#L19)
· [Native machine](OnlineReachabilityPreservers/SteinerUnaryLateIntervalPaperCutoffMachine.lean#L149)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryLateIntervalPaperCutoffMachine.lean#L549)
· [Exact decision and retained fields](OnlineReachabilityPreservers/SteinerUnaryLateIntervalPaperCutoffMachine.lean#L555).

From the original graph and supplied random tape, the native seed reader
distinguishes a short tape, exhaustion while decoding the saved budget,
and a successful decode. On success it retains the exact unary hub and
arc fields and both unread suffixes, with the encoded early-choice word
reversed on a separate tape. On decoder exhaustion the external unread bits are kept.
The original-input run is polynomial at fixed height.

[Exact outcome](OnlineReachabilityPreservers/SteinerUnaryLateSeedStatusMachine.lean#L50)
· [Exact scan of a successful packet](OnlineReachabilityPreservers/SteinerUnaryLateSeedStatusMachine.lean#L173)
· [Original-input native machine](OnlineReachabilityPreservers/SteinerUnaryLateSeedStatusMachine.lean#L285)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryLateSeedStatusMachine.lean#L376)
· [Exact run on the original tape](OnlineReachabilityPreservers/SteinerUnaryLateSeedStatusMachine.lean#L382).

The original-input late decision reads one graph, finite tape and
revealed request. On a successful decode it builds the actual hub probes
and computes the cutoff, then returns the exact thin, hub or thick-miss
decision. Both tape failures retain their separate status. Every outcome
retains the reversed graph and request and the available seed data. The
polynomial clock excludes the opaque input following the revealed request.

[Original input](OnlineReachabilityPreservers/SteinerUnaryOriginalLateDecisionMachine.lean#L22)
· [Exact decision](OnlineReachabilityPreservers/SteinerUnaryOriginalLateDecisionMachine.lean#L50)
· [Native composition](OnlineReachabilityPreservers/SteinerUnaryOriginalLateDecisionMachine.lean#L205)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryOriginalLateDecisionMachine.lean#L667)
· [Exact run and retained data](OnlineReachabilityPreservers/SteinerUnaryOriginalLateDecisionMachine.lean#L737).

A reflexive interval query gives the strongly connected component of a
vertex. The native representative query reads one original graph and
vertex, enumerates the vertex probes from the graph's dimension, and
returns the component's size and least vertex. It preserves the reversed
graph and vertex words and the opaque following input. Its polynomial
transition bound depends only on the graph and vertex words.

[Diagonal interval and component](OnlineReachabilityPreservers/SteinerUnarySccRepresentativeMachine.lean#L23)
· [Original input](OnlineReachabilityPreservers/SteinerUnarySccRepresentativeMachine.lean#L30)
· [Native representative query](OnlineReachabilityPreservers/SteinerUnarySccRepresentativeMachine.lean#L196)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnarySccRepresentativeMachine.lean#L478)
· [Exact size, label, and archives](OnlineReachabilityPreservers/SteinerUnarySccRepresentativeMachine.lean#L491).

The native label-row worker takes one original graph and vertex. It runs
the representative query and emits the vertex and its canonical component
label as a single row in the native graph table format. The original graph,
vertex and following input are retained on their separate tapes. The
polynomial bound includes preparing the row and depends only on the
original graph and vertex words.

[Exact label row](OnlineReachabilityPreservers/SteinerUnarySccLabelRowMachine.lean#L18)
· [Native construction](OnlineReachabilityPreservers/SteinerUnarySccLabelRowMachine.lean#L79)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnarySccLabelRowMachine.lean#L182)
· [Exact run and archived fields](OnlineReachabilityPreservers/SteinerUnarySccLabelRowMachine.lean#L186).

The native label-table machine reads the original graph, enumerates its
vertices in order, and runs the native label-row query for each vertex.
The resulting table has the exact rows used by the list-backed SCC lift.
The machine preserves the reversed original graph and the opaque
following input. Its polynomial bound includes enumeration, the
individual queries, and building the table in vertex order.

[Original graph input](OnlineReachabilityPreservers/SteinerUnarySccLabelTableMachine.lean#L21)
· [Correspondence to the SCC lift](OnlineReachabilityPreservers/SteinerUnarySccLabelTableMachine.lean#L29)
· [Native table construction](OnlineReachabilityPreservers/SteinerUnarySccLabelTableMachine.lean#L192)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnarySccLabelTableMachine.lean#L666)
· [Exact table and preserved input](OnlineReachabilityPreservers/SteinerUnarySccLabelTableMachine.lean#L673).

The native label lookup reads a row by its unary rank and returns its
representative field on a separate tape. It restores the visited prefix
of the table and leaves the later rows and following data on the input
tape. For the canonical table, querying an original vertex returns its
exact component label. The transition bound is linear in the framed
rank and table.

[Exact lookup input](OnlineReachabilityPreservers/SteinerUnarySccLabelLookupMachine.lean#L21)
· [Native lookup and restoration](OnlineReachabilityPreservers/SteinerUnarySccLabelLookupMachine.lean#L111)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccLabelLookupMachine.lean#L300)
· [Exact lookup by rank](OnlineReachabilityPreservers/SteinerUnarySccLabelLookupMachine.lean#L304)
· [Canonical original vertex lookup](OnlineReachabilityPreservers/SteinerUnarySccLabelLookupMachine.lean#L366).

The native pair projection looks up both original endpoints in the
same canonical SCC table. The returned directed pair equals the
corresponding projected row of the source lift. The table and following
input remain in place, and each original endpoint word is retained
byte-reversed on its own tape. The transition bound is linear in
the framed pair and table.

[Exact pair input](OnlineReachabilityPreservers/SteinerUnarySccPairProjectionMachine.lean#L18)
· [Correspondence to the source lift](OnlineReachabilityPreservers/SteinerUnarySccPairProjectionMachine.lean#L28)
· [Native pair projection](OnlineReachabilityPreservers/SteinerUnarySccPairProjectionMachine.lean#L164)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccPairProjectionMachine.lean#L373)
· [Exact result and retained fields](OnlineReachabilityPreservers/SteinerUnarySccPairProjectionMachine.lean#L377).

The native projection loop reads the original pair stream and a shared
canonical component table. In input order, it emits each original
directed pair beside its projected pair, including repeated pairs and
diagonals. The result agrees with the source lift's projected list
paired with the original rows. The table and following input are retained,
and the framed run has a quadratic transition bound.

[Exact stream input](OnlineReachabilityPreservers/SteinerUnarySccProjectionStreamMachine.lean#L18)
· [Source record correspondence](OnlineReachabilityPreservers/SteinerUnarySccProjectionStreamMachine.lean#L29)
· [Native projection loop](OnlineReachabilityPreservers/SteinerUnarySccProjectionStreamMachine.lean#L127)
· [Quadratic transition bound](OnlineReachabilityPreservers/SteinerUnarySccProjectionStreamMachine.lean#L592)
· [Exact ordered projected records](OnlineReachabilityPreservers/SteinerUnarySccProjectionStreamMachine.lean#L599).

The composed native worker starts from one original graph and the
supplied original pairs. It builds the canonical SCC table and then
returns the original and projected pairs in order. The table, opaque
following input, and reversed graph remain available for the lift.
The polynomial transition bound includes constructing and using the
actual table.

[Original graph and pair input](OnlineReachabilityPreservers/SteinerUnarySccOriginalProjectionMachine.lean#L16)
· [Native composition](OnlineReachabilityPreservers/SteinerUnarySccOriginalProjectionMachine.lean#L121)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnarySccOriginalProjectionMachine.lean#L404)
· [Exact run and preserved data](OnlineReachabilityPreservers/SteinerUnarySccOriginalProjectionMachine.lean#L412).

The graph projection machine reads a single original graph. It copies
its arc field and projects every occurrence through the canonical SCC
table, preserving duplicates, loops, and the input order. The result
keeps each original arc beside its projected pair and retains the table,
reversed graph, and opaque following input. Its transition bound is
polynomial in the length of the graph and its boundary.

[Single graph input](OnlineReachabilityPreservers/SteinerUnarySccGraphProjectionMachine.lean#L17)
· [Native graph projection](OnlineReachabilityPreservers/SteinerUnarySccGraphProjectionMachine.lean#L121)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnarySccGraphProjectionMachine.lean#L357)
· [Exact arc records and retained data](OnlineReachabilityPreservers/SteinerUnarySccGraphProjectionMachine.lean#L364).

The crossing test reads one complete original/projected arc record.
It compares the two projected labels. If they differ, it returns the
entire record so the original arc is available for lifting. A record
from one component contributes an empty result. The unread suffix
stays in place, and the clock is linear in the record length.

[Framed record](OnlineReachabilityPreservers/SteinerUnarySccCrossingRowMachine.lean#L17)
· [Exact crossing output](OnlineReachabilityPreservers/SteinerUnarySccCrossingRowMachine.lean#L22)
· [Native row test](OnlineReachabilityPreservers/SteinerUnarySccCrossingRowMachine.lean#L117)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccCrossingRowMachine.lean#L336)
· [Exact run and unread suffix](OnlineReachabilityPreservers/SteinerUnarySccCrossingRowMachine.lean#L341).

The crossing loop scans the projected records with the native row test.
It returns all crossing records in their original order with duplicates
and complete original arc fields. For the records from an original
graph, the set of retained projected pairs is exactly its condensation.
The linear transition bound covers the record word. Its boundary and
following data remain in place.

[Framed records](OnlineReachabilityPreservers/SteinerUnarySccCrossingStreamMachine.lean#L21)
· [Crossing records and condensation](OnlineReachabilityPreservers/SteinerUnarySccCrossingStreamMachine.lean#L31)
· [Native crossing loop](OnlineReachabilityPreservers/SteinerUnarySccCrossingStreamMachine.lean#L138)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccCrossingStreamMachine.lean#L335)
· [Exact crossing stream](OnlineReachabilityPreservers/SteinerUnarySccCrossingStreamMachine.lean#L339).

The composed crossing machine starts from one original graph. It computes
its canonical labels, projects the original arcs, and runs the native
crossing loop. The result contains every crossing occurrence with its
original arc and projected pair. The component table and opaque following
word remain on one tape, with the reversed original graph on another.
The polynomial transition bound depends on the framed graph length.

[Original input](OnlineReachabilityPreservers/SteinerUnarySccGraphCrossingMachine.lean#L17)
· [Exact retained records](OnlineReachabilityPreservers/SteinerUnarySccGraphCrossingMachine.lean#L22)
· [Native composition](OnlineReachabilityPreservers/SteinerUnarySccGraphCrossingMachine.lean#L104)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnarySccGraphCrossingMachine.lean#L333)
· [Exact original-graph crossing run](OnlineReachabilityPreservers/SteinerUnarySccGraphCrossingMachine.lean#L339).

The native adjacency pass reads the crossing records in occurrence order.
It returns each projected pair and archives the complete record word in
reverse, preserving the original arcs for the later lift. The original
boundary and following data stay on the input tape, and the clock is
linear in the record word length.

[Exact projected word](OnlineReachabilityPreservers/SteinerUnarySccProjectedArcsMachine.lean#L19)
· [Native adjacency pass](OnlineReachabilityPreservers/SteinerUnarySccProjectedArcsMachine.lean#L117)
· [Exact archived and live tapes](OnlineReachabilityPreservers/SteinerUnarySccProjectedArcsMachine.lean#L141)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccProjectedArcsMachine.lean#L353)
· [Exact run preserving occurrence order](OnlineReachabilityPreservers/SteinerUnarySccProjectedArcsMachine.lean#L357).

The native adjacency update compares one directed candidate with the
current adjacency list. It keeps the list intact if the edge already
occurs and prepends the candidate otherwise. The updated list agrees
exactly with one insertion in the source condensation pass. The opaque
suffix stays on the input tape, and the transition bound is linear in
the two framed fields.

[Framed candidate and adjacency history](OnlineReachabilityPreservers/SteinerUnarySccAdjacencyInsertMachine.lean#L16)
· [Exact source insertion](OnlineReachabilityPreservers/SteinerUnarySccAdjacencyInsertMachine.lean#L27)
· [Native membership and update](OnlineReachabilityPreservers/SteinerUnarySccAdjacencyInsertMachine.lean#L141)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccAdjacencyInsertMachine.lean#L407)
· [Exact adjacency update and suffix](OnlineReachabilityPreservers/SteinerUnarySccAdjacencyInsertMachine.lean#L411).

The complete adjacency loop consumes the projected directed pair stream.
It uses the native insertion worker on each pair and prepends exactly its
first occurrence. Its final list is the source algorithm's exact ordered
adjacency. The boundary and following data stay on the input tape. The
quadratic transition bound pays for the entire loop and its membership scans.

[Projected adjacency input](OnlineReachabilityPreservers/SteinerUnarySccAdjacencyRowsMachine.lean#L19)
· [Source insertion order](OnlineReachabilityPreservers/SteinerUnarySccAdjacencyRowsMachine.lean#L24)
· [Native deduplication loop](OnlineReachabilityPreservers/SteinerUnarySccAdjacencyRowsMachine.lean#L111)
· [Quadratic transition bound](OnlineReachabilityPreservers/SteinerUnarySccAdjacencyRowsMachine.lean#L445)
· [Exact ordered adjacency and suffix](OnlineReachabilityPreservers/SteinerUnarySccAdjacencyRowsMachine.lean#L487)
· [Insertion into a saved adjacency](OnlineReachabilityPreservers/SteinerUnarySccAdjacencyRowsMachine.lean#L466).

The composed native condensation starts from one original graph. It returns
the exact directed quotient adjacency in the source insertion order. The
complete reversed crossing archive, canonical SCC table and following
word, and reversed original graph remain available for the lift. The
polynomial transition bound depends on the framed graph length.

[Source condensation correspondence](OnlineReachabilityPreservers/SteinerUnarySccCondensationMachine.lean#L25)
· [Exact simple quotient edge set](OnlineReachabilityPreservers/SteinerUnarySccCondensationMachine.lean#L42)
· [Original graph input](OnlineReachabilityPreservers/SteinerUnarySccCondensationMachine.lean#L51)
· [Native condensation composition](OnlineReachabilityPreservers/SteinerUnarySccCondensationMachine.lean#L178)
· [Quotient and archives](OnlineReachabilityPreservers/SteinerUnarySccCondensationMachine.lean#L214)
· [Crossing record length bound](OnlineReachabilityPreservers/SteinerUnarySccGraphCrossingMachine.lean#L375)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnarySccCondensationMachine.lean#L497)
· [Exact original-graph quotient run](OnlineReachabilityPreservers/SteinerUnarySccCondensationMachine.lean#L505).

The native rank comparison reads two unary vertex ranks. It supplies their
tally words to the bit comparison and returns strict numerical order and
exact equality. Both flags agree with the natural-number comparisons.
The following word stays intact, and the transition bound is linear in
the two framed rank fields.

[Two unary rank fields](OnlineReachabilityPreservers/SteinerUnarySccRankComparisonMachine.lean#L18)
· [Exact order and equality flags](OnlineReachabilityPreservers/SteinerUnarySccRankComparisonMachine.lean#L23)
· [Native rank comparison](OnlineReachabilityPreservers/SteinerUnarySccRankComparisonMachine.lean#L118)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccRankComparisonMachine.lean#L281)
· [Exact run and following data](OnlineReachabilityPreservers/SteinerUnarySccRankComparisonMachine.lean#L285).

The native directed arc comparison applies the rank comparison to the
two sources and then the two targets. It returns strict lexicographic
order and exact directed equality. These are the comparisons used to
select original edges for the SCC lift. The following word stays intact,
and the transition bound is linear in the four framed ranks.

[Interleaved endpoint ranks](OnlineReachabilityPreservers/SteinerUnarySccArcComparisonMachine.lean#L16)
· [Exact order and equality flags](OnlineReachabilityPreservers/SteinerUnarySccArcComparisonMachine.lean#L22)
· [Native directed arc comparison](OnlineReachabilityPreservers/SteinerUnarySccArcComparisonMachine.lean#L116)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccArcComparisonMachine.lean#L251)
· [Exact comparison run](OnlineReachabilityPreservers/SteinerUnarySccArcComparisonMachine.lean#L255).

For a selected quotient crossing, the lift chooses the least original
arc in lexicographic order among records with that projected pair.
Folding the decoded records in reverse input order returns the same choice.
For a quotient crossing in the original graph, the candidate set is
exactly the set used by the source-level lift.

[Candidate set](OnlineReachabilityPreservers/SteinerUnarySccLiftChoice.lean#L11)
· [Representative choice](OnlineReachabilityPreservers/SteinerUnarySccLiftChoice.lean#L16)
· [Single-record update](OnlineReachabilityPreservers/SteinerUnarySccLiftChoice.lean#L21)
· [Update correctness](OnlineReachabilityPreservers/SteinerUnarySccLiftChoice.lean#L59)
· [Original-graph candidates](OnlineReachabilityPreservers/SteinerUnarySccLiftChoice.lean#L79)
· [Exact source representative](OnlineReachabilityPreservers/SteinerUnarySccLiftChoice.lean#L95)
· [Reversed-archive fold](OnlineReachabilityPreservers/SteinerUnarySccLiftChoice.lean#L104).

Two ordinary adjacency rows use source and target order within each row.
The native framing pass presents both sources and then both targets to
the arc comparator. It saves all four complete fields in reverse and
preserves the following word. The linear bound depends on the length
of the two rows.

[Two ordinary adjacency rows](OnlineReachabilityPreservers/SteinerUnarySccArcComparisonFrameMachine.lean#L17)
· [Native field framing](OnlineReachabilityPreservers/SteinerUnarySccArcComparisonFrameMachine.lean#L104)
· [Comparison frame and saved fields](OnlineReachabilityPreservers/SteinerUnarySccArcComparisonFrameMachine.lean#L133)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccArcComparisonFrameMachine.lean#L205)
· [Exact framing run](OnlineReachabilityPreservers/SteinerUnarySccArcComparisonFrameMachine.lean#L209)
· [Interleaving preserves length](OnlineReachabilityPreservers/SteinerUnarySccArcComparisonFrameMachine.lean#L268).

The direct row comparison composes the native framing pass and arc
comparator. Two ordinary adjacency rows suffice to obtain the exact
lexicographic order and directed equality. Both arcs' reversed fields
and the following word remain available after comparison.

[Native comparison on ordinary rows](OnlineReachabilityPreservers/SteinerUnarySccArcRowsComparisonMachine.lean#L68)
· [Flags, saved fields, and following data](OnlineReachabilityPreservers/SteinerUnarySccArcRowsComparisonMachine.lean#L113)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccArcRowsComparisonMachine.lean#L192)
· [Exact row comparison](OnlineReachabilityPreservers/SteinerUnarySccArcRowsComparisonMachine.lean#L196).

The native archive copy restores the chronological crossing stream,
with a terminal divider, while preserving the full reversed archive.
Its clock is linear in the archive length. The chronological fold of
the same representative rule has the same result as the reverse fold.

[Exact chronological fold](OnlineReachabilityPreservers/SteinerUnarySccLiftArchiveMachine.lean#L16)
· [Reverse archive input](OnlineReachabilityPreservers/SteinerUnarySccLiftArchiveMachine.lean#L29)
· [Native archive copy](OnlineReachabilityPreservers/SteinerUnarySccLiftArchiveMachine.lean#L69)
· [Preserved archive and chronological stream](OnlineReachabilityPreservers/SteinerUnarySccLiftArchiveMachine.lean#L88)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccLiftArchiveMachine.lean#L101)
· [Exact archive preparation](OnlineReachabilityPreservers/SteinerUnarySccLiftArchiveMachine.lean#L105).

The native record reader advances by one chronological crossing record.
It keeps the original graph arc and its directed quotient arc on
separate tapes as complete reversed rows. The rest of the stream stays
intact. The reader takes one transition per symbol in that record.

[One crossing record](OnlineReachabilityPreservers/SteinerUnarySccLiftRecordMachine.lean#L19)
· [Prefix of the chronological stream](OnlineReachabilityPreservers/SteinerUnarySccLiftRecordMachine.lean#L23)
· [Native record reader](OnlineReachabilityPreservers/SteinerUnarySccLiftRecordMachine.lean#L78)
· [Separate archived arcs and continuation](OnlineReachabilityPreservers/SteinerUnarySccLiftRecordMachine.lean#L100)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccLiftRecordMachine.lean#L146)
· [Exact record run](OnlineReachabilityPreservers/SteinerUnarySccLiftRecordMachine.lean#L149).

Comparing two stored reversed rows keeps both archives available for
the lift. The native copies give the directed row comparator its input,
and the cleanup removes the temporary endpoint fields. The flags give
exact lexicographic order and directed equality within a linear bound.

[Native comparison from stored rows](OnlineReachabilityPreservers/SteinerUnarySccArcArchiveComparisonMachine.lean#L107)
· [Two reversed row archives](OnlineReachabilityPreservers/SteinerUnarySccArcArchiveComparisonMachine.lean#L131)
· [Exact reply with both archives retained](OnlineReachabilityPreservers/SteinerUnarySccArcArchiveComparisonMachine.lean#L136)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccArcArchiveComparisonMachine.lean#L353)
· [Exact comparison and scratch cleanup](OnlineReachabilityPreservers/SteinerUnarySccArcArchiveComparisonMachine.lean#L357).

The native match reads one crossing record and compares its projected
arc to a stored query. Its directed equality flag is exact, and the
original candidate, both compared archives, and the unread record stream
remain available for the lift. The clock is linear in the record and
query lengths.

[Native match composition](OnlineReachabilityPreservers/SteinerUnarySccLiftMatchMachine.lean#L84)
· [Stored query and input stream](OnlineReachabilityPreservers/SteinerUnarySccLiftMatchMachine.lean#L111)
· [Retained archives and exact flags](OnlineReachabilityPreservers/SteinerUnarySccLiftMatchMachine.lean#L115)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccLiftMatchMachine.lean#L230)
· [Exact directed match](OnlineReachabilityPreservers/SteinerUnarySccLiftMatchMachine.lean#L233).

The native update retains the current representative when a crossing
record has a different projected arc. On a match it keeps the least
original arc in lexicographic order, including when the saved choice
is absent. The query and continuation stay intact, and the temporary
tapes are empty at the end. The clock is linear in the record, query,
and previously saved row lengths.

[Native representative update](OnlineReachabilityPreservers/SteinerUnarySccLiftUpdateMachine.lean#L160)
· [Optional saved row](OnlineReachabilityPreservers/SteinerUnarySccLiftUpdateMachine.lean#L177)
· [Stream and saved input](OnlineReachabilityPreservers/SteinerUnarySccLiftUpdateMachine.lean#L198)
· [Exact output and clean scratch](OnlineReachabilityPreservers/SteinerUnarySccLiftUpdateMachine.lean#L202)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccLiftUpdateMachine.lean#L545)
· [Exact one-record update rule](OnlineReachabilityPreservers/SteinerUnarySccLiftUpdateMachine.lean#L549).

Starting with a chronological crossing stream, a stored query, and an
empty saved row, the native scan runs the exact update once per record.
It preserves the
query and the word after the terminal divider and returns the least
original representative, or an empty result when no record matches.
The remaining stream and saved row use no more active symbols after
an update, which gives a quadratic transition bound.

[Native representative scan](OnlineReachabilityPreservers/SteinerUnarySccLiftScanMachine.lean#L51)
· [Chronological stream input](OnlineReachabilityPreservers/SteinerUnarySccLiftScanMachine.lean#L72)
· [Exact representative, query, and following word](OnlineReachabilityPreservers/SteinerUnarySccLiftScanMachine.lean#L76)
· [Quadratic transition bound](OnlineReachabilityPreservers/SteinerUnarySccLiftScanMachine.lean#L267)
· [Exact scan result](OnlineReachabilityPreservers/SteinerUnarySccLiftScanMachine.lean#L271).

The native archive query copies the reversed records into chronological
order and scans them from an empty saved row. It preserves the original
archive and query, so the same archive can serve multiple directed
queries. For a crossing, the returned row is the exact least original
arc used by the source lift. Its transition bound is quadratic.

[Native archive query](OnlineReachabilityPreservers/SteinerUnarySccLiftArchiveQueryMachine.lean#L72)
· [Reversed archive and query input](OnlineReachabilityPreservers/SteinerUnarySccLiftArchiveQueryMachine.lean#L97)
· [Exact optional original row and retained inputs](OnlineReachabilityPreservers/SteinerUnarySccLiftArchiveQueryMachine.lean#L102)
· [Quadratic transition bound](OnlineReachabilityPreservers/SteinerUnarySccLiftArchiveQueryMachine.lean#L215)
· [Exact native query](OnlineReachabilityPreservers/SteinerUnarySccLiftArchiveQueryMachine.lean#L219)
· [Exact source lift for a quotient crossing](OnlineReachabilityPreservers/SteinerUnarySccLiftArchiveQueryMachine.lean#L244).

Lifting a list of selected quotient arcs returns the original
representatives in the given query order. Repeated matches are kept,
and absent representatives are omitted. Its edge set agrees with the
source lift for quotient crossings.
Each chosen row is no longer than the archive, and prepending its
reversed word maintains the reversed encoding of the accumulated list.

[Ordered representative list](OnlineReachabilityPreservers/SteinerUnarySccLiftChoices.lean#L11)
· [Exact source edge set](OnlineReachabilityPreservers/SteinerUnarySccLiftChoices.lean#L16)
· [Reversed output accumulation](OnlineReachabilityPreservers/SteinerUnarySccLiftChoices.lean#L41)
· [Representative length bound](OnlineReachabilityPreservers/SteinerUnarySccLiftChoices.lean#L50).

One native query step reads a selected quotient row and looks up its
exact original representative in the shared archive. It prepends the
reversed chosen row to the reversed output, with no new row when the
query has no representative. The archive and unopened queries remain
intact. The quadratic bound depends only on the archive and this query.

[Native selected-row step](OnlineReachabilityPreservers/SteinerUnarySccLiftQueryStepMachine.lean#L115)
· [Archives, queue, and prior output](OnlineReachabilityPreservers/SteinerUnarySccLiftQueryStepMachine.lean#L146)
· [Exact preserved data and output](OnlineReachabilityPreservers/SteinerUnarySccLiftQueryStepMachine.lean#L151)
· [One framed quotient row](OnlineReachabilityPreservers/SteinerUnarySccLiftQueryStepMachine.lean#L156)
· [Record start differs from the divider](OnlineReachabilityPreservers/SteinerUnarySccLiftQueryStepMachine.lean#L166)
· [Two complete field boundaries](OnlineReachabilityPreservers/SteinerUnarySccLiftQueryStepMachine.lean#L173)
· [Quadratic transition bound](OnlineReachabilityPreservers/SteinerUnarySccLiftQueryStepMachine.lean#L405)
· [Exact lift and output accumulation](OnlineReachabilityPreservers/SteinerUnarySccLiftQueryStepMachine.lean#L409).

The native batch lifts the complete selected quotient stream against one
retained archive. It emits the exact original rows in query order,
including repeated matches, then returns the unread suffix after the query
stream divider. The transition bound is cubic in the encoded selected rows
and archive length.

[Framed selected stream](OnlineReachabilityPreservers/SteinerUnarySccLiftBatchMachine.lean#L17)
· [Native batch](OnlineReachabilityPreservers/SteinerUnarySccLiftBatchMachine.lean#L82)
· [Shared archive and selected queries](OnlineReachabilityPreservers/SteinerUnarySccLiftBatchMachine.lean#L105)
· [Exact output and preserved words](OnlineReachabilityPreservers/SteinerUnarySccLiftBatchMachine.lean#L109)
· [Cubic transition bound](OnlineReachabilityPreservers/SteinerUnarySccLiftBatchMachine.lean#L304)
· [Exact batch execution](OnlineReachabilityPreservers/SteinerUnarySccLiftBatchMachine.lean#L308).

The combined machine constructs the condensation from the original graph
and lifts the supplied selected quotient rows, in order, against the
archive it just computed. The output keeps the quotient, archive,
component table, original graph and both following words. The polynomial
clock charges the graph frame and the selected rows.

[Native graph and lift composition](OnlineReachabilityPreservers/SteinerUnarySccLiftGraphMachine.lean#L71)
· [Graph and selected row inputs](OnlineReachabilityPreservers/SteinerUnarySccLiftGraphMachine.lean#L101)
· [Lifted rows and retained data](OnlineReachabilityPreservers/SteinerUnarySccLiftGraphMachine.lean#L105)
· [Composed polynomial bound](OnlineReachabilityPreservers/SteinerUnarySccLiftGraphMachine.lean#L233)
· [Exact execution from the original graph](OnlineReachabilityPreservers/SteinerUnarySccLiftGraphMachine.lean#L239).

For a nonroot vertex, the first canonical shortest-path arc toward its
component root is exactly the edge chosen by the formal connector rule.
At the root the answer is empty. Listing these arcs in vertex order,
then reversing the arcs from the same computation on the reversed graph,
gives the full connector edge set with at most twice as many rows as vertices.

[First arc toward a component root](OnlineReachabilityPreservers/SteinerForestScheduledLegEndpoints.lean#L209)
· [Exact source connector choice](OnlineReachabilityPreservers/SteinerForestScheduledLegEndpoints.lean#L213)
· [Both directed connector lists](OnlineReachabilityPreservers/SteinerForestScheduledLegEndpoints.lean#L279)
· [Connector edge set and count](OnlineReachabilityPreservers/SteinerForestScheduledLegEndpoints.lean#L285).

The native path reader extracts the first complete arc from a shortest-path
answer and leaves every later row on the input tape. Both a failed path and
a successful zero-hop path produce an empty arc answer. The linear bound
covers the entire encoded word, and the reader scans only the first arc.

[Native first-arc reader](OnlineReachabilityPreservers/SteinerUnaryPathHeadMachine.lean#L60)
· [First arc and retained path tail](OnlineReachabilityPreservers/SteinerUnaryPathHeadMachine.lean#L81)
· [Unary row encoding](OnlineReachabilityPreservers/SteinerUnaryPathHeadMachine.lean#L85)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnaryPathHeadMachine.lean#L202)
· [Exact extraction](OnlineReachabilityPreservers/SteinerUnaryPathHeadMachine.lean#L205).

The native route and first-arc reader run together on the original graph
and the directed request. They return the first row of the shortest path
chosen using the supplied edge order, with the remaining route on a
separate tape. For a query toward a component root on canonical graph
rows, the first row is exactly the chosen connector.

[Native route and first-arc composition](OnlineReachabilityPreservers/SteinerUnaryGraphFirstArcMachine.lean#L70)
· [First row and retained rest](OnlineReachabilityPreservers/SteinerUnaryGraphFirstArcMachine.lean#L91)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryGraphFirstArcMachine.lean#L190)
· [Exact ordered original-graph execution](OnlineReachabilityPreservers/SteinerUnaryGraphFirstArcMachine.lean#L224)
· [Exact canonical connector toward the component root](OnlineReachabilityPreservers/SteinerUnaryGraphFirstArcMachine.lean#L235).

The native orientation program builds canonical adjacencies for the
original graph and its transpose from one graph word. Both preserve the
original vertex count, including isolated vertices. These are the graph
inputs for the inward and outward connector computations.

[Native graph orientations](OnlineReachabilityPreservers/SteinerUnarySccOrientationMachine.lean#L111)
· [Both canonical graph words](OnlineReachabilityPreservers/SteinerUnarySccOrientationMachine.lean#L136)
· [Time for both normalizations and reversal](OnlineReachabilityPreservers/SteinerUnarySccOrientationMachine.lean#L281)
· [Exact execution from the original graph](OnlineReachabilityPreservers/SteinerUnarySccOrientationMachine.lean#L285).

The native connector framer reads one component table row and builds the
shortest-path query with the root first, followed by the source and graph.
It retains the shared graph and leaves the table continuation untouched.
The transition bound is linear in the graph word and the two fields.

[Native connector framer](OnlineReachabilityPreservers/SteinerUnarySccConnectorFrameMachine.lean#L97)
· [Shared graph word](OnlineReachabilityPreservers/SteinerUnarySccConnectorFrameMachine.lean#L126)
· [Graph and component row inputs](OnlineReachabilityPreservers/SteinerUnarySccConnectorFrameMachine.lean#L130)
· [Retained graph and continuation](OnlineReachabilityPreservers/SteinerUnarySccConnectorFrameMachine.lean#L134)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccConnectorFrameMachine.lean#L236)
· [Exact native route packet](OnlineReachabilityPreservers/SteinerUnarySccConnectorFrameMachine.lean#L239).

The native connector step turns one component table row into a route,
returns its first edge when present, and discards the rest of the route.
On canonical graph rows and an exact component label row, the optional
edge agrees with the formal connector rule. The graph and following
table rows remain available for the next query.

[Native connector row computation](OnlineReachabilityPreservers/SteinerUnarySccConnectorRowMachine.lean#L74)
· [Component row and graph inputs](OnlineReachabilityPreservers/SteinerUnarySccConnectorRowMachine.lean#L102)
· [First edge and retained inputs](OnlineReachabilityPreservers/SteinerUnarySccConnectorRowMachine.lean#L106)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnarySccConnectorRowMachine.lean#L289)
· [Exact execution for a directed graph query](OnlineReachabilityPreservers/SteinerUnarySccConnectorRowMachine.lean#L293)
· [Exact native component connector](OnlineReachabilityPreservers/SteinerUnarySccConnectorRowMachine.lean#L322).

The native inward-tree pass visits each supplied component label row using
the canonical graph. It emits the selected edges in table order, leaves
the shared graph and following word intact, and returns an empty answer
for an empty table. A polynomial charges one connector call per row and
the final output transfer.

[Ordered component table input](OnlineReachabilityPreservers/SteinerUnarySccInTreeMachine.lean#L23)
· [Native inward connector pass](OnlineReachabilityPreservers/SteinerUnarySccInTreeMachine.lean#L84)
· [Shared table and graph input](OnlineReachabilityPreservers/SteinerUnarySccInTreeMachine.lean#L105)
· [Exact output and retained words](OnlineReachabilityPreservers/SteinerUnarySccInTreeMachine.lean#L109)
· [Size of the chosen rows](OnlineReachabilityPreservers/SteinerUnarySccInTreeMachine.lean#L343)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnarySccInTreeMachine.lean#L348)
· [Exact native inward execution](OnlineReachabilityPreservers/SteinerUnarySccInTreeMachine.lean#L352).

The native row swap restores the original direction of arcs selected in
the transposed graph. It swaps each pair of endpoint fields and keeps
row order and repeats. A temporary header lets the existing graph
reversal routine read the arc stream and is removed at the end.

[Native connector row swap](OnlineReachabilityPreservers/SteinerUnarySccSwapRowsMachine.lean#L46)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccSwapRowsMachine.lean#L150)
· [Exact reversed endpoint stream](OnlineReachabilityPreservers/SteinerUnarySccSwapRowsMachine.lean#L153).

The native two-direction pass uses the exact component table and the two
canonical graph orientations. It emits the inward and outward connector
blocks in original directions and retains both graph words and the
following table word. Each block follows vertex order, including any edge
shared by both blocks.

[Native two-direction program](OnlineReachabilityPreservers/SteinerUnarySccConnectorTreesMachine.lean#L145)
· [Exact retained words and output](OnlineReachabilityPreservers/SteinerUnarySccConnectorTreesMachine.lean#L180)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnarySccConnectorTreesMachine.lean#L397)
· [Exact native two-direction execution](OnlineReachabilityPreservers/SteinerUnarySccConnectorTreesMachine.lean#L401).

The connector graph program forms both canonical orientations from the
same original graph and feeds them to the two-direction pass. It takes
an exact component label table for that original graph and returns the
connector rows, the two oriented graph words, and the table continuation.

[Native connector graph program](OnlineReachabilityPreservers/SteinerUnarySccConnectorGraphMachine.lean#L72)
· [Original graph and supplied table](OnlineReachabilityPreservers/SteinerUnarySccConnectorGraphMachine.lean#L100)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnarySccConnectorGraphMachine.lean#L193)
· [Exact native original graph execution](OnlineReachabilityPreservers/SteinerUnarySccConnectorGraphMachine.lean#L198).

The original-graph connector program computes the component labels, normalizes
both graph orientations, and returns both connector blocks. It retains the
exact label table, the original graph archive, both oriented graph words,
and the untouched continuation. A second entry point resumes from the exact
table and matching reversed original graph archive.

[Original-graph connector program](OnlineReachabilityPreservers/SteinerUnarySccOriginalConnectorMachine.lean#L106)
· [Resume from the exact label table](OnlineReachabilityPreservers/SteinerUnarySccOriginalConnectorMachine.lean#L304)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnarySccOriginalConnectorMachine.lean#L359)
· [Exact native run from the original graph](OnlineReachabilityPreservers/SteinerUnarySccOriginalConnectorMachine.lean#L365).

The combined SCC program builds the condensation, lifts a supplied list
of selected quotient edges, and uses the same canonical label table to
compute both connector blocks. It returns both original-edge streams
along with the condensation archive and both input continuations. If
all selected pairs have distinct endpoints, the union is the exact
edge set of the SCC lifting rule.

[Combined native SCC program](OnlineReachabilityPreservers/SteinerUnarySccLiftConnectorsMachine.lean#L99)
· [Exact return configuration](OnlineReachabilityPreservers/SteinerUnarySccLiftConnectorsMachine.lean#L138)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnarySccLiftConnectorsMachine.lean#L335)
· [Exact native lifting and connectors](OnlineReachabilityPreservers/SteinerUnarySccLiftConnectorsMachine.lean#L341)
· [Edge set correspondence](OnlineReachabilityPreservers/SteinerUnarySccLiftConnectorsMachine.lean#L392).

Scanning the ascending vertex ranks finds the least eligible successor.
The priority scan tries the already bought graph first and scans the full
graph if it finds no eligible old successor. In Algorithm 1, eligible
vertices are those that can still reach the current target.

[Ascending successor scan](OnlineReachabilityPreservers/SteinerUnaryPrioritySuccessor.lean#L42)
· [Least-rank correspondence](OnlineReachabilityPreservers/SteinerUnaryPrioritySuccessor.lean#L47)
· [Old-edge priority](OnlineReachabilityPreservers/SteinerUnaryPrioritySuccessor.lean#L59).

The native reachability test reads the success marker from the existing
original-graph route program and clears the route word. The success
marker distinguishes a reachable zero-edge demand from an unreachable demand.
The result is the exact membership bit for the set of vertices reaching
the target.

[Native reachability flag](OnlineReachabilityPreservers/SteinerUnaryGraphReachFlagMachine.lean#L61)
· [Reachability correspondence](OnlineReachabilityPreservers/SteinerUnaryGraphReachFlagMachine.lean#L197)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryGraphReachFlagMachine.lean#L161)
· [Exact native reachability execution](OnlineReachabilityPreservers/SteinerUnaryGraphReachFlagMachine.lean#L207).

The reusable reachability program reads one directed query from a queue,
frames that query with the saved graph, and returns one truth bit. The
original graph and the rest of the queue stay available for later checks.

[Reusable native reachability query](OnlineReachabilityPreservers/SteinerUnaryGraphReachRowMachine.lean#L75)
· [Return state with the exact retained words](OnlineReachabilityPreservers/SteinerUnaryGraphReachRowMachine.lean#L100)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryGraphReachRowMachine.lean#L193)
· [Exact native row execution](OnlineReachabilityPreservers/SteinerUnaryGraphReachRowMachine.lean#L197).

The native reachability batch reuses one saved graph for a whole list of
queries. It returns one flag per query in the original order, including
repeated queries and reachable zero-edge demands. The saved graph and the
word following the query delimiter are retained.

[Native reachability batch](OnlineReachabilityPreservers/SteinerUnaryGraphReachBatchMachine.lean#L87)
· [Ordered flag word](OnlineReachabilityPreservers/SteinerUnaryGraphReachBatchMachine.lean#L28)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryGraphReachBatchMachine.lean#L316)
· [Exact native batch execution](OnlineReachabilityPreservers/SteinerUnaryGraphReachBatchMachine.lean#L321).

The aligned-flag scan consumes two equal-length flag words and returns
the first position where both flags are true. Its unary code distinguishes
a selected zero rank from an absent selection. The machine clears both
flag tapes within a linear transition bound.

[Native aligned-flag scan](OnlineReachabilityPreservers/SteinerUnaryFirstAlignedFlagMachine.lean#L69)
· [Exact first position](OnlineReachabilityPreservers/SteinerUnaryFirstAlignedFlagMachine.lean#L28)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnaryFirstAlignedFlagMachine.lean#L204)
· [Exact native scan execution](OnlineReachabilityPreservers/SteinerUnaryFirstAlignedFlagMachine.lean#L208).

The outgoing-edge query for each candidate aligns with that candidate’s
reachability flag. The first position where both flags are true encodes
the least feasible successor in the supplied adjacency. The native
selection takes at most twice the vertex count plus four transitions
once both flag words have been computed.

[First qualifying rank](OnlineReachabilityPreservers/SteinerUnaryPriorityAlignment.lean#L25)
· [Exact correspondence of the two flag words](OnlineReachabilityPreservers/SteinerUnaryPriorityAlignment.lean#L46)
· [Exact native selection from those words](OnlineReachabilityPreservers/SteinerUnaryPriorityAlignment.lean#L65).

The saved adjacency program turns a list of directed queries into one
membership flag per query, in order. It uses a framed copy of the saved
adjacency for the native membership calculation and retains the original
word for future searches.

[Native saved adjacency program](OnlineReachabilityPreservers/SteinerUnarySavedArcTableMachine.lean#L91)
· [Returned adjacency and flags](OnlineReachabilityPreservers/SteinerUnarySavedArcTableMachine.lean#L116)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnarySavedArcTableMachine.lean#L212)
· [Exact native membership execution](OnlineReachabilityPreservers/SteinerUnarySavedArcTableMachine.lean#L217).

The native query generator pairs a fixed endpoint with each vertex in a
supplied rank stream. It puts the fixed endpoint first for the outgoing
arc queries or second for the reaching-candidate queries. The returned
rows keep input order and repeats, and the fixed key remains available.

[Native ordered query generator](OnlineReachabilityPreservers/SteinerUnaryPriorityQueryRowsMachine.lean#L92)
· [Exact row size](OnlineReachabilityPreservers/SteinerUnaryPriorityQueryRowsMachine.lean#L253)
· [Quadratic transition bound](OnlineReachabilityPreservers/SteinerUnaryPriorityQueryRowsMachine.lean#L274)
· [Exact native query execution](OnlineReachabilityPreservers/SteinerUnaryPriorityQueryRowsMachine.lean#L278).

The prepared successor program returns the least vertex that both has an
incoming arc from the saved source in the supplied adjacency and can
reach the fixed target in the full graph. It generates the outgoing
queries and aligns their computed membership flags with the supplied
exact reachability flags. It keeps the adjacency and source available
for the next search.

[Native prepared successor program](OnlineReachabilityPreservers/SteinerUnaryPreparedSuccessorMachine.lean#L98)
· [Input and saved output](OnlineReachabilityPreservers/SteinerUnaryPreparedSuccessorMachine.lean#L127)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryPreparedSuccessorMachine.lean#L306)
· [Exact native successor execution](OnlineReachabilityPreservers/SteinerUnaryPreparedSuccessorMachine.lean#L312).

The native priority selector looks for an eligible successor in the
already purchased adjacency first. If that search fails, it searches
all directed arcs of the graph. Its result agrees with the source-level
priority rule, and both adjacencies, the source and the prepared
candidate and reachability words remain available.

[Native old-edge-first selector](OnlineReachabilityPreservers/SteinerUnaryPreparedPriorityMachine.lean#L101)
· [Returned selection and retained words](OnlineReachabilityPreservers/SteinerUnaryPreparedPriorityMachine.lean#L139)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryPreparedPriorityMachine.lean#L308)
· [Exact native priority execution](OnlineReachabilityPreservers/SteinerUnaryPreparedPriorityMachine.lean#L312).

The target preparation program takes the original directed graph, a
target key, and the ascending vertex ranks. It builds the
candidate-to-target queries in vertex order and computes one
reachability flag per candidate, including the reflexive case at the
target. The graph and target key are preserved.

[Native target reachability preparation](OnlineReachabilityPreservers/SteinerUnaryTargetReachFlagsMachine.lean#L101)
· [Returned flags and saved graph](OnlineReachabilityPreservers/SteinerUnaryTargetReachFlagsMachine.lean#L134)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryTargetReachFlagsMachine.lean#L295)
· [Exact native target reachability](OnlineReachabilityPreservers/SteinerUnaryTargetReachFlagsMachine.lean#L301).

Before a path step, the native gate compares the current vertex with
its target. It marks success immediately on equality, including at
zero fuel. Otherwise it allows one advance if a fuel token is present
and consumes that token. The source and target keys are preserved.

[Native path gate](OnlineReachabilityPreservers/SteinerUnaryPriorityPathGateMachine.lean#L108)
· [Exact result and remaining fuel](OnlineReachabilityPreservers/SteinerUnaryPriorityPathGateMachine.lean#L142)
· [Linear bound in endpoint-key bytes](OnlineReachabilityPreservers/SteinerUnaryPriorityPathGateMachine.lean#L275)
· [Exact native gate execution](OnlineReachabilityPreservers/SteinerUnaryPriorityPathGateMachine.lean#L279).

After choosing the next vertex, the native advance updates the current
key and prepends the reversed edge encoding to the reversed path. Its
transition count depends on the two endpoint keys. The earlier path
bytes remain in place throughout the advance.

[Native path advance](OnlineReachabilityPreservers/SteinerUnaryPriorityPathAdvanceMachine.lean#L69)
· [Returned current key and path](OnlineReachabilityPreservers/SteinerUnaryPriorityPathAdvanceMachine.lean#L95)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnaryPriorityPathAdvanceMachine.lean#L121)
· [Exact native advance on vertices](OnlineReachabilityPreservers/SteinerUnaryPriorityPathAdvanceMachine.lean#L169).

The guarded priority step uses the current and target keys and the
supplied exact reaching flags. It marks that the target was reached,
stops on exhaustion or absence of an eligible successor, or advances
along the priority edge. An advance updates both the current key and
the reversed path while preserving the two graph adjacencies.

[Native guarded priority step](OnlineReachabilityPreservers/SteinerUnaryPriorityPathStepMachine.lean#L138)
· [Returned step state](OnlineReachabilityPreservers/SteinerUnaryPriorityPathStepMachine.lean#L177)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryPriorityPathStepMachine.lean#L420)
· [Exact native step execution](OnlineReachabilityPreservers/SteinerUnaryPriorityPathStepMachine.lean#L426).

With the prepared reaching flags, the native loop repeats the guarded
step until the target is reached or the search stops. It holds the
purchased adjacency fixed for the whole search. On success it returns
the exact ordered path. On failure it discards the incomplete path.

[Native bounded priority search](OnlineReachabilityPreservers/SteinerUnaryPriorityPathLoopMachine.lean#L106)
· [Exact returned path word](OnlineReachabilityPreservers/SteinerUnaryPriorityPathLoopMachine.lean#L24)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryPriorityPathLoopMachine.lean#L515)
· [Exact native path search](OnlineReachabilityPreservers/SteinerUnaryPriorityPathLoopMachine.lean#L521).

The graph path worker computes the reaching flags once for the fixed
target and passes them directly to the native priority loop. This
entry uses the supplied ascending ranks and fuel, and the full graph
in both header-bearing and bare form. It preserves those graph words
and the returned target flags and emits the exact bounded path.

[Native graph path program](OnlineReachabilityPreservers/SteinerUnaryPriorityGraphPathMachine.lean#L110)
· [Returned path and archives](OnlineReachabilityPreservers/SteinerUnaryPriorityGraphPathMachine.lean#L150)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryPriorityGraphPathMachine.lean#L309)
· [Exact native graph path execution](OnlineReachabilityPreservers/SteinerUnaryPriorityGraphPathMachine.lean#L315).

From a single full graph word, the native search derives its own bare
adjacency, ascending vertex list, and dimension-length fuel. With the
purchased adjacency and the two endpoint keys, it returns the exact
forward path of the checked least-rank implementation of Algorithm 1.
It also retains the full graph and the target preparation.

[Native single-graph path program](OnlineReachabilityPreservers/SteinerUnaryPriorityRawGraphPathMachine.lean#L116)
· [Returned path and graph data](OnlineReachabilityPreservers/SteinerUnaryPriorityRawGraphPathMachine.lean#L156)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryPriorityRawGraphPathMachine.lean#L373)
· [Exact native forward path](OnlineReachabilityPreservers/SteinerUnaryPriorityRawGraphPathMachine.lean#L378).

The native forward step runs the complete priority search with the
purchased adjacency fixed. After a successful search, it processes the
arcs in path order, prepending each missing arc. If the search returns
no path, the saved word stays intact. With a duplicate-free saved list the
resulting edge set is exactly `forwardStep`.

[Native forward purchase program](OnlineReachabilityPreservers/SteinerUnaryPriorityForwardStepMachine.lean#L114)
· [Exact source edge update](OnlineReachabilityPreservers/SteinerUnaryPriorityForwardStepMachine.lean#L162)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryPriorityForwardStepMachine.lean#L429)
· [Exact native forward step](OnlineReachabilityPreservers/SteinerUnaryPriorityForwardStepMachine.lean#L435).

The native forward replay consumes requests in arrival order and carries
its purchased adjacency into the next search. It preserves the original
graph and the data following the request divider. A duplicate-free
initial list yields an exact `forwardStep` fold on edge sets.

[Native chronological forward program](OnlineReachabilityPreservers/SteinerUnaryPriorityForwardReplayMachine.lean#L97)
· [Exact ordered edge-set replay](OnlineReachabilityPreservers/SteinerUnaryPriorityForwardReplayMachine.lean#L149)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryPriorityForwardReplayMachine.lean#L504)
· [Exact native chronological run](OnlineReachabilityPreservers/SteinerUnaryPriorityForwardReplayMachine.lean#L510).

The native backward replay reverses the graph, the saved adjacency, and
each request, then calls the forward replay. It swaps the final purchased
rows back to their original directions and restores the graph word and
request suffix. The returned set is the ordered fold of `backwardPath`
edge additions when the saved list is duplicate-free.

[Native chronological backward program](OnlineReachabilityPreservers/SteinerUnaryPriorityBackwardReplayMachine.lean#L206)
· [Exact backward edge replay](OnlineReachabilityPreservers/SteinerUnaryPriorityBackwardReplayMachine.lean#L65)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryPriorityBackwardReplayMachine.lean#L535)
· [Exact native backward run](OnlineReachabilityPreservers/SteinerUnaryPriorityBackwardReplayMachine.lean#L540).

The quotient framer reads the dimension from the reversed original graph
archive and combines it with the bare quotient adjacency. It retains both
input tapes and returns both the header-bearing quotient and the bare
original adjacency needed by later workers.

[Native quotient framer](OnlineReachabilityPreservers/SteinerUnarySccQuotientFrameMachine.lean#L65)
· [Returned graph words](OnlineReachabilityPreservers/SteinerUnarySccQuotientFrameMachine.lean#L97)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnarySccQuotientFrameMachine.lean#L177)
· [Exact native framing](OnlineReachabilityPreservers/SteinerUnarySccQuotientFrameMachine.lean#L180).

The native demand projection reuses the component table for all requests.
The output is the directed demand list with each endpoint replaced by its
component label. The worker keeps the original order, repeated requests,
and same-component requests as diagonal pairs. It also retains the table,
following data, and the reversed original-and-projected records.

[Native ordered demand projection](OnlineReachabilityPreservers/SteinerUnarySccDemandProjectionMachine.lean#L98)
· [Exact projected demand list](OnlineReachabilityPreservers/SteinerUnarySccDemandProjectionMachine.lean#L140)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnarySccDemandProjectionMachine.lean#L348)
· [Exact native projection run](OnlineReachabilityPreservers/SteinerUnarySccDemandProjectionMachine.lean#L353).

One native run starts from the original graph and the original demand
list. It computes the condensation, frames it with the original vertex
dimension, and projects the demands through the same component table.
It returns both graph words, the bare ordered quotient demands, and
the crossing, label, and projection archives.

[Native original-graph demand preparation](OnlineReachabilityPreservers/SteinerUnarySccDemandReadyMachine.lean#L96)
· [Exact graph and demand outputs](OnlineReachabilityPreservers/SteinerUnarySccDemandReadyMachine.lean#L132)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnarySccDemandReadyMachine.lean#L320)
· [Native preparation from the original input](OnlineReachabilityPreservers/SteinerUnarySccDemandReadyMachine.lean#L326).

The native quotient replay starts with the original graph and original
requests. After computing the shared quotient and projecting the demand
stream, it runs either priority algorithm in order. The returned set is
exactly `forwardRun` or `backwardRun` on the projected demands. It
preserves every projected reachability demand in the quotient and keeps
the graph and request archives for lifting and connectors.

[Native replay on the computed quotient](OnlineReachabilityPreservers/SteinerUnarySccDemandReplayMachine.lean#L185)
· [Exact forward and backward edge sets](OnlineReachabilityPreservers/SteinerUnarySccDemandReplayMachine.lean#L27)
· [Preservation in the quotient](OnlineReachabilityPreservers/SteinerUnarySccDemandReplayMachine.lean#L48)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnarySccDemandReplayMachine.lean#L442)
· [Exact native quotient replay](OnlineReachabilityPreservers/SteinerUnarySccDemandReplayMachine.lean#L449).

The native preserver returns purchased edges of the original graph. It
lifts the selected quotient edges to the least representatives in the
original directions and adds both connector families from the same
component table. The empty request list purchases no edges. Both
priority choices preserve reachability on every original request, with
at most two additional edges per original vertex beyond the quotient
edge count. Extending a revealed prefix only adds to the returned edge
set.

[Native original-graph preserver](OnlineReachabilityPreservers/SteinerUnarySccPreserverMachine.lean#L286)
· [Exact lifted edge set](OnlineReachabilityPreservers/SteinerUnarySccPreserverMachine.lean#L40)
· [Online prefix guarantee](OnlineReachabilityPreservers/SteinerUnarySccPreserverMachine.lean#L52)
· [Original reachability and connector budget](OnlineReachabilityPreservers/SteinerUnarySccPreserverMachine.lean#L61)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnarySccPreserverMachine.lean#L646)
· [Exact native original-graph execution](OnlineReachabilityPreservers/SteinerUnarySccPreserverMachine.lean#L716).

The native source-restricted replay transposes the original graph and
requests before running the sink-restricted algorithm. It reverses the
returned edges into the original directions. The entire computation,
including crossing-edge choices and connectors, agrees with the
`sourcePreserver` used to purchase hub-to-target paths in Section 5.

[Native source-restricted algorithm](OnlineReachabilityPreservers/SteinerUnarySccSourceMachine.lean#L146)
· [Exact source-preserver edge set](OnlineReachabilityPreservers/SteinerUnarySccSourceMachine.lean#L22)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnarySccSourceMachine.lean#L407)
· [Exact native source-restricted execution](OnlineReachabilityPreservers/SteinerUnarySccSourceMachine.lean#L413).

The output on tape seventy represents the returned graph in original
directions. The native forward graph attains both rates in Theorem 1.
The forward and transpose-based runs satisfy the sink- and source-restricted
bounds in Theorem 2, respectively. The cumulative transition bound counts one run on the empty
prefix and one after every arrival. It is polynomial in the original
vertex count, arc-row count and request count.

[Exact forward output](OnlineReachabilityPreservers/SteinerUnarySccNativePrefixes.lean#L109)
· [Exact source output](OnlineReachabilityPreservers/SteinerUnarySccNativePrefixes.lean#L116)
· [Theorem 1 sharp rate](OnlineReachabilityPreservers/SteinerUnarySccNativePrefixes.lean#L124)
· [Theorem 1 rounded rate](OnlineReachabilityPreservers/SteinerUnarySccNativePrefixes.lean#L146)
· [Theorem 2 sink rate](OnlineReachabilityPreservers/SteinerUnarySccNativePrefixes.lean#L161)
· [Theorem 2 source rate](OnlineReachabilityPreservers/SteinerUnarySccNativePrefixes.lean#L171)
· [Cumulative native work](OnlineReachabilityPreservers/SteinerUnarySccNativePrefixes.lean#L85).

For a late decision that hits a sampled hub, the leg formatter reads
that hub and the original request, retaining both inputs. It emits the
source-to-hub and hub-to-target requests on separate tapes in their
original directions. A thin, missed-thick, or absent decision emits no
hub legs. The emitted requests agree with the Section 5 definition for
one hit.

[Native hub leg formatter](OnlineReachabilityPreservers/SteinerUnaryLateHubLegsMachine.lean#L98)
· [Section 5 correspondence](OnlineReachabilityPreservers/SteinerUnaryLateHubLegsMachine.lean#L28)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnaryLateHubLegsMachine.lean#L237)
· [Exact native hub leg execution](OnlineReachabilityPreservers/SteinerUnaryLateHubLegsMachine.lean#L297).

The hub purchase program runs both endpoint-restricted preservers on
the original graph and the two supplied chronological leg lists. Its
joined edge list represents exactly `hubPreserver` when the inputs
are the incoming and outgoing projections of the admitted hits.
The graph archive and the joined purchases are returned on separate
tapes for reachability checks.

[Native hub purchase program](OnlineReachabilityPreservers/SteinerUnaryLateHubPurchaseMachine.lean#L131)
· [Exact Section 5 hub edge set](OnlineReachabilityPreservers/SteinerUnaryLateHubPurchaseMachine.lean#L24)
· [Joined output and graph archive](OnlineReachabilityPreservers/SteinerUnaryLateHubPurchaseMachine.lean#L419)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryLateHubPurchaseMachine.lean#L462)
· [Exact native hub purchases](OnlineReachabilityPreservers/SteinerUnaryLateHubPurchaseMachine.lean#L468).

The hub coverage program checks directed queries against the purchased
rows at the original graph's dimension. It preserves the reversed graph
archive and the purchases and returns one flag per query in arrival
order. With the two admitted-hit projections as input to the purchase
program, the flag agrees with the coverage test in Section 5.

[Native hub coverage program](OnlineReachabilityPreservers/SteinerUnaryLateHubCoverageMachine.lean#L83)
· [Exact Section 5 coverage flag](OnlineReachabilityPreservers/SteinerUnaryLateHubCoverageMachine.lean#L18)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryLateHubCoverageMachine.lean#L210)
· [Exact native coverage execution](OnlineReachabilityPreservers/SteinerUnaryLateHubCoverageMachine.lean#L214).

The prior-purchase program takes the original graph, the admitted hub
leg histories, and a directed query list. It passes the purchases it
just computed to the coverage program and returns the flags with the
purchase archive. With the two actual admitted-hit histories, the
query is checked against exactly the current hub preserver.

[Native prior-purchase query program](OnlineReachabilityPreservers/SteinerUnaryLateHubPriorMachine.lean#L79)
· [Returned coverage flag tape](OnlineReachabilityPreservers/SteinerUnaryLateHubPriorMachine.lean#L226)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryLateHubPriorMachine.lean#L355)
· [Exact native coverage after purchases](OnlineReachabilityPreservers/SteinerUnaryLateHubPriorMachine.lean#L368).

A true coverage flag suppresses both hub-leg additions. When the flag
is false, the same formatter emits the two legs of a hit and no legs
for the other modes. The phase correspondence identifies exactly the
two append operations after the early quota in Section 5.

[Native coverage-gated hub admission](OnlineReachabilityPreservers/SteinerUnaryLateHubAdmissionMachine.lean#L101)
· [Exact phase append rule](OnlineReachabilityPreservers/SteinerUnaryLateHubAdmissionMachine.lean#L20)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnaryLateHubAdmissionMachine.lean#L190)
· [Exact native admission execution](OnlineReachabilityPreservers/SteinerUnaryLateHubAdmissionMachine.lean#L193).

The one-request hub program converts the original request archive
into the query for the previous hub purchases. It passes that exact
coverage flag to the admission gate, returns the two new leg lists,
and preserves the previous purchases and original router data.

[Native single-request hub step](OnlineReachabilityPreservers/SteinerUnaryLateHubStepMachine.lean#L87)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryLateHubStepMachine.lean#L417)
· [Exact added leg lists](OnlineReachabilityPreservers/SteinerUnaryLateHubStepMachine.lean#L438)
· [Exact execution with prior coverage](OnlineReachabilityPreservers/SteinerUnaryLateHubStepMachine.lean#L455).

Two chronological leg lists suffice to replay subsequent hub admissions.
For each request, compute coverage from the preservers on those lists
and append the newly admitted incoming and outgoing legs. After the
early quota, replaying any revealed suffix gives the same projected
history as running the Section 5 phase rule on that suffix.

[Exact one-request history update](OnlineReachabilityPreservers/SteinerLateHubLegReplay.lean#L37)
· [Exact replay over a revealed suffix](OnlineReachabilityPreservers/SteinerLateHubLegReplay.lean#L55).

The original-input hub step takes one graph, a finite seed tape, one
revealed request, and the earlier incoming and outgoing leg histories.
The native router computes the next decision, and its live original
graph and request feed the prior coverage and admission workers.
Both leg additions, the seed status and decoded payload, and the
original decision archives are returned.

[Native original-input hub step](OnlineReachabilityPreservers/SteinerUnaryOriginalLateHubStepMachine.lean#L99)
· [Exact returned leg additions](OnlineReachabilityPreservers/SteinerUnaryOriginalLateHubStepMachine.lean#L444)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryOriginalLateHubStepMachine.lean#L428)
· [Exact native execution from the original input](OnlineReachabilityPreservers/SteinerUnaryOriginalLateHubStepMachine.lean#L460).

The native late-request framer opens one row of the chronological
request queue and copies the saved reversed graph-and-seed frame into
the exact original-decision input. It retains the remaining queue and
the saved frame. The transition count is linear in the graph, seed and
current request sizes.

[Native late-request framer](OnlineReachabilityPreservers/SteinerUnaryLateHubFrameMachine.lean#L96)
· [Exact saved seed format](OnlineReachabilityPreservers/SteinerUnaryLateHubFrameMachine.lean#L28)
· [Empty-queue execution](OnlineReachabilityPreservers/SteinerUnaryLateHubFrameMachine.lean#L157)
· [Exact next-request execution and linear bound](OnlineReachabilityPreservers/SteinerUnaryLateHubFrameMachine.lean#L208).

The native hub replay uses the original graph and finite tape to
frame each request in turn. It updates both admitted-leg histories
using the live admission step, including its prior coverage test,
and retains the shared graph-and-seed frame. With a successfully
decoded tape and the early quota already reached, both histories
agree with the Section 5 phase rule at every prefix. The clock
is polynomial in the input frame length at fixed height.

[Native chronological hub replay](OnlineReachabilityPreservers/SteinerUnaryLateHubReplayMachine.lean#L141)
· [History length bound](OnlineReachabilityPreservers/SteinerUnaryLateHubReplayMachine.lean#L661)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryLateHubReplayMachine.lean#L738)
· [Exact native replay](OnlineReachabilityPreservers/SteinerUnaryLateHubReplayMachine.lean#L743)
· [Section 5 correspondence](OnlineReachabilityPreservers/SteinerUnaryLateHubReplayMachine.lean#L770).

Starting with a saved original graph and finite tape, the native
purchase worker runs the entire late hub replay on the revealed
suffix and its two supplied prior leg histories. It uses the live
updated histories and the original graph for both orientations of
the purchase algorithm. It concatenates both orientations’ original
edge rows in polynomial time at fixed height. After the early quota
and successful seed decoding, the set of returned edges agrees with
the Section 5 hub preserver.

[Native hub replay and purchase program](OnlineReachabilityPreservers/SteinerUnaryLateHubReplayPurchaseMachine.lean#L140)
· [Section 5 hub-preserver correspondence](OnlineReachabilityPreservers/SteinerUnaryLateHubReplayPurchaseMachine.lean#L178)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryLateHubReplayPurchaseMachine.lean#L501)
· [Exact purchased rows](OnlineReachabilityPreservers/SteinerUnaryLateHubReplayPurchaseMachine.lean#L518)
· [Exact native chronological purchase execution](OnlineReachabilityPreservers/SteinerUnaryLateHubReplayPurchaseMachine.lean#L532).

The native thin candidate gate reads the supplied late reply and
reversed original request. It emits the original directed row when
the two endpoints differ and the reply reports either no-hit mode,
including a missed thick interval. It retains the reply and request
archive. Its transition bound is linear in the encoded request length.
For the route computed by the phase rule after the early quota, the
candidate is appended only when absent from the preceding thin history.

[Native thin candidate gate](OnlineReachabilityPreservers/SteinerUnaryLateThinCandidateMachine.lean#L131)
· [Source phase correspondence with the history test](OnlineReachabilityPreservers/SteinerUnaryLateThinCandidateMachine.lean#L28)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnaryLateThinCandidateMachine.lean#L327)
· [Exact native candidate execution](OnlineReachabilityPreservers/SteinerUnaryLateThinCandidateMachine.lean#L330).

The thin history replay uses the same finite tape to obtain each
late candidate. The replay specification follows the existing native
worker’s membership and insertion order on a newest-first history,
with each original directed row intact.
The chronological projection appends each eligible request that
is new to the history. The candidate stream uses at most as many
bytes as the supplied request stream. After the early quota and
successful seed decoding, the chronological result agrees with
the Section 5 thin trace at every revealed prefix.

[Duplicate-aware thin history replay](OnlineReachabilityPreservers/SteinerLateThinReplay.lean#L17)
· [Candidate stream length bound](OnlineReachabilityPreservers/SteinerLateThinReplay.lean#L26)
· [Exact update for one request](OnlineReachabilityPreservers/SteinerLateThinReplay.lean#L66)
· [Section 5 chronology correspondence](OnlineReachabilityPreservers/SteinerLateThinReplay.lean#L92).

The original-input thin candidate machine starts with the graph,
finite seed tape and one original request. Its live routing reply
and original request archive feed the native candidate gate. It
returns the exact bare directed row or the empty word on tape 64
and preserves the original decision archives. The composed clock
is polynomial in the framed original input length at fixed height.

[Native original-input thin candidate program](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinCandidateMachine.lean#L80)
· [Exact returned row](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinCandidateMachine.lean#L290)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinCandidateMachine.lean#L302)
· [Exact native execution from the original input](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinCandidateMachine.lean#L306).

The native thin history update feeds the live candidate from one
original request into the membership and insertion worker. A new
candidate extends the supplied newest-first history by one directed
row. A candidate already present and an empty candidate leave the
history unchanged. The proof bounds both the byte growth and the
polynomial transition count for the original input and history at fixed height.

[Native original-input thin history update](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinInsertionMachine.lean#L101)
· [Exact insertion specification](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinInsertionMachine.lean#L133)
· [History byte growth bound](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinInsertionMachine.lean#L401)
· [Exact returned history](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinInsertionMachine.lean#L420)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinInsertionMachine.lean#L437)
· [Exact native execution](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinInsertionMachine.lean#L441).

The native thin replay reads the chronological request queue one row
at a time. It keeps the shared original graph and finite seed, feeds
each request to the live history update, and clears the decision
tapes before the next reveal. The returned rows follow the proven
thin history in newest-first order, with each original directed row
intact. The polynomial clock measures the saved frame, queue and
supplied history lengths at fixed height.

[Native chronological thin history replay](OnlineReachabilityPreservers/SteinerUnaryLateThinReplayMachine.lean#L100)
· [Returned seed and history frame](OnlineReachabilityPreservers/SteinerUnaryLateThinReplayMachine.lean#L130)
· [Polynomial transition bound](OnlineReachabilityPreservers/SteinerUnaryLateThinReplayMachine.lean#L540)
· [Exact native chronological execution](OnlineReachabilityPreservers/SteinerUnaryLateThinReplayMachine.lean#L544)
· [Section 5 correspondence after decoding and the early quota](OnlineReachabilityPreservers/SteinerLateThinReplay.lean#L92).

A native row-order reversal turns the saved newest-first thin history
into the chronological stream for the fractional worker. It keeps both
endpoints of each directed request in place and leaves a supplied
continuation intact. The bound is linear in the encoded history length.

[Native row reversal](OnlineReachabilityPreservers/SteinerUnaryReverseCutRowsMachine.lean#L62)
· [Exact framed execution and linear bound](OnlineReachabilityPreservers/SteinerUnaryReverseCutRowsMachine.lean#L202)
· [Exact chronological output on a bare input](OnlineReachabilityPreservers/SteinerUnaryReverseCutRowsMachine.lean#L211).

Given a prepared cache reply with a decoded seed, the native thin-cache
reader archives the original graph, early samples, and hub fields and
leaves the keyed rows and following tape on the live stack. On either
finite-tape shortage it retains the original graph, canonical keys, and
any unread external bits and returns the distinct shortage tag.

[Native thin-cache reader](OnlineReachabilityPreservers/SteinerUnaryThinCacheFieldsMachine.lean#L78)
· [Exact decoded layout](OnlineReachabilityPreservers/SteinerUnaryThinCacheFieldsMachine.lean#L238)
· [Exact finite-tape shortage layouts](OnlineReachabilityPreservers/SteinerUnaryThinCacheFieldsMachine.lean#L269).

The native thin-sample converter reads each paired row from the live
cache. It writes the original endpoints and the threshold's low-first
binary digits in the exact rounding encoding. A separate archive
retains the canonical original arc keys. Both archives are byte-reversed
and the trailing cache word is preserved.

[Native thin-sample converter](OnlineReachabilityPreservers/SteinerUnaryThinCacheSamplesMachine.lean#L108)
· [Exact execution with a supplied suffix](OnlineReachabilityPreservers/SteinerUnaryThinCacheSamplesMachine.lean#L386)
· [Canonical rounding samples](OnlineReachabilityPreservers/SteinerUnaryThinCacheSamplesMachine.lean#L411)
· [Canonical bare arc keys](OnlineReachabilityPreservers/SteinerUnaryThinCacheSamplesMachine.lean#L435).

The canonical prepared thin trace uses one zero cell per ordered vertex
pair and a separate list of original directed supply arcs. Its final
fractional loads agree with the formal Section 5 thin cover on feasible
chronological requests. For any encoded load table, the canonical
decoded samples give the exact rounded arc set and reachability miss
flag used by the mathematical algorithm.

[Initial zero-table representation](OnlineReachabilityPreservers/SteinerUnaryCanonicalThinTrace.lean#L14)
· [Exact prepared trace for the canonical graph](OnlineReachabilityPreservers/SteinerUnaryCanonicalThinTrace.lean#L32)
· [Fractional load correspondence](OnlineReachabilityPreservers/SteinerUnaryCanonicalThinTrace.lean#L73)
· [Rounded arc-set correspondence](OnlineReachabilityPreservers/SteinerUnaryCanonicalThinTrace.lean#L113)
· [Exact miss flag](OnlineReachabilityPreservers/SteinerUnaryCanonicalThinTrace.lean#L134).

Given the unary cell count and bit width, the native table writer makes
one zero cell template and copies it for each cell. The output contains
the exact zero digits and delimiter of every cell, including at width
zero. The bound charges the template and every copied symbol, and the
output suffix is preserved.

[Native zero-cell writer](OnlineReachabilityPreservers/SteinerUnaryThinZeroTableMachine.lean#L61)
· [Exact initial table encoding](OnlineReachabilityPreservers/SteinerUnaryThinZeroTableMachine.lean#L171)
· [Framed execution and transition bound](OnlineReachabilityPreservers/SteinerUnaryThinZeroTableMachine.lean#L185).

The native thin-cache stage passes the parser's live keyed rows directly
to the sample converter on a decoded reply. It returns the original
graph, early and hub archives, both new sample and key archives, and
the following tape. The two shortage branches return their precise
status and preserve the existing archives.

[Native parser-to-converter stage](OnlineReachabilityPreservers/SteinerUnaryThinCachePacketMachine.lean#L85)
· [Exact ready transition](OnlineReachabilityPreservers/SteinerUnaryThinCachePacketMachine.lean#L246)
· [Exact shortage transitions](OnlineReachabilityPreservers/SteinerUnaryThinCachePacketMachine.lean#L283).

The native origin worker starts with the original graph and finite bit
tape. It runs the graph-to-cache initializer and feeds its actual
output to the thin-cache stage. Its accepted branch keeps the original
graph, early samples, and hub archives alongside the unread tape fields.
The low-first rounding samples and canonical arc keys are stored in
separate byte-reversed archives. The sampler and decoder shortage
branches return their respective exact layouts. The clock is polynomial
at fixed height.

[Native cache from the original input](OnlineReachabilityPreservers/SteinerUnaryThinCacheOriginMachine.lean#L60)
· [Polynomial clock](OnlineReachabilityPreservers/SteinerUnaryThinCacheOriginMachine.lean#L150)
· [Exact decoded cache](OnlineReachabilityPreservers/SteinerUnaryThinCacheOriginMachine.lean#L200)
· [Exact sampling shortage](OnlineReachabilityPreservers/SteinerUnaryThinCacheOriginMachine.lean#L228)
· [Exact decoding shortage](OnlineReachabilityPreservers/SteinerUnaryThinCacheOriginMachine.lean#L243).

Given the unary thickness threshold and the original dimension's
low-first binary word, the native rounding worker computes the exact
factor used by the formal Section 5 algorithm. Its clock is linear in
the unary threshold and dimension bit length. The zero dimension
still contributes four to the factor.

[Native rounding factor](OnlineReachabilityPreservers/SteinerUnaryThinFactorMachine.lean#L59)
· [Exact supplied-field interface](OnlineReachabilityPreservers/SteinerUnaryThinFactorMachine.lean#L92)
· [Framed execution and transition bound](OnlineReachabilityPreservers/SteinerUnaryThinFactorMachine.lean#L190).

The dense initial table takes the two unary graph counts. It squares
the vertex count with the native product worker and feeds the live
result to the zero-cell writer. The output has one cell for each of
the \(n^2\) ordered pairs, each holding \(m+1\) zero bits before its
delimiter. The transition bound is cubic in a common size bound for
the two counts.

[Dense zero-load machine](OnlineReachabilityPreservers/SteinerUnaryThinDenseZeroMachine.lean#L109)
· [Exact table output](OnlineReachabilityPreservers/SteinerUnaryThinDenseZeroMachine.lean#L221)
· [Polynomial clock from both counts](OnlineReachabilityPreservers/SteinerUnaryThinDenseZeroMachine.lean#L260)
· [Exact native square-to-table execution](OnlineReachabilityPreservers/SteinerUnaryThinDenseZeroMachine.lean#L268).

From the two byte-reversed cache fields, the native graph reader
restores the original graph and the canonical arc order. It reads the
vertex count from the original header and adds one tally for each pair
of endpoint delimiters among the canonical keys. Repeated original
rows stay in the graph word and contribute only once to the distinct
arc count. The following tape field is preserved.

[Native graph field reader](OnlineReachabilityPreservers/SteinerUnaryThinGraphFieldsMachine.lean#L64)
· [Exact linear clock](OnlineReachabilityPreservers/SteinerUnaryThinGraphFieldsMachine.lean#L258)
· [Exact vertex and arc counts](OnlineReachabilityPreservers/SteinerUnaryThinGraphFieldsMachine.lean#L261)
· [Use the actual canonical cache keys](OnlineReachabilityPreservers/SteinerUnaryThinGraphFieldsMachine.lean#L303).

Each thin demand packet consists of two fragments drawn from one set of
graph, key, binary parameter, and rounding-sample fields. Lean proves
that the layout gives the exact encoded fragments for a single request
and the exact sequence of fragments for a chronological trace.

[Shared field layout](OnlineReachabilityPreservers/SteinerUnaryThinTraceLayout.lean#L20)
· [Exact request fragments](OnlineReachabilityPreservers/SteinerUnaryThinTraceLayout.lean#L103)
· [Exact chronological framing](OnlineReachabilityPreservers/SteinerUnaryThinTraceLayout.lean#L130).

The native packet writer takes the nine reversed field words for one
revealed demand. It emits the exact two marked solver fragments in
their forward order. The writer restores each field to its original
tape and leaves any bytes following the packet in place. The transition
bound is linear in the written packet length.

[Native packet writer](OnlineReachabilityPreservers/SteinerUnaryThinPacketWriterMachine.lean#L76)
· [Framed native execution](OnlineReachabilityPreservers/SteinerUnaryThinPacketWriterMachine.lean#L241)
· [Exact solver-ready packet](OnlineReachabilityPreservers/SteinerUnaryThinPacketWriterMachine.lean#L256).

Given the two unary graph counts, the native numeric worker computes
the thickness threshold and low-first binary vertex count. It uses those
results to write the exact rounding factor and converts the distinct-arc
count into the binary capacity ceiling. It keeps both original counts and
the unrelated continuation field.

[Native numeric worker](OnlineReachabilityPreservers/SteinerUnaryThinNumericFieldsMachine.lean#L135)
· [Exact output words](OnlineReachabilityPreservers/SteinerUnaryThinNumericFieldsMachine.lean#L159)
· [Composed execution and transition bound](OnlineReachabilityPreservers/SteinerUnaryThinNumericFieldsMachine.lean#L300).

The native solver handles one framed thin request using the live load
table left by the preceding request. It writes back the updated table
in reverse byte order and prepends the byte-reversed service record to
the saved archive. The polynomial clock depends on the framed current
request and load table.

[Native live solver](OnlineReachabilityPreservers/SteinerUnaryThinLiveSolveMachine.lean#L90)
· [Exact result and preservation of prior records](OnlineReachabilityPreservers/SteinerUnaryThinLiveSolveMachine.lean#L244)
· [Current-input polynomial](OnlineReachabilityPreservers/SteinerUnaryThinLiveSolveMachine.lean#L233).

The native one-request composition passes the packet from the field
writer directly to the solver. Its result gives the updated load table,
the new service record, and the restored shared fields. The endpoint
tapes can be cleared independently before the next request.

[Native writer-to-solver program](OnlineReachabilityPreservers/SteinerUnaryThinPacketServeMachine.lean#L68)
· [Exact one-request execution](OnlineReachabilityPreservers/SteinerUnaryThinPacketServeMachine.lean#L232)
· [Endpoint tape handoff](OnlineReachabilityPreservers/SteinerUnaryThinPacketServeMachine.lean#L329)
· [Shared tape layout](OnlineReachabilityPreservers/SteinerUnaryThinPacketServeMachine.lean#L348).

From the same unary vertex and distinct-arc counts, the native dense
input worker writes the zero-load table and its keys in increasing
source-then-target order. It preserves both counts. The transition
bound is polynomial in the two supplied dimensions.

[Native dense input machine](OnlineReachabilityPreservers/SteinerUnaryThinDenseInputsMachine.lean#L109)
· [Composed execution and transition bound](OnlineReachabilityPreservers/SteinerUnaryThinDenseInputsMachine.lean#L222)
· [Exact paired table and keys](OnlineReachabilityPreservers/SteinerUnaryThinDenseInputsMachine.lean#L251).

The native queue reader consumes just the first directed request. It
stores the source and target on separate reversed tapes in the packet
writer's exact encoding. The later queue and any independently saved
word stay in place. An empty queue tape returns in one transition.

[Native one-request queue reader](OnlineReachabilityPreservers/SteinerUnaryThinQueueFrameMachine.lean#L50)
· [Exact empty-queue execution](OnlineReachabilityPreservers/SteinerUnaryThinQueueFrameMachine.lean#L123)
· [Exact first-row execution](OnlineReachabilityPreservers/SteinerUnaryThinQueueFrameMachine.lean#L151)
· [Endpoint correspondence to the packet writer](OnlineReachabilityPreservers/SteinerUnaryThinQueueFrameMachine.lean#L168).

The native queue program serves one revealed request and returns to a
boundary with the new load table and service archive. It clears the two
endpoint tapes before that boundary. The remaining queue is preserved
through the current request. Repetition gives the exact chronological
fractional fold and service records. The uniform polynomial uses the
vertex count plus the length of the fully framed trace encoding.

[Native queue program](OnlineReachabilityPreservers/SteinerUnaryThinQueueStepMachine.lean#L77)
· [Exact one-reveal transition](OnlineReachabilityPreservers/SteinerUnaryThinQueueStepMachine.lean#L333)
· [Exact chronological execution](OnlineReachabilityPreservers/SteinerUnaryThinQueueTraceMachine.lean#L130)
· [Uniform transition polynomial](OnlineReachabilityPreservers/SteinerUnaryThinQueueTraceMachine.lean#L58).

From the original graph and finite tape, the native initializer supplies
the graph, canonical arc keys, and rounding samples for the thin solver.
It also returns the exact vertex and distinct-arc counts on separate
tapes. The two seed-shortage cases preserve their corresponding cache
replies.

[Accepted original-input execution](OnlineReachabilityPreservers/SteinerUnaryThinCacheDimensionsMachine.lean#L265)
· [Exact original counts](OnlineReachabilityPreservers/SteinerUnaryThinCacheDimensionsMachine.lean#L355)
· [Exact graph, sample, and key fields](OnlineReachabilityPreservers/SteinerUnaryThinCacheDimensionsMachine.lean#L371)
· [Sample shortage](OnlineReachabilityPreservers/SteinerUnaryThinCacheDimensionsMachine.lean#L304)
· [Decoder shortage](OnlineReachabilityPreservers/SteinerUnaryThinCacheDimensionsMachine.lean#L319).

The two parameter routines share the live graph counts. They return
the rounding factor, capacity ceiling, zero-load table, and ordered
pair keys. The original graph and finite tape feed this stage through
the accepted cache directly. Both shortage replies return before the
parameter routines start.

[Shared count execution](OnlineReachabilityPreservers/SteinerUnaryThinParametersMachine.lean#L188)
· [Exact parameter words](OnlineReachabilityPreservers/SteinerUnaryThinParametersMachine.lean#L214)
· [Original-input parameter execution](OnlineReachabilityPreservers/SteinerUnaryThinOriginalParametersMachine.lean#L334)
· [Original-input polynomial clock](OnlineReachabilityPreservers/SteinerUnaryThinOriginalParametersMachine.lean#L217)
· [Sampling shortage](OnlineReachabilityPreservers/SteinerUnaryThinOriginalParametersMachine.lean#L349)
· [Decoder shortage](OnlineReachabilityPreservers/SteinerUnaryThinOriginalParametersMachine.lean#L365).

The native startup archives five words in reverse byte order for the
reveal program and restores the original copies. Together with the two
unary counts and reversed sample stream, those archives give every
shared field and the initial table. The startup theorem derives them
from the original graph and accepted finite tape.

[Five native archive copies](OnlineReachabilityPreservers/SteinerUnaryThinStartupArchiveMachine.lean#L159)
· [Native original-input startup](OnlineReachabilityPreservers/SteinerUnaryThinOriginalStartupMachine.lean#L173)
· [Exact shared fields and table](OnlineReachabilityPreservers/SteinerUnaryThinOriginalStartupFields.lean#L53)
· [Accepted finite-tape execution](OnlineReachabilityPreservers/SteinerUnaryThinOriginalStartupFields.lean#L103).

The original graph and finite seed now feed the chronological thin
worker. Given a sequence of already selected thin requests, one native
run returns the exact service records and final load table, in
polynomial time in the graph, seed, and request encoding lengths
at fixed height. For feasible requests the table represents the fractional loads of
the Section 5 controller and satisfies its load cap. In either
seed-shortage case, the worker preserves the supplied request queue
and record archive.

[Native request replay](OnlineReachabilityPreservers/SteinerUnaryThinOriginalReplayMachine.lean#L105)
· [Exact successful mounting](OnlineReachabilityPreservers/SteinerUnaryThinOriginalReplayCorrect.lean#L148)
· [Polynomial source clock](OnlineReachabilityPreservers/SteinerUnaryThinOriginalReplayClock.lean#L187)
· [Exact service archive and load table](OnlineReachabilityPreservers/SteinerUnaryThinOriginalPhase.lean#L62)
· [Correspondence to Section 5 loads](OnlineReachabilityPreservers/SteinerUnaryThinOriginalPhase.lean#L83)
· [Short sample tape](OnlineReachabilityPreservers/SteinerUnaryThinOriginalReplayShortage.lean#L30)
· [Decoder failure](OnlineReachabilityPreservers/SteinerUnaryThinOriginalReplayShortage.lean#L50).

From the original input and an already revealed late prefix, the
native selector supplies the exact chronological thin requests to
the solver. The selector’s correspondence theorem starts after the
early quota, with an empty thin history and the hub sample from the
accepted tape. Replaying each prefix when it is revealed uses the
same original seed and has a polynomial total transition bound at
fixed height.

[Native late selector](OnlineReachabilityPreservers/SteinerUnaryLateThinPrefixMachine.lean#L248)
· [Exact retained input and directed rows](OnlineReachabilityPreservers/SteinerUnaryLateThinPrefixMachine.lean#L318)
· [Native selector-to-solver handoff](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinPhaseMachine.lean#L238)
· [Section 5 late trace correspondence](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinOnline.lean#L48)
· [Polynomial sum across revealed prefixes](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinOnline.lean#L27).

Each native thin service record contains the current miss bit, its
rounded directed arcs, and the cut count. The exact record alignment
keeps the direction and position of every request. For feasible thin
requests the miss bits detect precisely the Section 5 fallback event.
For a nonempty successful trace, fixed thresholds make the union of
all rounded batches equal to the final rounded graph. An empty
trace purchases the empty graph.

[Exact native record format](OnlineReachabilityPreservers/SteinerUnaryThinServiceRecordMachine.lean#L31)
· [Native one-record reader](OnlineReachabilityPreservers/SteinerUnaryThinServiceRecordMachine.lean#L157)
· [Chronological record alignment](OnlineReachabilityPreservers/SteinerUnaryThinServiceReplies.lean#L38)
· [Exact miss event](OnlineReachabilityPreservers/SteinerUnaryThinReplyRound.lean#L160)
· [Exact purchase graph](OnlineReachabilityPreservers/SteinerUnaryThinReplyRound.lean#L241).

The native record fold accumulates each service reply’s rounded
directed arcs and leaves a marker for every miss. Its transition bound
is linear in the actual serialized record stream. The final graph
worker uses the rounded stream when every request was served and
copies the supplied original graph when a miss was recorded.

[One native record update](OnlineReachabilityPreservers/SteinerUnaryThinReplyFoldMachine.lean#L217)
· [Exact chronological fold](OnlineReachabilityPreservers/SteinerUnaryThinReplyFoldReplay.lean#L110)
· [Linear transition bound](OnlineReachabilityPreservers/SteinerUnaryThinReplyFoldReplay.lean#L77)
· [Exact marker test](OnlineReachabilityPreservers/SteinerUnaryThinReplyFoldReplay.lean#L87)
· [Native graph choice](OnlineReachabilityPreservers/SteinerUnaryThinReplyChooseGraphMachine.lean#L129).

The original graph, accepted finite seed and revealed late prefix
now feed the native thin purchase worker. It copies the real service
archive into the record fold and reads the canonical original arc archive for
the fallback decision. Every retained thin request comes from the
input. For feasible incoming requests, the output tape represents
the exact graph of the formal thin controller. Running the worker on
each revealed prefix with the same seed has polynomial total cost at
fixed height.

[Actual archive and graph fields](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinPurchaseFields.lean#L74)
· [Native accepted composition](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinPurchasesMachine.lean#L397)
· [Original-input polynomial execution](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinPurchases.lean#L81)
· [Exact purchase graph on feasible input](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinPurchaseOnline.lean#L46)
· [Polynomial bound over all revealed prefixes](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinPurchaseOnline.lean#L77).

The native late hub worker now starts with the original graph and
finite seed. It reconstructs the saved seed once, consumes the
revealed late queue in order, and returns directed arc rows from
both hub orientations. With accepted seed fields, the set of those
rows is the Section 5 hub preserver after the early quota with an
empty hub history. Its transition bound is
polynomial in the encoded original input and revealed queue at
fixed height.

[Native raw-input worker](OnlineReachabilityPreservers/SteinerUnaryOriginalLateHubPurchases.lean#L64)
· [Original-input execution bound](OnlineReachabilityPreservers/SteinerUnaryOriginalLateHubPurchases.lean#L221)
· [Exact returned tape contents](OnlineReachabilityPreservers/SteinerUnaryOriginalLateHubPurchases.lean#L272)
· [Section 5 hub graph correspondence](OnlineReachabilityPreservers/SteinerUnaryOriginalLateHubPurchases.lean#L287).

The native late watcher starts with the original graph and finite
seed. It inspects each revealed request in order and records every
unhit thick request with distinct endpoints. Each reveal clears the
temporary routing tapes and leaves the saved seed unchanged. With
an accepted seed and an initially empty marker stream, the output detects
the Section 5 full-graph fallback. With no marker, the directed hub and thin
purchase rows give the exact graph at cutoff zero on the supplied
feasible late trace and shared sample.

[Native one-request flag](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThickMissMachine.lean#L199)
· [Exact fallback event](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThickMissTrace.lean#L80)
· [Chronological reveal step](OnlineReachabilityPreservers/SteinerUnaryLateThickMissReplayMachine.lean#L376)
· [Polynomial replay bound](OnlineReachabilityPreservers/SteinerUnaryLateThickMissReplay.lean#L154)
· [Native execution from the original input](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThickMissReplay.lean#L185)
· [Exact late graph from all three outputs](OnlineReachabilityPreservers/SteinerUnaryOriginalLateGraph.lean#L34).

From the original graph, finite seed and revealed arrivals, the
native early replay leaves a purchase trace and separate context
and late archives. The context reader decodes the original graph
and every supplied bit. It separates the late requests from the
saved history and converts their endpoint fields in reveal order.
The trace reader returns the last early purchase frame, or an
empty word when the trace has no entries. The combined native
configuration supplies all three fields with a polynomial transition
bound at fixed height.

[Exact early archive layout](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixFields.lean#L49)
· [Original graph and seed correspondence](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixFields.lean#L90)
· [Chronological late queue correspondence](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixFields.lean#L128)
· [Last early purchase frame](OnlineReachabilityPreservers/SteinerUnaryForestOriginalEarlyTraceLastMachine.lean#L181)
· [Combined native execution](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixReadyMachine.lean#L185)
· [Exact returned tape fields](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixReadyMachine.lean#L295).

For an accepted seed and feasible revealed requests, the early
graph and the three late outputs identify the exact complete
Section 5 graph for that prefix. After either kind of seed exhaustion,
the early trace gives the full original graph once a non-self request
arrives. A prefix with only self requests purchases the empty graph.

[Accepted early graph](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixGraph.lean#L41)
· [Seed-exhaustion graph](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixGraph.lean#L80)
· [Complete graph correspondence for an accepted seed](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixGraph.lean#L108).

The combined native late program sends the same original graph,
finite tape and chronological reveal queue to all three workers.
It retains the missed-thick marker, the directed hub rows, the
seed status and the thin purchase rows. For a feasible late prefix
on an accepted seed, the returned words describe the exact
Section 5 late graph at cutoff zero. Both seed exhaustion paths
preserve their distinct status and produce an empty thin purchase
word. One polynomial bounds the combined program for every
original finite tape at fixed height.

[Exact ordered input copies](OnlineReachabilityPreservers/SteinerUnaryLateInputCopies.lean#L222)
· [Native late execution](OnlineReachabilityPreservers/SteinerUnaryOriginalLateWorkers.lean#L601)
· [Sampled late graph correspondence](OnlineReachabilityPreservers/SteinerUnaryOriginalLateWorkers.lean#L649)
· [Sampling exhaustion](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinPurchaseFailure.lean#L58)
· [Decoder exhaustion](OnlineReachabilityPreservers/SteinerUnaryOriginalLateThinPurchaseFailure.lean#L69)
· [Polynomial execution on all finite tapes](OnlineReachabilityPreservers/SteinerUnaryOriginalLateWorkersFinite.lean#L111).

One native machine takes the original graph, finite seed and revealed
prefix. The early replay supplies the remaining distinct nonself requests
to all three late workers, which use the same graph and seed. The output
tape returns the original directed graph when an accepted seed misses a
thick request. On an accepted seed with no thick miss, the graph word
contains the final early graph and the directed late purchases. Either
seed shortage uses the early fallback, which gives the empty graph before
any nonself request and the original graph thereafter.
For feasible requests, the output word represents the exact Section 5
graph with the finite-seed fallback. At fixed height, the transition
bound is polynomial in the encoded input length and covers every finite
seed.

[Exact preserved original fields](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixPhasesMachine.lean#L374)
· [Selection from live phase fields](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixGraphSelection.lean#L398)
· [Native execution bound](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixMachine.lean#L270)
· [Exact designated output](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixMachine.lean#L304)
· [Correspondence for every finite seed](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixOutput.lean#L268).

For the original vertex set, each native output on a feasible prefix
denotes one directed edge set. Replaying revealed prefixes with one
fixed seed keeps earlier purchases and serves all revealed requests.
The sum counts a native call at the empty prefix and after each reveal.
At fixed height it is polynomial in the vertex, original arc row, bit
and reveal counts.
For a uniformly chosen budget word and a fixed feasible input trace,
the interpreted native graph has the competitive expectation in
Theorem 21.

[Unique output graph](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixOutputUnique.lean#L160)
· [Per-prefix inclusion and reachability](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixOnline.lean#L106)
· [Total native transition bound](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixInputSize.lean#L66)
· [Theorem 21 for the native output](OnlineReachabilityPreservers/SteinerUnaryOriginalPrefixOnline.lean#L193).

[Companion PaperLab](https://paperlab-online-reachability-preservers.greg-bodwin.chatgpt.site).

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
two-thirds bound for that selection rule. See [Rows and all-cutoff exclusion](OnlineReachabilityPreservers/HalfFiveLocalOppositeCliqueAudit.lean#L61) · [Four-clique](OnlineReachabilityPreservers/HalfFiveLocalOppositeCliqueAudit.lean#L65) · [Pointwise retention limit](OnlineReachabilityPreservers/HalfFiveLocalOppositeCliqueAudit.lean#L71).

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
keeps at least eleven of its sixteen incidences. See [Residual graph inclusion](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L401) · [Equivalent forest tests](OnlineReachabilityPreservers/HalfFiveAcyclicRowOppositeCleaning.lean#L423) · [Forest repair of the four-clique fixture](OnlineReachabilityPreservers/HalfFiveLocalOppositeCliqueAudit.lean#L98).

**Rows with cyclic opposite graphs.** When the unmarked row graphs have
maximum degree two, order each component along a spanning path. Choosing
two consecutive vertices out of each three and omitting the closing edge
gives a degree-one selection. In a cycle of length at least three the
floor count meets the three-fifths target except at lengths four and
seven. For residual row graphs, a square would have four consecutive
opposite links and is forbidden already by half-four exclusion. If there
are no seven-cycles, the selection gives the indexed and distinct-nonempty
half-five caps at the original averages, retaining one two-hundred-fiftieth
of the starting mass. See [Degree-two selection](OnlineReachabilityPreservers/DegreeTwoDissociation.lean#L195) · [Four-cycle exclusion](OnlineReachabilityPreservers/HalfFiveDegreeTwoRowOppositeCleaning.lean#L81) · [Indexed frozen caps](OnlineReachabilityPreservers/HalfFiveDegreeTwoRowOppositeCleaning.lean#L119) · [Literal frozen caps](OnlineReachabilityPreservers/HalfFiveDegreeTwoRowOppositeCleaning.lean#L144).
