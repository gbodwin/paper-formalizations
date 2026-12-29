# Statement map for 2103.09731v2

The pinned version is [On additive spanners in weighted graphs with local error](https://arxiv.org/pdf/2103.09731v2), 8 May 2021, 20 pages. Page numbers below count from 1. L denotes the web PDF extractor's zero-based line. This is a work list. No row is proved merely by being listed.

| Claim | Page, line | Scope and obligation |
| --- | --- | --- |
| Abstract | 1, 51 | Polynomial time asserted. The five abstract results have positive-rational polynomial operation bounds in the [explicit model](runtime.md). Real mathematical guarantees are separate |
| Definition 1 | 2, 76 | Additive upper bound on shortest distances, lower bound by edge inclusion, all, pairwise and subset demands |
| Definition 2 | 3, 112 | Error c times maximum along the selected shortest path, consistent selections permitted. Implies stretch 1+c for nonnegative c |
| Theorem 1.1 | 3, 143–145 | For all ε>0, deterministic pairwise 2+ε, O(poly(1/ε) n p^(1/3)) |
| Theorem 1.2 | 3, 143–146 | Same, 6+ε, p^(1/4) |
| Theorem 1.3 | 3, L147 and pp. 10–12, L612–779 | Pairwise 2, O(n p^(1/3)), no ε loss |
| Theorem 1.4 | 3, L148 and p. 13, L798–864 | Pairwise 4, O(n p^(2/7)), two root sets and constrained connectors |
| Theorem 1.5 | 3, L149–151 and p. 14, L865–898 | All-pairs 4, O(n^(7/5) log n), amplify on all pairs |
| Eq. 2 | 4, 201–206 | Weight relative to MST, connected positive weights, singleton needs a convention |
| Theorem 2.1 | 4, L210–211 and p. 17, L1112–1141 | Deterministic all-pairs ε, O(poly(1/ε) n) lightness |
| Theorem 2.2 | 4, L212–214 and p. 18, L1169–1220 | Deterministic all-pairs 4+ε, O(poly(1/ε) n^(2/3)) lightness |
| §2 | 5–6, 269–285 | d lightest per vertex, completion in increasing (W,distance) |
| Lemma 1 [2] | 6, 271 | m missing edges yield ≥dm/6 distinct neighbors connected in initialization by an edge ≤ W |
| §3.1 | 6–7, 286–375 | Buy first and last ℓ missing, complete, prefix/suffix/middle neighborhoods |
| Lemma 2 | 7–8, 376 | Prefix/suffix vertices and a middle neighbor yield two errors ≤2W and one drop >εW/2 |
| Lemma 3 | 8–9, 432 | Using neighbors at both ends gives errors ≤4W and same drop |
| Lemma 4 | 9, 503 | Charge dℓz improvements, d=p^(1/3), ℓ=n/p^(2/3) |
| Lemma 5 | 9–10, 563 | Charge d²ℓz, d=p^(1/4), ℓ=n/p^(3/4). Include unweighted rounding corollary |
| Lemma 6 | 10, 602 | Shortest path tree from light neighbor gives +2W |
| Lemma 7 [8] | 11–12, 672 | Remove α fraction while p>p*, geometric sum n^b p^c for c>0 plus n^a base |
| Lemma 8 | 12, 782 | Ordered attachment points and a bridge give +4W. Bridge may use an admissible detour upper bound |
| §4 | 14–15, 899–949 | Bad lightness example, scale MST to n/2, discard heavy edges, per-vertex budget d, subdivide tree |
| Lemma 9 | 15, 950 | Missing-edge endpoint neighborhoods of size Ω(√d) and Ω(ε' w) for 0<ε'≤1 |
| Lemma 10 | 15–17, 985 | Disjoint MST neighborhoods give ≥ε' z/10 distinct vertices for missing weight z |
| Lemma 11 | 17, 1086 | Endpoint errors ≤εW/2 and one drop ≥εW/4 |
| Lemma 12 | 18, 1143 | Endpoint neighbor errors ≤(2+ε)W and one drop ≥εW/4. Variable names conflict in print |
| §4.2 | 18, 1175 | First/last edge absent by tie-breaking. Charge Ω(ε√d z), budget d=n^(2/3) |
| Global error | 3, L119–120 | Global +2W need not give bounded stretch |
| Exact distance preserver | 4, L216–219 | Quadratic lightness via discarding heavy edges |
| Strictness | 4–5, L223–225 | An individual subgraph can achieve multiplicative stretch while missing the same local guarantee |
| Clique tightness | 5, L225–226 | Lightness n/2 and proper subgraphs exactly for ε ≥ 1 when n ≥ 3 |
| Small changes | 5, L253–254 | Integral unweighted costs and arbitrarily small positive weighted improvements |
| Initialization cost | 14, L900–908 | Positive-path repair with explicit d range |
| §§1,5 | 1–5, 19 | Literature tables, motivation and open questions are contextual. Complete-graph tightness needs 0<ε<1 |

## Lean correspondence

The [checked index](../verification/crosswalk.tsv) resolves the references to their defining modules. The default namespace is LocalError.Network. hitLarge and cover are in LocalError. The finite sampling calculus is in LocalError.Bernoulli. The statement inventory above describes the source. The table below records what the code actually proves. Each headline guarantee is restated independently in scripts/Contract.lean with raw graph and walk predicates.

| Item | Declarations | Scope |
| --- | --- | --- |
| Definitions 1–2 | Graph.lean, Additive, Spans, Route, Short, Network.peak, Spans.stretch | Witness-based distances with a valid finite edge set on the host vertices. The bound holds for every shortest path simultaneously |
| Theorem 1.1 | theorem11, theorem11Bounds | Rounded end purchases and ordered +2+ε completion. Also a tighter separate consequence of the +2 construction |
| Theorem 1.2 | theorem12 | All ε>0, explicit fourth-power size bound |
| Theorem 1.3 | theorem13 | Deterministic greedy cover, replacing the sampling step |
| Theorem 1.4 | theorem14 | Seventh-power size bound with two greedy endpoint covers and constrained shortest paths |
| Theorem 1.5 | theorem15 | Deterministic amplification over all pairs with exact base-2 logarithmic overhead |
| Theorem 2.1 | theorem21 | Direct weighted counting without subdivision. Every valid connected spanning subgraph is a comparator |
| Theorem 2.2 | budgetTheorem22, theorem22 | Original per-vertex budget rule and separately a capped light-edge alternative. Both use direct weighted counting |
| §2, Lemma 1 | cheapest, initLight, pack, attached_count, lemma1 | d-light initialization, direct proof of dm/6 with light edges on the walk |
| Lemma 2 | Stage.lemma2, alongTriple | Ordered decomposition with purchased ends |
| Lemma 3 | Stage.lemma3, triple | Handles attachments along the entire purchased segments |
| Lemma 4 | alongCount, chargeTwo, endWalk, prepareTwo, complete, twoBudget, completeTwo | Floor m=n/d², ceiling d=p^(1/3), even when m=0 |
| Lemma 5 | Network.charge, prepareWalk, Network.prepare, complete, sixBudget, plusSix | Floor m=n/d³, ceiling d=p^(1/4) |
| Unweighted corollary | unit_cost, roundError, unweighted | Separate +2 and +6 witnesses by rounding ε=1/2 |
| Lemma 6 | parent, Network.tree, Rooted.via, lemma6 | Rooted shortest routes with a size bound and local detour inequality. No acyclicity predicate is needed |
| Lemma 7 | lemma7 | All real c>0, 0<α≤1, real nonnegative cutoff. Arbitrary base allowance A and slack multiplier B≥0, so take A=K n^a and B=k n^b. Explicit denominator 1−(1−α)^c |
| Lemma 8 | lemma8, connector, detour, window | Ordered attachment points and a bridge whose cost is bounded by a feasible detour. This is enough for the missing-edge constrained version |
| §4 preconditioning | scale_short, scale_weight, scale_spans, prune, unit_tight | Rescaling, strict heavy-edge threshold, necessity of every unit edge for error below 1 |
| Budget initialization | afford, fundVertex, budgetInit, fundedRich | At each vertex buy the lightest still absent edges until the next purchase would exceed budget. Apply to the minimum-weight connected seed |
| Lemma 9 | ball_count, lemma9 | Unit-edge connected seed, missing incident edge at a funded vertex, w≤number of vertices. Squared bound d≤card², second bound αw≤card |
| Lemma 10 | unitPacking, lemma10 | Given the unit-edge seed, a supergraph, and a peak bound W≤number of vertices, α times total missing weight divided by 10 is at most the neighborhood cardinality |
| Lemma 11 | Stage.lemma11 | Both errors and a strict drop, also for disconnected old pairs |
| Lemma 12 | Stage.lemma12 | Corrected endpoints as shown in Figure 5. The general stage theorem also gives the stronger 2+ε/2 error |
| §4.2 counting | trim, ball_mass, packMass, massCharge, lightStep, lightComplete, lightBound | Direct mass proof avoids the subdivision transfer and uses exposed edges after trimming |
| §§3.2–3.3 sampling | Bernoulli.count, mean, accepted, miss, Bernoulli.sample | Uniform finite functions, independent coordinate choices, clipped rates and rejection at a raised cap |
| Theorem 1.3 sampling | trialTwo, Trial.slack, sampledTwo, sampled13 | Repaired one-round failure and amplified pairwise bound |
| Theorem 1.4 sampling | trialFour, sampleRound, sampledFour, sampled14 | Shared second sample and admissible constrained connectors |
| Theorem 1.5 sampling | Trial.repeatBound, sampledAll, sampled15 | Independent accepted repetitions and finite all-pairs failure bound |
| §4.1 subdivision | Split.net, Split.expand, Split.collapse, regularSplit, subdivision, scaledSubdivision | Actual split graph, exact equal piece count, vertex count, minimum connected weight, metric in both directions |
| §4.1 transfer | Transfer.liftShort, Transfer.originalError, Transfer.pullSpanner, Transfer.originalNine, Transfer.originalTen | Original local benchmark and transported neighborhood statements |
| §§3.2–3.3 mean-size cap | Protected.spare, Protected.full, meanSingle, meanBoth, clippedSingle, clippedBoth in LocalError.Bernoulli | Exact finite counts with a cap of floor(expected size), preserving a prior witness for the joint bound |
| Theorems 1.3–1.5 | exactTwo, exactFour, originalRate13, originalRate14, originalRateAll, originalRate15 | Printed rates with rounding, clipping, mean caps, amplification and frozen initialization. The caps are added in §3.3 |
| Lemma 10 original proof | positions, interval_bound, Delete.mass, Delete.far, Delete.disjoint, longestFirst | Maximum-weight deletion in host distance, MST hop balls, every tie order and the original 1/10 lower bound |
| Runtime components | Bernoulli.drawBudget, Delete.work | Expected draw count for every truncation, candidate inspections with distance access |
| Lemma 10 runnable version | Scan.run, scan_refines, executeDeletion | Rational coordinates, inclusive radius, first maximum tie order and arithmetic charge |
| §§3.2–3.3 runnable rates | sampleTape, Bernoulli.sample_spec, totalWork, event_card, halfPass, tapeTwo, tapeFour | Uniform first accepted row on passing tapes, bounded work, actual chosen vertices in both graph trials |
| Theorem 1.5 finite tapes | ConstantTrial.exhaustion, tapeAll, cubicBill, chargedAll | Unconditional input count including exhaustion, +4W and edge and sampling charges for r² ≤ n ≤ r⁵ with r positive |
| Theorem 1.3, current implementation | TwoDP.ready, TwoDP.assemble_spec, TwoDP.run_spec, agree_peak, agree_hop | Relaxation by target, exact weight preservation and agreement on cost and secondary key with the reference implementation |
| Theorem 1.3, operation and operand bounds | TwoDP.meter_ok, sweep_work, volume_eq, operand_size, compare_size | Key comparisons, terms of the compared paths, rational sublist sums, cross products |
| Theorem 1.3, historical executable greedy variant | Ordered.build_spec, Ordered.run_spec, Ordered.entry | Rational table to actual edges. All shortest ties, disconnected demands and the same 16³ bound |
| Binary input to §§3.2–3.3 | Bits.uniform, timeout_count, Bits.sample_spec, mean_bits | Exact accepted tape multiplicities, two kinds of exhaustion, bit and sampling charges |
| Theorem 1.5 binary input | Bits.bitAll | Extra failure fraction at most 2^(−q) for q words. Earlier existential graph map |
| Theorem 1.5 executable graph map | DP.sweep_best, tree_spec, extra_spec, trial_spec, stack_spec | Finite rational relaxation toward each sampled destination with a frozen missing-edge budget and ordered ties |
| Theorem 1.5 supplied bits | DP.binary_spec, DP.run_spec, packed_eq, packed_spec, allPairs | Concrete output for n > 0, simultaneous +4W off an exceptional fraction at most 2^(−q)+|P|/128^j and explicit rounded sparsity |
| Relaxation and sampler charges | DP.sweep_charge, make_slots, one_spec, execute_spec, bit_limit | Exact neighbor position counts, sampler charge and bounded supplied digits |
| Theorem 1.4 executable pairwise construction | Pairwise.route_spec, split_spec, end_spec, classify_spec, hit_spec, pass_spec, stage_spec, finish_spec, Pairwise.run_spec | Actual finite ordered demands, all shortest ties and the deterministic seventh-power edge bound of theorem14 |
| Theorem 1.4 scan accounting | Pairwise.peakSweep_charge, pass_exact, pass_slots, finish_spec | Active demand tables, selected tree and connector tables, logarithmic fuel |
| L119–120 | Examples.globalGap | Global +2W with W = 1 and unbounded stretch over a triangle family |
| L216–219 | Network.exactPreserver | Retains all shortest walks, at most choose(n,2) times each connected spanning weight |
| L223–225 | Examples.potential, Examples.simulated, Examples.strictStretch | All-pair stretch ≤ 3/2, local +W/2 fails |
| L225–226 | Network.Connected.card_lower, Clique.star_ok, Clique.full_cost, Clique.forced, Clique.star_spans, Clique.boundary | Exact unit-clique threshold and lightness identity |
| L253–254 | Examples.endpoints, Examples.tiny | Exact improvement δ for any 0 < δ < 2. The earlier unit_cost gives integral costs |
| L900–908 | Network.Connected.cross, BadLight.net, BadLight.span_ok, BadLight.span_min, BadLight.row_count, BadLight.many_heavy, BadLight.poor | Two positive paths, exact minimum 2n−2, lightness at least nd/8 for 4 ≤ d ≤ n/2 |
| L282–303, L503–587 | Finish.divide_spec, Finish.job_spec, Finish.next_job, Finish.drive, Finish.combine, Finish.run_spec | Executable rational §3.1 with frozen missing sets, integer parameters and both local-error guarantees |
| L50–51, deterministic pairwise terms | Finish.start_meter, Finish.assemble_counts, Finish.restriction, Finish.restricted_work, Finish.budget, Finish.logged_spec, Finish.actual | Initialization probes, exact visits, neighbor slots, recorded comparison and operand bills, padded schedule. See [cost model](ordered.md) |
| L41–51, spanning tree | Prim.cut, Prim.residual, Prim.grow_spec, Prim.build_spec, Prim.scans | Executable Prim tree on a promised connected input, minimum among all connected edge sets |
| Theorems 2.1 and 2.2, executable | Lamp.prepare_spec, Lamp.action, Lamp.scale_gain, Lamp.sharper, Lamp.phase_spec, Lamp.estimate, Lamp.run_spec | Direct weighted counting, capped seed and four levels for the ε-only branch. Linear dependence on inverse ε for 2.1 |
| L50–51, both lightness procedures | Lamp.phase_work, Lamp.work_spec | Ordered completion with explicit operation and operand counts on the actual graph history |
| L50–51, all-pairs +4W | Meter.erase_trace, Meter.metered_work, Meter.stack_ok, Meter.packedBill_ok, Meter.first_code, Meter.second_code, Meter.power_code, Meter.radix_bits, Meter.bounded_cost, Meter.all_costs | All-pairs probability and size together with a polynomial budget under the [stated model](runtime.md) |
| Rational operands | TwoDP.Fits.mul, Meter.path_bits, Meter.dp_bits, Meter.cap_bits, Meter.coefficient, Meter.decision, Meter.test_bits | Price, peak, cap, decision, cross-product and intermediate sublist sums |
| L871–889 | Clique.fullConnectors, Clique.tooMany, Clique.uncapped | Counterexample to an every-outcome edge bound with uncapped second sample. The capped repair is retained |
| L1112–1141 | Family.chargePath, Family.account, Network.linearExtra, Network.normalized21, Network.theorem21Linear | Positive real weights. Direct potential proof of linear inverse-ε lightness, with explicit added and total weights |
| L1178–1185 | Network.exposed, Family.nextPair, Family.earlier | Earlier-route invariant from ordering by peak then distance, excluding any bought positive prefix or suffix |
| L872–877, approved correction | Raised.cap, Raised.accepts_three, Raised.hit_step, Raised.joint_hit, Raised.exact_law | Four times each clipped expectation, one final floor, exact conditional transfer and shared second sample |
| L871–898, corrected real case | Raised.wide_singleTape, Raised.wide_bothTape, Raised.wide_trial_spec, Raised.wide_stack_spec, Raised.real_all, Raised.corrected15 | Every real-weight graph, all shortest ties, finite exhaustion and simultaneous probability for positive n, empty host by direct proof |
| L50–51, L871–898, corrected program | Raised.dp_stack, Raised.wide_execute_spec, Raised.wide_binary_guarantee, Raised.wide_packed_spec, Raised.wide_packedBill_ok, Raised.wide_all_costs | Actual positive-rational implementation with both caps. See [the correction](corrected.md) |

## Boundaries

[Final audit and qualifications](final-ledger.md) records the review of the pinned extraction, equal-weight tie correction, real scope and uncapped witness.

The [second scope audit](scope-audit.md) records the sampling repair, subdivision transfer, all twelve lemma scopes and independent checks. The [first review](review.md) records the direct constructions. These quantitative statements do not require any paper-specific external theorem as an axiom. The [additional audit](context.md) covers six unnumbered claims. The erroneous post-rejection formula, literal zero-weight illustration, introductory tables of prior work, novelty claims and open questions are not certified Lean results. The final claims concern existence and finite procedure guarantees. See [the +2W implementation](two-dp.md), [the +4W implementation](four.md), [the rational implementation](rational.md), [the mean-cap audit](original-rates.md) and [the executable audit](executable.md) for the exact component counts. The [demand implementation](demand.md) explains the separate Theorem 1.4 choices. No end-to-end physical runtime theorem is claimed.
