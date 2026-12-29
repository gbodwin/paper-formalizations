# Final mathematical ledger · arXiv 2103.09731v2

**Current Theorem 1.5 correction.** The [replacement argument](corrected.md) adds a four-times-mean cap to each draw with exact clipping. It proves both conditional neighborhood hits and takes the corrected graph through to the polynomial operation bound. The earlier mean-cap method below is retained separately. All seven results and twelve lemma scopes were rechecked against the same v2 extraction and declaration index. No other substantive gap was identified. The sampling correction changes neither the local benchmark nor the asymptotic claim.

This pass checks the pinned 8 May 2021 text, titled *On additive spanners in weighted graphs with local error*. All 19 contiguous source digests and the version stamp match the 1,305-line extraction. Its SHA-256 is `24477400ec413f638ba167e4e562fe131490cbed5fc83dc3d08a7f6a5d9f6ab5`. No original PDF byte digest is available. See the [statement map](statement-map.md) and [declaration index](../verification/crosswalk.tsv). The following findings supersede older scope notes.

## Real-weight scope

All seven mathematical existence statements use finite undirected simple graphs with positive real weights. Values assigned to nonedges can be extended by any positive constant. Every costed walk uses only host edges. Demands are ordered and may include diagonals. A demand between disconnected components has no shortest walk, hence no finite route requirement. The lightness benchmark in Eq. 2 uses a connected host, taken nonempty. Comparison by multiplying weights covers the singleton without defining a ratio of zero to zero.

The benchmark W is the peak on the particular shortest walk. A minimum peak among shortest walks suffices to meet the guarantee for every shortest tie simultaneously. The argument does not need to assume that independently chosen tied walks form a consistent global family. The finite optimizations in the existence proofs can fix remaining ties. The executable theorems and the operation counts in the [cost model](runtime.md) concern rational inputs. No real-number encoding hypothesis is needed for the mathematical results.

## Theorem 2.1, L1112–1141

The earlier real theorem supplied the Oε(n) headline with quadratic dependence on inverse ε. The rational construction already had the printed linear dependence. The new proof supplies it over arbitrary positive real weights. For a valid connected seed T of weight M and n vertices put g=M/n and a=min(1,ε/4).

* Family.chargePath applies the rescaled mass argument to the entire purchased shortest path. Its endpoints themselves supply the needed mass. The level indices are 0 through 4, with no reciprocal-ε factor in their count.
* Family.account visits ordered pairs by peak, breaking ties by distance. At each failed visit the full path charge bounds the cost of distinct newly purchased edges. The changing threshold only increases the potential. Thus a g (w(K)−M) ≤ 15 (Σ mass)² ≤ 135 M².
* Network.linearExtra gives min(4,ε)(w(K)−M) ≤ 540 n M. The M=0 case is separate. Network.normalized21 takes M=n/2 and 0<ε≤4, the range in which the source uses ε/4 in Lemma 10. The incremental and total bounds are respectively 270 n²/ε and 272 n²/ε. PaperCheck.increments states the former on the actual set difference K ∖ T.
* Network.theorem21Linear takes a minimum seed. One K meets every shortest-walk guarantee and has weight at most (1+540 n/min(4,ε)) times every connected spanning comparator. Large ε uses the stricter threshold 4. The coefficient here is for the real existence proof. Lamp.run_spec retains its own (2+135/a)n coefficient.

This direct weighted proof avoids attributing the potential count to a literal number of distinct subdivision improvements. The original subdivision, deletion and metric transfer remain separately checked.

## Theorem 2.2 and endpoint order, L1178–1185

Network.exposed handles any split of a shortest walk. If a positive-cost prefix is already present, the remaining shorter suffix has no larger peak. A route for that earlier pair concatenates with the prefix to contradict failure. Reversing the roles gives the suffix assertion. A single edge has positive cost. Family.nextPair and Family.earlier supply the ordering and earlier-route implication from the completed-pair invariant even when a subpath ties with another shortest walk. This intermediate fact is proved separately. The prior 2.2 proof trims available ends and does not depend on the observation. budgetTheorem22 uses the printed budget rule. The executable Lamp seed uses a cap on cheap incident edges.

## Theorem 1.5, L871–898

The text lists independent samples in §3.3 without explicitly repeating the caps. A bound on every outcome of the uncapped process at L883–889 is false. With n=r⁵, d=r², r≥3, take a unit clique. The second sample selects every vertex with probability (6/r²)^(r⁵)>0. Its connector budget is n/d²=r. Even when absent from the seed, each direct edge is feasible and uniquely shortest. Thus the output has n(n−1)/2 edges. For any integer coefficient C and r≥2C+3 this exceeds C r⁷. Both terms nd and n³/d⁴ equal r⁷.

Clique.uncapped counts the all-selected event exactly among raw labelings. Other oversized events may exist. It proves admissible connector purchases exist for every valid seed and that **every** legal output in this event is oversized. This leaves the expected-size and high-probability readings open for the uncapped procedure. The repair retains the mean caps as in §3.2 and proves the finite conditioned law. originalRateAll supplies simultaneous failure at most n²/128^j on real-weight graphs. The rational packed version also includes bounded exhaustion and decoding in its failure estimate. See the [sampling audit](original-rates.md) and [fidelity review](fidelity-review.md).

## Remaining source accounting

| Source | Resolution |
| --- | --- |
| Theorems 1.1–1.2 and Lemmas 1–5 | Direct proof of the cited neighbor count. Both stage improvements and the rounded sparsity estimates include the zero end-budget case. Purchased portions replace the flawed left-endpoint-only count. The implementation freezes initial missing sets. The 1/ε shorthand applies to small ε. Integrality gives the unweighted corollary. |
| Theorems 1.3–1.4 and Lemmas 6–8 | Rooted exact routes, geometric slack removal and admissible ordered connectors are proved. The unconditioned sampling inference after rejection is invalid. Explicit clipped rates, thresholds and caps give a valid replacement. The 489600 coefficient belongs to the sampled existence proof of 1.4. The deterministic implementation has coefficient 169887768. |
| Lemmas 9–10 | The ball cardinality at L962 is a lower bound. At L979 read “no heavier” because equal weights can tie. A four-vertex star with spokes of weight 2/3 is an MST of weight 2 when the three leaf edges cost one each. At budget 3/2 let leaves a and b purchase ac and bc before ab. Both purchases tie the missing edge. The non-strict inequality suffices. The longest-first proof uses a peak bound for the chosen walk and allows all maximum ties. |
| Lemmas 11–12 | Local errors and strict improvements follow from the stage proof. Use the corrected endpoint names in Figure 5. The middle and endpoint witnesses are distinct roles. |
| Other claims | The [context audit](context.md) covers global versus local error, exact preservation, stretch, clique threshold, tiny improvements and the positive-weight repair of the zero-path example. The abstract's five construction claims have an explicit positive-rational operation model. Literature tables, empirical observations, novelty and open questions are outside the internal mathematical ledger. |

A separate AI reviewer read both new arguments against the pinned text and agreed with the stated scopes. No further material internal conclusion was identified. The ledger records replacements and exceptions to literal readings. It does not certify every informal line verbatim or imply human author approval.
