# Scope, corrections and release gate · CP90

Greg Bodwin and Henry Fleischmann, [Spanning Adjacency Oracles in Sublinear Time](https://arxiv.org/pdf/2308.13890v4), arXiv:2308.13890v4. Page numbers count PDF pages. This decision record and source-ledger.csv supersede the status language in the preserved evidence. The pinned PDF, every Lean proof and all archived review records remain unchanged. The historical namespace Proposal identifies an argument now accepted by the author.

## Gate decision

**Private fidelity gate passed for the corrected paper in the specified model.** The 43 numbered conclusions comprise 21 matches, 13 variants, eight corrected results and one former scope caveat resolved for the ideal law of Lemma 5.2. A variant may change an argument, distribution, sampling convention or implementation. The 43 are mathematical results, separate from three definitions, 26 other register rows and 18 targeted prose windows. A window can overlap a register row. The ledger distinguishes the printed summary from the current guarantee. The PDF controls exact typography. There is no appendix in v4.

The prior independent assessment of CP84–86 accepted the numbered results subject to the stated qualifications. Its two manual proof requests, the page 14 tree distribution and page 19 random average, now have checked proofs. The subsequent independent review read the seven CP87 modules, including the separate stored-edge bound, and found no additional gap within their scope. Its reviewed hashes equal the compiled source hashes. CP89 adds checked counterexamples and the corrected sampling estimate. CP90 replayed those seven exact modules. The review record in evidence/CP90/Fidelity.md gives the current disposition. Original PDF passages remain available for comparison. Rejected arguments, external historical assertions and the existence of the attributed distribution are outside this certification.

## Author decisions at CP89

### Page 18 · sampling estimate · 17:34 PT

[Lines 7–16](https://arxiv.org/pdf/2308.13890v4#page=18). For positive degree d, sampling k distinct entries uniformly up to saturation includes a specified incident edge in that row with probability min(1,k/d). Seeing an edge at either endpoint involves a union of events. The final YES answer also depends on saved edges and cluster records.

**Approved estimate.** In the dense regime D≥√n, sampling Õ(√n) entries per row gives an Õ(n³ᐟ²D/δ) upper estimate for positive minimum degree δ. The estimate can lose a factor D/δ. No matching lower bound or necessity of bucketing follows. For the raw minimum degree, Pendant.obstruction uses a clique with one pendant vertex at n=R² to refute both the printed probability scale D/√n and the claimed Ω output bound.

For n≥2 put L=⌈log₂ n⌉. Review89.Sampling.joint uses the actual ideal joint experiment Color.runs G δ 1 r without an upper regularity assumption. For integer 1≤r≤D and 100rL samples per row clipped at degree, the output is a 3-spanner and δr|H|≤1278nL·vol(G) except with probability at most (n²+n+1)2^(−25L). Here vol(G)=nD. The center count and row misses are controlled in the same probability space. Take r=⌊√n⌋ for the estimate. The general-graph guarantees retain their existing bucketing algorithms.

### Page 25 · weighted aside · 17:35 PT

[Lines 60–63](https://arxiv.org/pdf/2308.13890v4#page=25). **Approved deletion.** Remove the sentence asserting that one high-weight edge per vertex forces every algorithm to scan every adjacency list. Retain the attribution to Baswana and Sen [5] and the unweighted scope of §6. The source window preserves the original text.

Review89.Weighted.one_row explains the deletion. In a complete graph with an unknown heavy perfect matching and unit remaining weights, the row at a reveals its heavy mate x. Take the unit spokes from a and join x to a different spoke b. This gives a weighted 3-spanner with at most n−1 edges. The separate diagnostic Review89.Weighted.quadratic assumes no fresh weight access during decoding and a broader class of weights. It is archived as independent evidence only. No weighted lower bound has been substituted into the paper.

## Author decisions at CP87

### Page 17 · after Corollary 4.2 · 16:05 PT

[Lines 46–57](https://arxiv.org/pdf/2308.13890v4#page=17). The printed corollary at r=√n gives Õ(n³ᐟ²) size and time. Keep it exactly. The subsequent sentence says “Namely, for D = ω(n⁰·⁵), this algorithm computes an adjacency oracle of an optimal size 3-spanner of G in sublinear time.”

**Approved consequence.** For D=ω(√n), take r=√n/W(n) in Theorem 4.1, where W(n) is its polylogarithmic preprocessing overhead for fixed regularity factor C. With high probability this constructs a 3-spanner adjacency oracle with Õ(n³ᐟ²) edges in o(m) preprocessing time.

This is a parameter change confined to the consequence. Let W=Price.workFactor ⌈C⌉ n and E=Price.edgeFactor .three ⌈C⌉ n. Both are polylogarithmic and W≥2. Eventually W²≤n and D≥√n, so 1≤r≤CD. Internal rounding is included. With joint failure at most n⁻²¹ the work is at most Wnr=n√n and the size is at most En²/r=EWn√n. The finite tape bit count is at most n√n. Since 2Cm≥nD, each cost is eventually ≤m/A for every fixed A>0, with r independent of A. See Review87.Proposal.candidate.

For t≥3, put R=t·2^t and take 2^t disjoint cliques of order tR. Then n=R², D=tR−1 and D/√n≥t−1. The low-degree shortcut cannot fire. The p. 15 prescription r=R saturates every row, exactly 2m incidences in the clipped model. See Review87.Saturation.above_cutoff. This obstruction concerns the stated scan only. Neither Theorem 4.1 nor Corollary 4.2 requires a change.

### Page 28 · proof of Lemma 6.2 · 16:09 PT

[Lines 34–54](https://arxiv.org/pdf/2308.13890v4#page=28). The printed argument fixes a vertex finalized in an early round and uses “Conditioned on the above event” before bounding its adjacent clusters. A literal conditional estimate fails on K_n at k=2 and ρ=1. In the saturated first row, v finalizes exactly when no vertex is selected. This event has probability (1−1/√n)^n>0. There are then zero marked neighbors but n−1 adjacent starting clusters, exceeding c√n log n eventually. The conditional success probability for that bound is zero. This counterexample explains the correction and is a manual diagnostic.

**Approved proof.** Bound the joint event of finalization and excessive adjacency. Prior-history and stable-row estimates control too few marks, missed selected pools and missed heavy groups. Count survivors in the last round. Union bound these unconditional bad events and apply Levels.paper_bound, regular_of_clean and Regular.sparse. There is no division by the probability of finalization.

With K=k+1 total rounds in Lean, let r^K=n, j=100⌈log₂ n⌉, Z=⌈r⌉, B=⌈ρ⌉ and A=4Z+j+2Z(B+j). Levels.Review87.page28 bounds the probability of excessive adjacency at stopping or more than n(K+A) stored edges by n⁻⁹⁵ under the ideal law for 2≤n, 1≤K≤n and ρ≥1. Attachments cost one per round and witnesses one per nearby cluster. The total YES count still uses n(K+AB). The stored-edge count has one ρ factor. Lemma 6.2 and Theorem 6.3 keep their previous statements in the approved scope.

## Earlier decisions and exact models

* Pages 5 and 12–13. For 1.3/2.7/2.10 use Õ(n max(1,1/ε)) at ε>0. For 2.9/2.10 use internal min(ε,1/2) and keep the requested ε in the output. Uncapped.on_clique provides the literal-rule obstruction. Theorem 1.1 keeps 0<ε<1.
* Page 11. Count outgoing probes only for the separate k-out sampler. The unrestricted incidence comparison fails on stars. Out.Drift.holm_bound proves the expectation attributed to [11] for independent clipped uniform subsets at k≥8⌈log₂ n⌉ and n≥2, with bound 6n/k. The specialized application supplies this proof to the generic predicate. Markov, repetition, union and forest extraction amplify success. Repeated forests are sparse and can exceed minimum cardinality.
* Pages 13–15. Lower.theorem_3_1, Lower.connected_lower and Lower.theorem_3_2 have unconditional worst-case proofs. The ordinary model permits access to the input during queries. The stronger interface promises an existing edge, with no later input probes. The tree illustration instead has all-pairs correctness with zero postprocessing probes. Review87.Trees.law proves n≤8p on uniform labeled trees with fixed orders at n≥12 and success ≥1/C, C≤n. Finite shared seeds, capped probe-tree depth and simultaneous correctness are explicit. The 3.2 argument couples sparsity and bridge acceptance on one transcript and seed.
* Pages 19–25. Review87.graph_average proves the random-average tail for independent capped Bernoulli choices, with empty average zero and q=max(5D,ℓ), including D=0. At positive r, 4.5 and 5.7 keep the stated bounds with changed algorithms below one. The three-stretch branch returns the input. Five stretches use the input at nr≤1 and otherwise a screen at max(∛n,1/r), with fallback to r=1 as justified. Lemma 5.2 uses ideal product-rounded draws up to saturation. Theorem 5.3 has approved 0<r≤CD and Õ(n max(1,r)) time with clamping and the original size. Corollary 5.4 is unchanged.
* Pages 7 and 26–29. The approved higher-stretch domain is ρ≥1 for 1.7/6.2/6.3 and positive polylogarithmic k, eventually k≤n. Break equal finalization rounds by deterministic endpoint order. Check input membership in ordinary mode.

**Cost model.** Time is counted in the specified mathematical word model. Indexed arrays, constant-size handles, word-sized arithmetic, supplied graph-independent discrete settings and local transition prices are model conventions. Functional updates denote stores. Degree volume is cached. The CP86 refinement charges traversal, flag extraction, scheduling, screening, scratch data, table operations, rank continuations and terminal events. The all-YES constant branch at nr<1 has zero initialization cost. A model imposing nonzero setup at arbitrarily small nr would need a separate floor. There is no performance claim for Lean evaluation, general real-parameter conversion or instruction-level enforcement of all abstract task prices. Fair-bit implementations and ideal independent experiments are distinguished in the ledger.

## Specific limits of coverage

**[23] and Theorem 3.1.** [Page 13, lines 50–53](https://arxiv.org/pdf/2308.13890v4#page=13) attributes to the proof of [23] a random d-regular family of order d² for d=n^(δ/4), hardness Ω(d) probes for LCA output of o(d³) spanning edges at success ≥2/3, and high probability of connectivity. This exact specialization is unverified and unused by both worst-case results.

The cited ITCS 2019 edition, §1.1.3, p. 58:9, Theorem 3, gives a worst-case Ω(min{√N,N²/m}) probe obstruction for o(m)-edge spanners. The numbering in v4 matches [Theorem 1.3 of the long version](https://arxiv.org/pdf/1902.08266#page=9). Its [matching argument](https://arxiv.org/pdf/1902.08266#page=37) uses odd d and N≡2 modulo 4. No square is 2 modulo 4. The [simplification discussion](https://arxiv.org/pdf/1902.08266#page=41) averages over compatible instance–query pairs. Lower.no_square_bridge excludes a single bridge at regular square order by parity. This leaves open the existence of other hard laws.

**Superseded internal reasoning.** [Page 14, lines 1–23](https://arxiv.org/pdf/2308.13890v4#page=14) infers simultaneous untouched-block density, then simultaneous connectivity and a random representative assertion. These inferences are internal. Single-block high probability lacks the required product rate, and representative disclosure requires justification. Lower.Exposure.Blocks.ordinary_density and supported_density instead count jointly on other simple-graph supports under the stated finite guards. Lower.theorem_3_1 and Lower.connected_lower prove the ordinary and connected worst-case conclusions unconditionally within the probe model. Their indexed closures of 325 and 388 declarations include neither Lower.Guard nor Gates.

Lower.Guard.simultaneous separately assumes a single tagged law with deterministic local reader error ≥1/3 and a finite budget. It is a comparison only. Gates.hub_transfer simulates fixed representatives pointwise. Neither a posterior invariance assertion nor a simultaneous connectivity rate for the attributed product is certified. The p. 3 illustration attributed to [16,23] is also separate from the independent switching proof for explicit lists.

For pp. 1, 6, 7 and 25 read strict sublinearity only when m dominates the full cost including accuracy, additive terms and logarithms. The retuning of p. 17 does not generally remove those factors. Page 20 counts assignments and outgoing records. Page 25 saturation concerns eligible cluster pairs, and 2/3 is the sufficient degree exponent while 5/3 is the corresponding edge exponent. The source ledger records these qualifications. No proof of every literal informal inference or historical citation is claimed.

