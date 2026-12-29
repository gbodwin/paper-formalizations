# Reachability Preservers · Source-to-proof ledger

[arXiv 1710.11250v3](https://arxiv.org/pdf/1710.11250v3) · [Pinned source record](SOURCE.md) · [Figure 1 analysis](REGIME.md)

This ledger consolidates all 15 theorems, 5 lemmas, 4 numbered definitions, 2 claims and 2 algorithms in the pinned version. The line references use the retained extract. Each Lean anchor gives a file and a declaration within it. Library files are in ReachabilityPreservers and supplemental files are in verification. See [runtime and DAG reduction](RUNTIME.md) for the implementation-level proof and external assumptions.

The four extremal bounds hold on finite graphs with the indicated feasible domains. The algorithmic results have checked finite guarantees with more limited runtime coverage. Several intermediate printed assertions require corrections. The entries distinguish these cases. Timing claims refer only to the cost notions explicitly described below.

## Definitions and upper bounds

| Item | Lines | Result and scope |
|---|---|---|
| Definition 1 | 57–61 | Checked. Basic.lean#Preserves and Author.lean#iff_preserves give containment and reachability equivalence for each request. Reflexive walks count. |
| Definition 2 | 144–150 | Restricted. Steiner.lean#SteinerOptimal minimizes edges for unit weights, the specialization used for UDSN. General weighted approximation is outside the proof. |
| Definition 3 | 379–385 | Repaired. Basic.lean#Requires uses loss on deletion for an originally reachable pair, avoiding vacuity for unreachable pairs. Collisions.lean#Collision uses distinct incoming edges and a required entrance. |
| Claim 1 | 390–433 | Checked. Collisions.lean#claim_one proves uniqueness in the required acyclic setting, using a more local nonreturn condition. |
| Theorem 1 | 65–73, 368–495 | Checked. Collisions.lean#theorem_one and Deletion.lean#rp_one give 3n + ⌊√(npσ)⌋. A global collision count and Cauchy–Schwarz replace the light and heavy split. |
| Theorem 2 | 90–98, 496–633 | Checked. Hitting.lean#theorem_two gives an independent greedy proof. Bernoulli.lean#general and Bernoulli.lean#theorem_two_random verify fixed simple routes, independent vertex sampling, the mean bound and rounded existence. The sample and split sizes need not be independent. |

## Deletion and probability

| Item | Lines | Result and scope |
|---|---|---|
| Theorem 3 | 116–125, 634–806 | Cost model. Algorithms.lean#theorem_three_scans uses an explicit upper threshold. Uniform.lean#theorem_nine avoids needing RP as input. The fast-work statement uses the operations described below. |
| Theorem 9 | 648–672, 765–806 | Cost model. Uniform.lean#theorem_nine proves preservation and at most 6 RP edges in every lifted output for n ≥ 2 and nonempty P. Execution.lean#same_law and Clock.lean#clock_bound transfer the law and charge dispatcher checks. No end-to-end RAM runtime is proved. |
| Theorem 10 | 673–678 | External. Italiano [41] is cited for DAG decremental reachability. Counters.lean#exact_run is a separate verification of support counters with active-incidence charges. |
| Algorithm 1 | 679–698 | Repaired. Retry.lean#correct, Retry.lean#expected and Retry.lean#worst cover the inclusive warm-up, initially reachable requests, a worst-case lower bound for failures and an example with none. |
| Algorithm 2 | 707–736, 765–806 | Repaired. Retry.lean#timeout covers repeated attempts with replacement. Execution.lean#same_law concerns the separate threshold-free variant with a detector and fallback. It does not compute exact RP. |
| Claim 2 | 746–764 | Checked. Retry.lean#first and Retry.lean#claim bound the first failure through every finite horizon by M/2^k for M initial edges and k independent draws. The active test includes equality and stops on empty graphs. |

## Approximation

| Item | Lines | Result and scope |
|---|---|---|
| Theorem 4 | 195–198, 807–962 | Cost model. Author.lean#tail and Author.lean#without_proposals give unconditional finite feasibility and a powered ratio tail. The verified exact fallback may take superpolynomial time. |
| Lemma 1 | 821–826 | External. The paper cites [8,22]. The required specialization at α = 3/35 has a separate finite proof using LayerJoint.lean#combined and JunctionRate.lean#growth. The general cited α family and its polynomial runtime are outside Lean. |
| Lemma 2 | 834–837 | Replacement. Thin.lean#lemma_two verifies an adaptive thin-pair sampler, including feasibility and a cost tail. The cited LP method is unnecessary. Vertices on walks suffice for the thick-pair branch. |
| Lemma 3 | 942–946, 838–941 | Repaired. LemmaThree.lean#full and LemmaThree.lean#rational cover the full interval via a shortest-path baseline and a threshold sweep. Count the two terminal sets separately. The printed dominance comparison requires α ≤ 7/15. |
| Theorem 11 | 959–962, 947–958 | Cost model. Steiner.lean#balance, LayerJoint.lean#combined and Author.lean#tail prove the balanced finite guarantee. LayerJoint.lean#no_fallback avoids the expensive solvers under the explicit rational feasibility contract. No trusted polynomial solver is bundled. |

## Lower bounds, source restrictions and the figure

| Item | Lines | Result and scope |
|---|---|---|
| Theorem 5 | 235–243 | Replacement. Pairwise.lean#theorem_five gives exact orders for n ≥ 2, 1 ≤ p ≤ n² and integer d ≥ 1. The constant depends on d. |
| Theorem 6 | 257–267 | Replacement. Restricted.lean#theorem_six proves n⁴pσ ≤ (180m)⁵ on the feasible range n⁴σ⁶ ≤ p⁹. The direct conditional derivation is listed under Theorem 15. |
| Page 4 | 268–280 | Repaired. Regime.lean#large_source_counterexample refutes the printed parenthesis. Regime.lean#small_source proves the implication needed for σ³ ≤ n. |
| Figure 1 | 302–310 | Repaired. Regime.lean#linear_iff and Regime.lean#superlinear_iff distinguish O(n) from ω(n). Regime.lean#smaller_scales shows the caption's Ω boundary is unsupported by direct use of the displayed lower bounds plus padding. Actual RP there is undecided by this comparison. |
| Theorem 7 | 316–335 | External. Related work [11] on induced matchings. Neither assumed nor used in the new proofs. |
| Theorem 8 | 337–347 | External. Subset lower bound attributed to [11]. Algorithms.lean#singleton_subset checks the σ = 1 obstruction under reflexive reachability. No general proof here. |
| Theorem 12 | 974–986 | External. Coppersmith–Elkin [24] on unique shortest paths. The pairwise replacement avoids this premise. |
| Theorem 13 | 1017–1152 | Replacement. Extremal.lean#theorem_thirteen proves the powered lower bound by a directional grid. The trimming in lines 987–1015 can give zero length. This proof bypasses that step and the original layering. |
| Theorem 14 | 1167–1186 | External. TorusScale.lean#Families requires strict projection, cone, radius and lower size with bounded multiplicative gaps. The cited existence result [4] is not proved. The unconditional parabola proof needs no such premise. |
| Definition 4 | 1220–1227 | Checked. Torus.lean#Similar expresses equal direction and a short orthogonal displacement on the torus. |
| Lemma 4 | 1276–1321 | Checked. Torus.lean#lemma_four proves a two-stage partition and the factor-eight source bound under the stated vector hypotheses. |
| Lemma 5 | 1329–1448 | Repaired. Unroll.lean#lemma_five proves full path uniqueness by coordinate unrolling and projection. Segment.lean#clipped refutes the general segment-step estimate on a reachable prefix, without providing a competing complete path. |
| Theorem 15 | 1449–1536 | Repaired. Forced.lean#forced, Exponents.lean#height_iff and TorusScale.lean#torus_fifteen establish the corrected torus calculation conditional on Families. Extremal.lean#theorem_fifteen is unconditional on the feasible domain. |

## Reading the guarantees

**Counts.** The restricted lower bound uses n ≥ 2, 1 ≤ σ ≤ n and 1 ≤ p ≤ nσ. The actual request set has exactly p distinct ordered pairs in S × V. The allowed set S has exactly σ vertices. Padding can add unused allowed sources and reflexive or unreachable requests. The literal unrestricted positive-integer quantifiers in the source exceed these capacities.

**Timing.** In the threshold-free construction the nonfallback DAG work including dispatcher checks is at most (10k+10b+13)Mσ + 2p, with b the bit length of n and k = (c+2)b. The slow fraction is at most n^(−c). The proof counts service operations. Component discovery, storage, random-bit generation and compiled running time are separate. See [deletion](RUNTIME.md) and [probability](PROBABILITY.md).

**Approximation.** On n ≥ 2, for integer b ≥ 1 and natural c, every output is valid. At most a fraction n^(−c) violates the simultaneous bound m^(7b) ≤ K(b,c)n^(4b+7)o^(7b) against any valid comparator of size o. Taking roots yields exponent 4/7+1/b. Use c ≥ 1 for a nonvacuous tail. Exact rational LP certificates, their checkers and fallback production are verified. Short certificates and polynomial logical calls do not prove polynomial optimization time. See [author review](AUTHOR-REVIEW.md), [Lemma 3](LEMMA-THREE.md) and [runtime](RUNTIME.md).

**Scope.** The [geometry](GEOMETRY.md), [integer parameter](NUMERICAL.md) and [Figure 1](REGIME.md) supplements identify which printed intermediate assertions fail and what survives. The ledger tracks conclusions and material proof dependencies. It does not certify every illustrative sentence, commentary about prior work, novelty, open question, or bypassed proof step.
