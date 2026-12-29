# Independent mathematical review of the sampling supplement

**Accepted for the finite Bernoulli sampling assertions in arXiv:2001.07741v3**, with the conventions and scope below. I found no outstanding mathematical error in the four reviewed files. I compared their statements and arguments with the original TeX and the graph lemmas at `34bda2f53bb8bd31cb7fb8322bf1499dc002d459`. This was a source review. Compilation, kernel replay and the axiom audit require separate evidence.

| Reviewed file | SHA-256 |
| --- | --- |
| `../source/extremallog.tex` | `ea121733b347e45e75f9e007254b8892145f57bd91fd48eb56a0290382639618` |
| `Bernoulli.lean` | `05b09765c88b0526d4a9169e62e7921546103ab8f0e791c810b6a190eb8f3939` |
| `SamplingCosts.lean` | `278ba48db57da4b81c9ec4881e4763c4379475426031e2907c3add348330469f` |
| `SourceRates.lean` | `36cec896331a2fa2d344e58c0b3385e72ff4ec8323e9003edac0edb88e5c0d93` |
| `SourceApplications.lean` | `8bb4664a1d7caec318d6de7fce1e9112307a09117424e6b5028dbfbf1933cf1c` |

## Probability and boundary checks

For independent vertex inclusion with probability ρ in [0,1], the finite subset masses are nonnegative and sum to one. The miss probability of A is (1−ρ)^|A|. Inclusion-exclusion for A and B uses the size of their union, so the joint hit probability is at least the product even for overlapping or identical sets. A single sampled vertex can witness both hits. The bound (1+ρ|A|)(1−ρ)^|A| ≤ 1 gives a hit probability of at least 1/4 when ρ|A| ≥ 1/3, hence at least 1/16 for two qualifying sets.

Summing singleton indicators gives mean μ = nρ. Ordered pairs of distinct indicators contribute ρ² each and the diagonal contributes ρ each. Thus the second moment is μ² + μ(1−ρ). These identities include ρ = 0, ρ = 1 and empty universes. Empty neighborhoods have hit probability zero. Empty demand sets have zero coverage count and require no sampling. The parameter substitutions use nonempty sets of ordered demands, so 1 ≤ p ≤ n². All six reciprocal scales in `all_scales` lie in [1,n].

## Source and graph checks

Line numbers refer to the TeX. Graph modules are in `../SlackSparsification/`.

| Source | Independent check |
| --- | --- |
| Theorems 4 and 8, lines 202–212 and 281–302 | `sampled_trees` gives expected costs ≤ 2n²/ℓ and ≤ n²/(ℓd), respectively. The root budgets match `DirectedTrees.lean:112` and `GraphBasics.lean:40`. Long simple paths and missing-edge neighborhoods supply the hit sets in `DirectedExact.lean:24–33` and `PlusTwo.lean:26–43`. |
| Theorem 5.1, lines 239–246 | In `theorem5_split`, the subset represents the original hit demands P_R. Bounding its cardinality by p before taking square roots allows dependence on R. The variance argument in `sqrt_cost` gives expected cost ≤ 8(n√(p/ℓ)+n) with `ReachabilityContracts.lean:71` and `SCCInternal.lean:116`. This uses corrected reachability. |
| Theorem 11, lines 331–351 | `theorem11_subset` gives ≤ 16n√(n/(ℓd)) using `SubsetPlusTwoFold.lean:103`. Line 333 specifies marginals. Independent inclusion is the intended sampling choice here. Marginals alone would allow sampling every vertex together with probability ρ, which would invalidate the uniform hit guarantee. |
| Theorem 12, lines 369–370 and 380–404 | `theorem12_long` gives hit probability ≥ 1/4 and expected tree cost ≤ nd. For medium pairs, `PairConnector.lean:26,70` allows at most ⌊n/d²⌋ new edges per ordered pair. Counting the union allows repeated edges. Since μ = n/(ℓd) ≥ 1, the second moment is ≤ 2μ². Thus `medium_cost` gives ≤ 2n³/(ℓ²d⁴), and `theorem12_medium` gives ≤ 2np^(2/7). |

For the real source parameters, take D = ⌈d⌉ and m = ⌊ℓ⌋. Initializing at 3D as in the graph proofs costs at most 6nd for d ≥ 1. When more than 2m edges are missing, `Attachments.lean:25–36` supplies ordered sides of size at least D(m+1) ≥ ℓd. This justifies `rounded_hits` even for m = 0. Otherwise buying the missing edges costs at most 2m. For long pairs in Theorem 12, `PathPurchases.lean:55–65` gives at least D(⌊n/d²⌋+1) ≥ n/d neighbors.

## Scope

The random cost displays are expectation bounds. For a nonempty demand class, `expected_coverage` and `coverage_range` give the coverage inputs to `Sampling.lean:14` with β = 1/16. Taking identical sets handles one-sided hits. With a positive expected-cost upper bound C, that lemma provides one outcome covering at least 1/32 of the class at cost ≤ 32C. For Theorem 12 the two samples can be handled by class, fixing earlier purchases before sampling the next class.

The supplement proves the sampling estimates given deterministic neighborhood sizes and per-outcome edge budgets. The correspondence to the graph lemmas and joint selection above was checked mathematically. The four modules do not import those proofs or assemble a second randomized graph algorithm in Lean. The accepted deterministic endpoints, model restrictions, routing correction, citation correction and prior retraction remain unchanged.
