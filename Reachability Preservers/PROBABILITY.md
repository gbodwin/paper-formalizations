# Probability audit of arXiv 1710.11250v3

[Exact paper](https://arxiv.org/pdf/1710.11250v3)

This supplement updates the earlier statement map for Theorem 2, Algorithms 1 and 2, and Claim 2. Source locations refer to the retained v3 text recorded in [SOURCE.md](SOURCE.md). The original library, the [Lemma 3 repair](LEMMA-THREE.md) and the [Theorems 4 and 11 review](AUTHOR-REVIEW.md) remain unchanged.

## Theorem 2, pages 8–10, lines 496–633

The first verification obtained the extremal conclusion by greedy hitting. [Bernoulli.lean](verification/Bernoulli.lean) now checks the randomized construction and the expectations in the paper separately.

**Paths first, samples second.** For each reachable ordered pair, fix any simple path before sampling. Path.append adds a vertex only if fresh. Path.prefix and exists_path prove availability from reflexive transitive closure by discarding loops. Path.spec certifies the exact vertex and arc sets with d vertices and d−1 arcs, and reachability on each side of every path vertex. Routes assigns empty sets to unreachable requests. A self-request has a one-vertex, zero-edge path. The proofs work for every such fixed assignment.

**Independent sampling.** In any linearly ordered field, set q = 1/ℓ, with 0 ≤ q ≤ 1. A subset R gets mass q^|R| (1−q)^(n−|R|). This product over all vertices is nonnegative and sums to one. For any fixed T, miss_probability sets the included weight of each vertex of T to zero and factors the sum. The exact probability that R avoids T is (1−q)^|T|. Applying the singleton case and summing gives E|R| = nq. No independence between different path misses is required.

For a path with d vertices, decay proves (1+dq)(1−q)^d ≤ 1. Hence dq(1−q)^d ≤ 1. The geometric theorem shows that every additional block of L vertices with Lq ≥ 1 halves the miss probability at least. This avoids a nonuniform constant in lines 522–536. When ℓ = 1 the printed base c is zero, outside the displayed strict interval, and every nonempty path is hit. The argument includes q = 1. The miss and sample identities also hold at q = 0, where we do not divide by q.

**Missed and hit costs.** exact_missed gives the mean sum of individual missed edge counts, namely the sum over requests of |E(path)| (1−q)^d. The cardinality of the union is at most this sum before averaging. expected_missed bounds the expected union cost by p/q for q > 0, where p counts distinct requests.

On each hit, pivot_spec selects a vertex in the intersection of R and the actual fixed path. The two split sets have at most p pairs each. Apply Theorem 1 to one orientation and to the other in the reversed graph. Use the resulting two subgraphs and all missed paths. feasible proves preservation for every subset. For X = floor(sqrt(np|R|)), each split direction costs at most 3n+X. The paper's phrase “the same” at line 589 applies to upper bounds. Actual expectations can differ. For example, on one arc s → t with its single request, choose s whenever sampled. The minimum prefix and suffix costs have means q(1−q) and q respectively. This illustration is elementary and separate from the Lean statements.

**Expected total.** jensen and expected_split use weighted variance to give (EX)² ≤ E(X²) ≤ n²pq. Using p from the outset avoids any claim that the split-set sizes and the sample size are independent. For total output edge count M, general proves

    q EM ≤ p + q(6n + 2 EX).

At the exact balance n²q³ = p with 0 < q ≤ 1, ratio gives EM ≤ 6n+3p/q and balanced gives (EM−6n)³ ≤ 27(np)². This is the algebraic content of lines 602–632. For positive p the real cube root q = (p/n²)^(1/3) lies in (0,1] because p ≤ n². Real cube root existence is outside the ordered-field proof.

A field need not contain the exact root. For p > 0, rounded takes a = floor((np)^(1/3)), q = a/n. Then 1 ≤ a ≤ n, n²q³ ≤ p and np ≤ 8a³. Hence (EM−6n)³ ≤ 216(np)². theorem_two_random gives this bound and a positive-mass sample of cost at most the mean. The empty demand set needs no balancing and admits the empty solution. The construction uses mathematical choices of paths, pivots and Theorem 1 preservers. It claims existence and the expected cost, as required for this extremal proof.

## Retry analysis, pages 11–13, lines 679–698 and 713–764

[Retry.lean](verification/Retry.lean) addresses a different process from the earlier strict-threshold race with deterministic fallback. Use R ≥ RP(n,p,σ) and number of edges m initially. Continue on a nonempty graph H whenever |H| ≥ 2R, including equality. The empty-graph stop prevents sampling from an empty set when R = 0. As with Definition 1, compare demands against their original reachability. A literal check requiring an initially unreachable pair to become reachable would reject all deletions.

run computes an exact rational expectation of an arbitrary terminal reward after at most f attempts. Each attempt draws k current edges uniformly and independently with replacement. On total failure the same graph and service cost history are retained, the retry count increases and a fresh attempt follows. On success the earliest successful completion wins, with index as tie breaker. Only committed deletions update the cost history. k = 1 gives the warm-up. The probability statement uses this sampling interpretation of the printed uniform random sample.

unit_mass, positive, constant_on_support, sound and correct account for normalization and all possible prefixes. Every prefix preserves the requests. Whenever the loop has stopped, its graph is empty or has fewer than 2R edges.

**Claim 2.** Every blocked edge lies in every preserver. Thus at every active state with h edges, at most R ≤ h/2 are blocked. The all-failed tuple count is exactly the kth power of the number blocked. half includes equality. first bounds the probability of any failure through any finite horizon by m/2^k, using the changing graph after each successful row. An uninterrupted run can delete at most m edges, so every possible first failure occurs within m attempts. claim proves a bound n^(−c) for n ≥ 1 when n^(c+2) ≤ 2^k. The unrounded bound m/2^k also gives the paper's real-exponent conclusion with base-two logarithms and upward rounding, since m ≤ n². That last interpretation is outside Lean.

**Retries and termination.** For k ≥ 1, timeout gives f times the probability of still running after f attempts at most 2m. expected bounds the expected number of failures through any horizon by m starting from zero. These follow by conditioning on one step, with success probability at least one half. The timeout bound tends to zero and hence gives almost-sure termination under independent retries. This limit is an ordinary mathematical consequence. Lean establishes finite-horizon statements only. Certain infinite draw sequences can keep retrying.

**Warm-up lower bound at line 694.** The correct scope is worst case. worst takes any d ≥ 64, n = 2d, disjoint sets A and B of sizes 64 and d, all 64d edges A → B, and d requests from one s in A to every vertex of B. The remaining vertices are isolated. This is a two-level DAG. All d requested edges are forced and d ≤ RP(n,d,1) ≤ 8d. The first d attempts are active regardless of outcomes. In each the failure probability is at least 1/64. Even this prefix therefore has expected failure count at least d/64 ≥ RP/512. On the very same graph, one self-request at s has RP(n,1,1) ≥ d, the loop starts, and every attempt succeeds until it stops. Thus a universal positive lower bound is false. These are statements about failed iterations, with no inference about how expensive an individual rollback must be.

See [the runtime analysis](RUNTIME.md) for the threshold-free algorithm and [the ledger](COVERAGE.md) for the scope of the other results.
