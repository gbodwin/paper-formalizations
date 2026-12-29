# Source and correction ledger

This ledger follows [arXiv 2002.07152v5](https://arxiv.org/pdf/2002.07152v5). The twelve numbered conclusions are unchanged. The entries distinguish corrected proof statements from the conclusions they support.

## Page 3 · Theorem 1

The threshold describes how few demands can force order n³ᐟ² edges. [Tightness](previous/Tightness.lean) gives arbitrarily large unit-weight instances with n = 2q² and p = q³ for primes q, on which every valid +2W spanner retains all p edges. Theorem 1 gives o(n³ᐟ²) edges for p = o(n³ᐟ²). Theorem 10 covers all pairs within O(n³ᐟ²) edges, so the threshold places no upper limit on how many pairs can be served.

## Pages 4–7 · Theorem 5

**Clarified average.** For d and ℓ positive, orient the shortest path so that a strict majority of the omitted edges are pre-light. In the d-neighborhoods chosen by the tails of those pre-light edges, each vertex occurs at most three times. Over the union of the chosen neighborhoods of all ℓ omitted-edge tails in this orientation, the mean multiplicity is strictly below six. This union can include vertices on the path. Zero d or zero omissions give the trivial neighborhood bound.

The mean over all external vertices touching the path can grow without bound. In [averageFailure](Adjacency.lean) every such vertex has m+1 path neighbors for d ≥ m+1, even with an arbitrary number of missing bridges. The separate Figure 1 construction on the same page, for arbitrary initialization, is verified by figure1.

**Deleted containment.** Delete the page 5 sentence beginning “However, the above set necessarily contains”. The proof requires only that the selected tail union is a subset of all adjacent vertices. The four-vertex headGap example in [Adjacency](Adjacency.lean) refutes the deleted claim. [otherSide](Boundary.lean) verifies the separate possibility of a spoke being selected only at the opposite endpoint.

A prescribed forward orientation can have a small union, as [tailFailure](previous/pairwise4/WeightedAdditive/TailFailure.lean) shows. Use the favorable orientation from Lemma 3, with a nonempty omission sequence. The page 7 reference to the majority assumption means pre-light. [oriented](Orientation.lean) proves the exact ordering, endpoint inequalities and count on the same witnesses. [Theorem 5](previous/pairwise4/WeightedAdditive/Light.lean) also has an independent packing proof.

## Page 8 · Theorem 6

[Equation (1)](Boundary.lean) and the [shared path vertex and post-purchase nearness statements](Adjacency.lean) hold. Nearness after purchase need not be fresh for enough neighbors, as [nearFailure](previous/pairwise4/WeightedAdditive/NearFailure.lean) proves. Keep the path purchase and [charge two thresholds](previous/pairwise4/WeightedAdditive/Subset.lean) per source and vertex, at true distance plus W and plus 2W. At least one new mark is forced per distinct neighbor. [Legal purchase histories](previous/pairwise4/WeightedAdditive/Purchases.lean) have the required budget.

## Pages 9–12 · Theorems 7–12

- The [general slack reduction](previous/pairwise4/WeightedAdditive/RealSlack.lean) uses a uniform round guarantee. [Amplification](previous/pairwise4/WeightedAdditive/Amplify.lean) obtains simultaneous size and coverage, allowing for dependence between success and cost.
- In Theorems 8 and 11 use the first sampling rate min(d/n,1) for positive n. The printed d²/n can exceed one or make expected tree cost exceed the budget by an unbounded factor. See [rate domain](previous/pairwise4/WeightedAdditive/Endpoints.lean), [long demand](previous/pairwise4/WeightedAdditive/LongFailure.lean) and [clique](previous/pairwise4/WeightedAdditive/Clique.lean). The [repaired trials](previous/pairwise4/WeightedAdditive/RandomPairs.lean) and [high-probability guarantee](previous/pairwise4/WeightedAdditive/Endpoints.lean) state their finite laws and caps.
- In Theorems 8 and 9 buy the full short path when the paid ends meet or overlap. Otherwise use ordered ends, including free portions when rounding pays zero edges. [Theorem 8 receipts](previous/pairwise4/PairFour/Receipts.lean) separate the strict upper threshold for intermediate demands from the inclusive cap for root links.
- For Theorems 10 and 12 use the [exact independent missed-star expectation](previous/pairwise4/WeightedAdditive/RandomStars.lean). In Theorem 12 the second hit is at y, the far endpoint of the last missing edge. The resulting detour gives +8W.
