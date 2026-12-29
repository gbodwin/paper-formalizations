# Lemma 3 across the full range

[Paper, v3 only](https://arxiv.org/pdf/1710.11250v3) · [Lean source](verification/LemmaThree.lean)

## Which inference needs repair?

The paper compares n^(1/5+α) with n^(11/20+α/4) at lines 930–941, immediately before Lemma 3 at lines 942–946. The second exponent is at least the first exactly when α ≤ 7/15. The printed interval reaches 3/5. For any integer t ≥ 2 take n = t^10, a directed chain of o = t² edges, the single request from its first vertex to its last, and isolated padding vertices. OPT is exactly o = n^(1/5), so α = 3/5 is feasible. The balanced k = t^7 satisfies k⁴o = n³ yet n/(ko) = t. No fixed power of log n absorbs this gap. The chain is easy to preserve. This example refutes the comparison only.

The headline balance α = 3/35 at lines 947–958 lies within the valid interval. Theorem 11 therefore did not require the erroneous portion. Lemma 3 makes a separate assertion on the entire interval. The repair below establishes that assertion by an alternative construction.

## A single algorithm independent of OPT and α

Use any finite linearly ordered vertex set with n ≥ 1 vertices, a directed edge set G and a set P of ordered requests. Subgraphs use the same vertices. Discard unreachable requests and those with identical endpoints for the baseline. A walk is sufficient for reachability. Unreachable requests remain unreachable in every subgraph. Write ℓ = ⌊log₂ n⌋ + 1 and choose a natural confidence parameter c.

1. Start with the union of one shortest route per remaining request. For each pair, `MDGC.arc` finds the first successful layer through n steps, and `Rounding.link` traces least predecessors.
2. For k from 1 through n, use one fresh `Thin.sample` outcome and add `Search.route` at that k with ⌊2n/k⌋ steps per phase and 2ℓ phases. The latter greedily hits thick pairs and prunes in both orientations. Thickness uses the size of the set of vertices reachable from the source that can reach the target. This counts walk vertices. Concatenation still yields reachability on cyclic graphs.
3. Keep the smaller feasible graph at each comparison, preferring the new candidate on ties. Neither the optimum nor a lower bound constant is an input.

The multiset `sweep` models independent trials, counting each occurrence with its multiplicity. `play` executes one supplied tape. `support` equates successful tape outputs with multiset membership. Invalid symbols on the executed path can cause rejection. The failure theorem uses the specified multiset law. Mere support gives no probability guarantee for arbitrary tapes.

## Proof and quantitative result

Fix any valid H with o edges. Each active start requires an outgoing edge of H, and each active end requires an incoming one. Thus each set separately has size at most o. There are at most o² active ordered requests. Each has a path in H, so the first successful layer of G is at most o+1 by `MDGC.close` and layer monotonicity. The baseline costs at most o²(o+1). In particular when o = 0 the baseline and every selected output are empty.

For o > 0 analyze the least k with n³ ≤ k⁴o. It lies between 1 and n. For k ≥ 2, k ≤ 2(k−1) and minimality give k⁴o ≤ 16n³. For k = 1 use o ≤ n². Define F = 3(c+7)ℓ² + 6 + 8ℓ.

* If ko < n, then k³o³ < n³ ≤ k⁴o, so o² < k. The baseline costs at most 2ko, deterministically. Lean's `tiny` needs only the weak comparison o² ≤ k.
* If n ≤ ko, the existing thick-pair estimate gives at most (6+8ℓ)ko edges. The thin sampler adds at most 3(c+7)ℓ²ko except on a fraction at most n^(−c). All outcomes preserve the required thin pairs. This is `wide` with `Thin.lemma_two`. The comparison retains feasibility and never increases incumbent size. In `at_threshold`, only the one analyzed threshold needs to succeed. Product multiplicities let us bound the final failure fraction by that single trial's failure fraction.

`CheckThree.full` restates validity by reflexive transitive closure on Fin n. It asserts nonempty output law, feasibility for **every** output, and the simultaneous bound

    n^c · #{J for which some valid H has |J|⁴ > 16 F⁴ n³ |H|³} ≤ #outputs.

It suffices to compare against a minimum H. For α = a/b, b > 0, and natural D with n^(4b) ≤ n^(5a) (Do)^(5b), `LemmaThree.rational` bounds the fraction violating

    |J|^(20b) ≤ (16 F⁴ D)^(5b) n^(11b+5a) o^(20b)

by the same n^(−c). For arbitrary real α, if o = OPT ≥ C n^(4/5−α) with C > 0, taking fourth roots and dividing by o gives a factor at most 2 F C^(−1/4) n^(11/20+α/4). This real-power step is elementary mathematics outside Lean. It covers the entire printed interval. At c = 0 or n = 1 the tail bound alone is vacuous. For n ≥ 2 use c ≥ 1 for a nontrivial success probability.

## What “polynomial time” requires here

Let m count input edges, U = 2mℓ+1 and rₖ = k+(c+6)ℓ. For each threshold there are at most U stages. Stage j, numbered from zero, uses (j+1)rₖ draws from a padded pool of (j+1)2^(2ℓ) tickets. The capacity invariant in `Thin.State` and `Thin.pool_card` give this pool size. Terminal branches in `Thin.law` are replicated to account for unused future choices. `reserved` proves agreement of outputs for tapes agreeing in the indicated stage and draw windows at any current weights. `budget` proves

    ∑ₖ U² rₖ ≤ 9(c+7)n⁸,        U·2^(2ℓ) ≤ 12n⁵.

These are slot and pool bounds. One execution uses one weight vector per visited stage. Listing every possible vector, law outcome or cut would be unnecessary.

Here is the implementation argument in the ordinary explicit graph model, outside the Lean cost proof. For fixed c use adjacency arrays, graph searches and polynomial-size sets. There are at most n² demands. Compute layers and predecessors with n rounds of reachability per start. Precompute via sets using forward and reverse searches. A greedy hit compares n vertices by scanning remaining pairs, with at most 2n steps per phase. Each of the two pruning passes considers n² ordered positions and checks feasibility by graph searches after a tentative deletion. Thin inspection scans pairs until a miss, uses the reachable side of one cut, and either stops or doubles its light edges. All ticket weights are bounded by the current pool capacity. A pool can even be materialized and indexed explicitly. No LP solver enters this algorithm.

For unbiased bits, take internal confidence c+1 and N = 9(c+8)n⁸. To draw uniformly from a pool of size s > 1, try ⌈log₂ s⌉ fresh bits as an integer and reject values ≥ s. For s = 1 select its sole ticket. Cap attempts per draw at ⌈log₂(N n^(c+1))⌉ and return the feasible baseline on timeout. Against the ideal uncapped run, each conditional timeout probability is at most 1/(N n^(c+1)). A union bound over at most N draw positions adds at most n^(−c−1) failure. Thus for n ≥ 2 the total is at most n^(−c), using **F evaluated at c+1**. This shows a bounded polynomial-time randomized implementation mathematically. The bit generator, its coupling and compiled machine costs have no Lean implementation proof here.

## Separation from the cited algorithms

At v3 lines 820–836 the paper takes the small-OPT algorithm from [8,22] as Lemma 1, and credits the thin routine to [8] as Lemma 2. Our large-instance proof replaces Lemma 2 with the earlier adaptive sampler. It needs neither Lemma 1 nor the two compact LP services. The paper's Theorems 4 and 11 still combine the large-instance branch with cited Lemma 1. There is no internal proof of the cited small-OPT runtime in v3. The separate [finite approximation verification](AUTHOR-REVIEW.md) proves the combined tail with exact fallbacks. An efficient implementation of that alternative still relies on the external polynomial rational LP theorem and on implementation costs. The geometric lower-bound replacements and the scan model for Theorems 3 and 9 remain as described in the statement map.
