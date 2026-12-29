# Third audit · Original rates and the deletion proof

This checkpoint extends the prior result without modifying any of its Lean files. It uses the existing [arXiv 2103.09731v2](https://arxiv.org/pdf/2103.09731v2) extraction. Section hashes and the raw-byte limitation remain recorded in source-digests.json.

## What the probability statement can mean

Page 11 conditions a Bernoulli sample on its size being at most its expectation. The stated unconditioned lower bound fails for n=4, dℓ=12, and a target of two vertices. The fair sample has 11 admissible outcomes. Four avoid the target, so success is 7/11, below 3/4. This is a witness against the sampling inference taken in isolation. The four-vertex example is not presented as a graph instance realizing those path parameters. For an example with threshold dℓ≤n and matching target size, take n=12 and dℓ=12. The same event has 2510 admitted draws and 848 misses, for success 1662/2510, again below 3/4. The algorithm only requires a constant success probability.

Use independent uniform labels f(v) in Fin t and any B of size k≤t. Keep the coordinates with labels in B, accepting at most m=floor(nk/t). This is the printed rate k/t and rejection cap. An independent accepted draw is uniform over accepted labelings. The counting proofs apply to that finite conditional distribution. No premise about independence after rejection is used.

For a missed target A there are two cases.

1. Below capacity, choose x in A and b in B. Set f(x) to b. The result hits A uniquely at x, so the output and the former label at x reconstruct the input and both choices. There are at most t preimages per successful output.
2. At capacity, choose x in A and an unprotected selected y. Swap their labels. The unique hit identifies x and knowing y recovers the input. There are at most n preimages per successful output. To preserve a previous hit, protect one witness before making the swap.

For k|A|≥t this gives a single success fraction of at least 1/5. For each of two targets of size at least t/(2k), when m≥2, applying the protected estimate twice gives joint success at least 1/81. This works even for overlapping targets. The capacity condition is real. If only one vertex is allowed then disjoint targets cannot both be hit. A rate above one is clipped to one, when all vertices are selected.

## Parameters and graph purchases

* Theorem 1.3 uses d=ceil(p^(1/3)), m=floor(n/d²), ℓ=m+1. A short missing set has size less than ℓ. The rate is min(1,6/(dℓ)) and the cap is the floor of the mean. The complementary case includes equality, a gap in the printed strict inequalities. At most 8nd edges are charged in one round.
* Theorem 1.4 uses r=ceil(p^(1/7)), d=r², b=r³, m=floor(n/r⁵), ℓ=max(1,m), k=floor(n/d²). The first rate is min(1,6d/n). The second is min(1,6/(dℓ)). Each cap is the floor of the corresponding mean. For d≤n, dℓ≤n and the endpoint capacity condition before clipping holds. Larger d yields every edge in the initialization. The first sample gives trees and one common second sample gives constrained connectors. The bound is 153nd edges in one round.
* Theorem 1.5 uses r=ceil(n^(1/5)), d=r² and m=0, hence endpoint denominator d. The code applies the same size filter to both draws even though §3.3 omits it when stating the rates. This supplies a deterministic size bound for each accepted draw. The independent repetition estimate is n²/128^j for j blocks of 400 draws of the pair of accepted samples.
* The revision retains the earlier convention of freezing the initial missing sets, paying the full path for up to 2m missing edges in the +4 method, and using complete purchased segments. It chooses the smallest peak among shortest paths. All ties are covered by the conclusion. No claimed polynomial implementation depends on being able to enumerate the finite outcome space.

The proof of ConstantTrial.amplify uses 128·80^400 ≤ 81^400. Trial.slack averages the residual cardinality over the finite draws. Pairwise iteration on the residual gives explicit exponents for every finite p including zero. The all-pairs argument uses a union bound. The earlier raised-cap and greedy proofs remain available as independent alternatives.

## Longest-first packing on pages 16–17

Each missing edge e has a designated initial endpoint u(e) and coordinate x(e) along the oriented shortest walk. The assigned half-open intervals have disjoint interiors. The Delete relation selects any maximum-weight e, removes all remaining f with host distance from u(e) to u(f) at most r=2αw(e), and recurses on exactly the survivors. A run exists and the bounds apply to every run. Shortestness puts the left endpoints of the deleted intervals within [x(e)−r,x(e)+r]. No interval extends farther right than x(e)+r+w(e). The total removed weight is therefore at most (1+4α)w(e). This explains the extra one in that coefficient.

The selected centers have disjoint sets of vertices reachable through at most αw(e) tree edges. The proof actually counts hops using a second cost function and converts back by the unit upper bound on tree edges. Summing and using 0<α≤1 gives the printed αz/10 guarantee, with z the total weight of missing edges. The original peak upper bound W must also be at most the number of vertices, as justified by the scaling and subdivision conventions. The proof is separate from the older uniform-radius and weighted-mass arguments.

## Mean-cap checkpoint cost proofs

The [executable extension](executable.md) subsequently removes the deletion distance query and checks sampling charges through an all-pairs bound. This section describes the earlier abstract counts.

drawBudget sums the number of attempts until acceptance or a fixed horizon j over all independent labelings. The mean is at most nk+t for every j. This is a bound on complete labeling draws, not on fair random bits. Delete.work charges two inspections per candidate per iteration and bounds the total by q(q+1) for q initially missing edges. This assumes a distance query is available. These bounds do not count shortest-path computation, constrained path search, numerical representation, observation of slack, or every operation in completion. There is no end-to-end polynomial-time, executable extraction or bit-complexity theorem.

scripts/Contract.lean rechecks the exact printed-rate headline exponents and finite sampling events against explicit graph and label predicates. scripts/original_checks.py uses a separate binomial calculation with arbitrary intersection sizes and independently simulates every maximum-weight tie in its test family, with rational arithmetic. These are independent checks within this process. No outside reviewer is claimed. The earlier scope audit records the other corrected premises and figure-based reading of Lemma 12.
