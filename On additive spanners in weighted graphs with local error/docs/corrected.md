# Theorem 1.5 · corrected two-sample construction

The source is the pinned [arXiv v2](source.md), L149–151 and L865–898. This is a correction to the construction and sampling argument. The headline existence, simultaneous local error and asymptotic sparsity are unchanged. Use `import LocalError.Corrected` to load the complete project. The new results below are in LocalError.Raised.

## Replacement for the sampling paragraph

On a nonempty n-vertex graph take r = ⌈n^(1/5)⌉, d = r² and k = ⌊n/r⁴⌋. Start with the d-light seed. Independently propose each vertex in the tree sample at rate min(1,6d/n) and in the connector sample at rate min(1,6/d). For each sample independently reject a proposed set if its size exceeds four times its own expected size before rejection. Redraw the entire set, subject to the finite retry budget below. Use one shortest-path tree per selected first-sample vertex. For every ordered pair of vertices in the same second sample buy a shortest route missing at most k edges from the initial seed, if feasible. Discard a trial if either sample runs out of attempts. Take the union over independent trials.

The counterexample in Clique.uncapped applies to a worst-case size reading without caps. The earlier mean caps remain in DP.packed and originalRateAll. They correspond to a different law. The corrected program is Raised.wide_packed.

## Exact conditional analysis

For numerator b and denominator t>0 put u=min(b,t). A raw labeling assigns each vertex an independent uniform element of Fin t. Select labels below u. The accepted set S of labelings is defined by cardinality at most m=⌊4nu/t⌋. The order of operations matters. The first moment from Bernoulli.mean is exactly nu/t. The number of rejected labelings is at most one quarter of all labelings by accepts_three. The mean here is always taken after clipping and before conditioning.

Let A satisfy t≤2|A|b. In the clipped case A is nonempty and all its vertices are selected. In general t≤2|A|u and m≥2. Among accepted labelings, optionally restrict to those already hitting another neighborhood. On that restricted space reserve one witness to the prior hit.

* Below capacity, change a label of a missed vertex in A to one of the u selected labels. The new unique hit and the old label recover the change. There are at most t preimages per hit for |A|u choices per miss.
* At capacity, swap a missed label in A with a selected one outside the protected witness. There are at least |A|(m−1) choices and at most n preimages per hit. No disjointness between neighborhoods is required.
* Since 4nu < t(m+1) ≤ 2|A|u(m+1) and m≥2, n ≤ 2|A|(m−1). Each class of misses is at most twice the number of hits. Thus hit_step gives success at least 1/5, including after protecting one hit. joint_hit gives at least 1/25 for both on a common accepted draw. No post-rejection independence of vertices is assumed.

For any event X⊆S, the exact finite conditional probability is |X|/|S|. Equivalently one can count raw labels by subsets R with multiplicity u^|R| (t−u)^(n−|R|). For a joint hit the numerator counts the accepted sets meeting both neighborhoods. exact_law proves the identity |first accepted in X|·|S| = |X|·|passing tapes|, with both denominators positive. wide_sample_spec proves the first accepted row actually returned by the algorithm. The finite horizon is 2(nu+t) rows. Each tape passes with probability at least 1/2. The two tapes are independent.

## Application to all ordered demands

The earlier dividedPlan with m=0 end purchases separates a long path with at least k+1 missing edges from the connector case. In the former, a tree neighborhood D satisfies d(k+1)≤6|D|. Hence n≤6d|D|. In the latter, each endpoint neighborhood has 12|A|≥d. These are precisely the single and joint thresholds. A tree hit gives +2W, and the two endpoint hits give +4W by an admissible constrained connector. The same initial missing-edge budget applies even after other purchases. These arguments are sufficient for every host shortest tie. Unreachable demands have no shortest witness.

Each trial adds at most nd seed edges, 24dn tree edges and (24r³)²k ≤ 576nd connector edges. For the last inequality use r⁴k≤n. These conservative counts give 601nd. The existing ConstantTrial interface weakens 1/25 to 1/81. The two finite tape pass rates give at least 1/324 unconditional success for each pair. Group 1600 trials per block. Since 128·323^1600 ≤ 324^1600, j independent blocks fail on some pair with probability at most n²/128^j. This includes inner exhaustion. The union has at most 961600 j n r² edges on every draw. As r⁵≤32n, the fifth power of its size is at most (3846400 j)⁵ n⁷.

| Result | Scope |
| --- | --- |
| real_all | Arbitrary finite positive real networks on a complete duplicate-free vertex listing with n>0. Trees and constrained routes use mathematical choices. |
| corrected15 | Existence with j=floor(log₂(n²))+1. The empty graph uses the empty output directly. |
| wide_packed_spec | Concrete positive-rational graph and uniform packed words. For any P, all failures lie in a set of fraction ≤2^(−q)+|P|/128^j, including outer decode exhaustion. |
| wide_all_costs | For p≥0 set q=p+1 and j=floor(log₂(n²))+1+q. All pairs simultaneously succeed outside a set of fraction ≤2^(−p). Every input meets the deterministic cost and size bounds. For inverse-polynomial failure take p proportional to log n. |

The [operation model](runtime.md) is unchanged except for one additional scalar multiplication per sample, charged separately even on failures. The count field samples retains the prior accounting convention. Raised.total adds 2·1600·j to Meter.charge and Raised.budget adds 2·Meter.visits to its polynomial bound. Clipping can be computed once per sample and shared by the capacity and label tests. Packed digits, neighbor slots and relaxation operand bounds are unchanged. This states no physical randomness, bit-operation total or machine running time.

## Review and checks

The new graph proof uses one common Purchases interface. The real proof instantiates it by the proved finite choice constructions. dp_stack instantiates it by executable relaxation. The call graph check reaches DP.sweep, Raised.cap and Bernoulli.consume from Raised.wide_packed. No prior Lean source was changed.

The separate AI reviewer checked L865–898, the protected exchange, cap arithmetic, small inputs, graph refinement and constants. For n=1 the packed label can have width zero. For n=2, d=4 and k=0, every host edge is in the seed. At n=25 the first cap is 96 and the previous mean-cap exhaustion illustration no longer applies. At n=1027 the caps are 600 and 985, with 985 differing from 4⌊6162/25⌋=984. ExampleRaised exercises both acceptance and exhaustion and the two smallest positive graph sizes. The exact integer checks cover 211081 triples of neighborhood sizes and union sizes, including 45167 under active caps, five raw labeling enumerations, and 2174 rounding cases. See verification/raised-tests.log.

The [ledger](final-ledger.md), [crosswalk](statement-map.md) and [source digests](source-digests.json) account for the other six conclusions, the twelve numbered lemmas, contextual claims and earlier repairs. The pinned work does not change the 1.4 deterministic or sampled coefficients.
