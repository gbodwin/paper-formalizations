# Reachability Preservers · Approximation review

**Amir Abboud and Greg Bodwin, arXiv 1710.11250v3, Theorems 4 and 11**
[Target paper](https://arxiv.org/pdf/1710.11250v3) · 22 November 2023 · Unweighted Directed Steiner Network

**Finding.** Lean proves an explicit finite approximation and failure bound for a construction using both guarded LP services. There is no remaining LP optimality, certificate availability or solver success premise for that bound. The paper also requires polynomial time. The formalization leaves that part open. The exact fallback can be prohibitively expensive.

## What the strongest checked statement says

Read `verification/Author.lean` first. It imports the unchanged 148-module library. Its statements use a new predicate on labeled directed graphs requiring a subgraph and reachability equivalence in both directions for each requested pair. This agrees with v3 Definition 2 at lines 144–150 for unit weights. Requests with equal endpoints hold by reflexivity. Unreachable pairs cannot become reachable in a subgraph.

Fix n ≥ 2, a directed graph G on n vertices, any set P of distinct ordered requests, an integer b ≥ 1 and a natural c. Form the multiset Z by combining the thin sampler and the small-instance construction of height 3b, applying the selector and comparing with G. Each occurrence has the same weight. Repeated output graphs retain their multiplicities.

**Author.tail** proves that Z is nonempty and every output is valid. Call J bad if there is **any** valid subgraph A for which

    |J|^(7b) > K(b,c) n^(4b+7) |A|^(7b).

Then n^c times the number of bad occurrences is at most |Z|. Here |J| counts edges, and K is the fully expanded positive integer in `Author.constant`. It depends only on b and c. The proof obtains a minimum preserver by finite minimization internally. The algorithm has no optimum or regime bit as input.

**Author.without_proposals** specializes both services to a function returning zero for every field. For c ≥ 1 it proves the same tail and exhibits existence of an outcome satisfying the bound simultaneously against all valid A. The zero function cannot satisfy the normalization field of a requested LP. Exact fallbacks handle those requests. The theorem does not promise efficient search for a good occurrence.

Taking a positive root gives a factor K(b,c)^(1/(7b)) n^(4/7+1/b) with failure fraction at most n^(-c). For fixed ε > 0 choose fixed b with 1/b ≤ ε and fixed c ≥ 1. This last interpretation is elementary mathematics outside the powered Lean statement. At c = 0 the tail bound is vacuous. At optimum zero the powered inequality requires zero edges on every good occurrence, without division by zero. Empty and singleton vertex sets need only the empty graph and lie outside the n ≥ 2 statement.

## Where the construction differs from the source

- **Balance.** V3 lines 821–826 and 947–962 motivate α = 3/35, giving the split OPT⁷ < n⁵ versus OPT⁷ ≥ n⁵. The threshold k is the least integer satisfying n⁴ ≤ k⁷. The short-route depth is ⌊k²/n⌋+1. This verifies the balanced specialization. It does not establish Lemma 1 uniformly in α.
- **Large instances.** Count starts and ends separately after discarding trivial requests. Each has size at most OPT, while their union can have twice that size. The comparison at v3 lines 930–941 requires 1/5+α ≤ 11/20+α/4, hence α ≤ 7/15. The balancing value meets this condition. The issue in the wider printed calculation does not refute the headline ratio. A [separate follow-up](LEMMA-THREE.md) repairs Lemma 3 over the full printed range using shortest paths and a threshold sweep. The joint theorem and LP runtime qualifications here are unchanged.
- **Short routes.** In [22], arXiv 1607.06068v1, p. 9, equations (1)–(5), each request individually sums use of each moving edge over all layers. The graph pays one capacity per edge. Waiting is free after dropping paid self-loops. The implementation may retain a redundant capacity column for a loop. The specialized proof uses actual served counts in the Algorithm 4 comparison. A single ordinary aggregate-capacity flow would solve a different problem.
- **Rooted competitors.** The comparison credits a competitor for paths through the specified root. The output gets credit for every requested connection it actually serves. The proof uses a unit-cost height argument and prefix copies. Many prefixes can project to one original vertex. For example, distinct branches r → a → v and r → b → v form a tree on prefixes but merge to indegree two at v under projection. No general weighted theorem about [13] follows.

## Challenges to the proof

**Could adaptation multiply the failure probability?** In `Fresh.lean`, equal replication makes all conditional distributions have a common size without changing their relative weights. For a nonempty residual the two local failure allowances of n^(-(c+3)) fit inside n^(-(c+2)) since n ≥ 2. The actual rooted family is deterministic with zero local failure. `AdaptiveLP.lean` and `CombinedLP.lean` use at most |P| ≤ n² rounds. At the outer selector only one OPT regime needs its candidate to succeed. `Joint.combined` bounds the failure by that branch's marginal, with no second union loss. A legal tape yields a supported output by `Layer.supported`. An arbitrary legal tape need not sample this distribution. A physical random-bit generator is outside the theorem.

**Can negative auxiliary variables fake a rooted solution?** For a fixed gate vector, `Sparse.projection` quantifies over signed rational incidence levels and gains. Each level is bounded above by the recursive load, and each gain by both endpoint loads. The canonical nonnegative loads and their pairwise minima attain those bounds. The objective only charges gates. This proves exact projection onto the internal expanded rational gate LP. A literal equivalence to the original weighted LP of [13] is outside scope. With h positive, the template has at most 2(3(n+1))^h+1 nodes. Its size is polynomial for fixed h = 3b. The degree can grow as ε shrinks.

**Can direct routing replace the flow LP?** The shortcut requires positive depth and q > 0 requests, all with distinct endpoints within each pair, distinct sources across pairs, and at least q/2 requested edges present. It spends exactly q/2 using a source-cut dual. Removing the distinct-source guard fails in general. For example, take all nine direct demands across a three-by-three bipartition and add a common two-step hub. Direct cost is 9/2. Six spokes of capacity 1/2 serve all nine demands at level 1/2 at total cost 3. Rejection of the guard selects the general service, so this is a counterexample only to enlarging the shortcut's domain.

**Is optimality being assumed?** For a matrix with objective cᵀx and constraints Ax+d ≥ 0, the checker verifies primal inequalities, nonnegative z, Aᵀz = c and cᵀx = −dᵀz. For every feasible y the difference cᵀy − cᵀx equals zᵀ(Ay+d) ≥ 0. The homogeneous records additionally encode nonnegative slacks and signed primal parts with a positive common denominator. `Short.LP.checked` derives the constraints from integer equations. The flow conversion proves exact subtraction and cross-scale comparison. Structural feasibility tests use the number of close pairs for flows and full-capacity funds for rooted templates. Rejected proposals trigger verified finite producers. No correct-proposal premise enters `Layer.combined`.

**What about real optima?** Lean quantifies over rational assignments and, for decoded flows, natural numerators with a positive integer scale. The same accepted rational primal-dual data certify the optimum against real competitors of the identical finite matrix by the displayed identity over the reals. This is a mathematical corollary. The project has no general real LP equivalence theorem and makes no claim about floating-point tolerances.

## Runtime boundary

| Claim | Status |
|---|---|
| Compact integer matrix and existence of short exact witnesses | Proved for both services on their stated feasible domains |
| Exact verification, constructive finite fallback and refinement | Proved, with no general polynomial fallback bound |
| Logical proposal count | At most n² rounds. Each round has at most one flow proposal and n root slots. Combined charge ≤ n²(n+1) |
| No expensive fallback under a correct exact feasibility routine | Proved under `Short.Correct`, which carries no runtime or output-length bound |
| Exact polynomial-time solution of rational inequalities | External mathematical theorem for explicit binary arrays |
| Polynomial runtime of this entire implementation | Open |

The external theorem needed is the exact feasibility and solution version of polynomial-time rational linear programming, for example Schrijver, *Theory of Linear and Integer Programming*, chapter 13. Convert H y = 0, y ≥ 0 and one pivot equal to 1 into at most 2R+D+2 weak inequalities for R equations and D fields. On the explicit fixed-height representations this gives a mathematical polynomial-time route to each individual optimization, conditional on applying the external theorem and implementing the finite arrays. Solver output length is bounded by its external time bound. A Boolean decision or a small numerical residual is insufficient. No foreign solver or result has been added as a Lean axiom. The cost of indexing, caching, arithmetic throughout rounding, exact sampling and compiled execution remains to be verified. The finite law itself is a counting device.
