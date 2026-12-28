# Proof map for arXiv 1505.05630v1

Source links use physical PDF pages. L labels refer to the recorded reader extraction. See [the range hashes](ranges.tsv) and [the full index with module hashes](crosswalk.json).

Each entry links to the first line of the named declaration. A repaired entry identifies a proof or statement change. Conditional entries identify an external premise. A counterexample concerns the printed rule.

### Theorem 1 · first spanner

**Proved** · [p. 7 · L357–362](https://arxiv.org/pdf/1505.05630v1#page=7) · [`Tradeoffs.lean · first_tradeoff`](../SparseV1/Tradeoffs.lean#L59)

All real ε in [0,1]. At most 16 n^(1+ε) edges and additive error 6(2L+8) n^((1−ε)/2). The proof uses a revised strip rule.

### Theorem 2 · emulator

**Proved** · [p. 8 · L403–411](https://arxiv.org/pdf/1505.05630v1#page=8) · [`Tradeoffs.lean · emulator_tradeoff`](../SparseV1/Tradeoffs.lean#L77)

All real ε in [0,1/5]. At most (16+20R²) n^(1+ε) edges and additive error (132L+562) n^((1−2ε)/3). Shortcuts join reachable terminals only.

### Theorem 3 · second spanner

**Proved** · [p. 8 · L412–419](https://arxiv.org/pdf/1505.05630v1#page=8) · [`Tradeoffs.lean · second_tradeoff`](../SparseV1/Tradeoffs.lean#L93)

All real ε in [0,1/4]. At most (16+48R) n^(1+ε) edges and additive error (132L+562) n^((2−5ε)/3). Uses the terminal-pair construction.

### Definitions 1–2 · additive case

**Proved** · [p. 3 · L200–209](https://arxiv.org/pdf/1505.05630v1#page=3) · [`First.lean · Spans`](../SparseV1/First.lean#L8)

Finite simple undirected graphs on the same type, subgraph order and both edist inequalities. No assumption of connectivity. Mixed and multiplicative cases are background.

### Definition 1 · emulator semantics

**Proved** · [p. 3 · L200–209](https://arxiv.org/pdf/1505.05630v1#page=3) · [`Final.lean · Emulates`](../SparseV1/Final.lean#L63)

Weights are G distances summed on E walks. An infimum over walks handles disconnection. See weight, weighted, noncontract and lift_path.

### Shortest paths · finite ranking

**Proved** · [p. 3 · L191–199](https://arxiv.org/pdf/1505.05630v1#page=3) · [`Choice.lean · ranked_exists`](../SparseV1/Choice.lean#L192)

A vertex weight greater than the total of all earlier weights distinguishes different vertex sets.

### Shortest paths · simultaneous tie rule

**Proved** · [p. 3 · L191–199](https://arxiv.org/pdf/1505.05630v1#page=3) · [`Choice.lean · best_exists`](../SparseV1/Choice.lean#L196)

For every pair in the same component there is a shortest track of minimum trace weight. Best.restrict splices any cheaper subsegment into the whole path.

### Shortest paths · consistency and reversal

**Proved** · [p. 3 · L191–199](https://arxiv.org/pdf/1505.05630v1#page=3) · [`Choice.lean · shared`](../SparseV1/Choice.lean#L155)

Two chosen paths containing a pair of vertices agree between them in either direction. The distance from the first vertex determines the order on the common trace.

### Shortest paths · full catalogue

**Proved** · [p. 3 · L191–199](https://arxiv.org/pdf/1505.05630v1#page=3) · [`Choice.lean · catalogue`](../SparseV1/Choice.lean#L186)

The pool contains the short designated paths and has interval intersections. Best.available includes every short restriction. Applies to arbitrary finite graphs.

### Alternative tie rule in the revised proof

**Repaired** · [p. 3 · L191–199](https://arxiv.org/pdf/1505.05630v1#page=3) · [`Track.lean · track_exists`](../SparseV1/Track.lean#L35)

Choose a shortest walk minimizing absent edges for the final strip graph. Splicing shows that an exact shortcut forces its first edge to be present. No global consistent tie-breaking assumption enters the main results.

### Algorithm 1 · clustering

**Proved** · [p. 4 · L216–225](https://arxiv.org/pdf/1505.05630v1#page=4) · [`Original.lean · cluster`](../SparseV1/Original.lean#L14)

Existence of a maximal packing with internal centers and exactly e vertices per star. Every star can be chosen in any order because its vertices are disjoint from earlier stars. No time bound.

### Claim 1 · residual edges

**Proved** · [p. 4 · L235–236](https://arxiv.org/pdf/1505.05630v1#page=4) · [`Original.lean · claim_one`](../SparseV1/Original.lean#L56)

Counts the actual undirected edges induced by unmarked vertices, at most ne. Only unmarked centers must satisfy the stopping degree condition.

### Clustering used in the new proofs

**Repaired** · [p. 4 · L216–225](https://arxiv.org/pdf/1505.05630v1#page=4) · [`SubsetPlusTwoConstruction.lean · clusteringCertificate_exists`](../SparseV1/SubsetPlusTwoConstruction.lean#L12)

Disjoint e-neighbor clusters allow an external center. Keep star edges, internal edges and all edges with a free endpoint, at most 2ne. Each missing edge then has clustered endpoints.

### Algorithm 2 · exact loop

**Proved** · [p. 5 · L244–255](https://arxiv.org/pdf/1505.05630v1#page=5) · [`Original.lean · finish`](../SparseV1/Original.lean#L97)

History adds paths meeting at most m strips and exactly m clean clusters. The finite candidate family R supplies the length cutoff. For m positive some legal history stops. No global path-selection hypothesis is needed for this combinatorial fact.

### Lemma 1 · printed choice rule

**Proved** · [p. 5 · L258](https://arxiv.org/pdf/1505.05630v1#page=5) · [`Original.lean · strip_union_bound`](../SparseV1/Original.lean#L191)

Every legal history in a nested geodesic catalogue has a covering subgraph with at most 2n edges. Clustering.measure bounds the number of clusters for e ≥ 1. Choice.catalogue supplies the geometric condition.

### Definition 3 · clean clusters

**Proved** · [p. 5 · L276–282](https://arxiv.org/pdf/1505.05630v1#page=5) · [`Strip.lean · clean`](../SparseV1/Strip.lean#L25)

Subtract every cluster meeting the union of the strip vertex sets. meet, area and seg are the underlying finite-set operations.

### Strip creation used in all three proofs

**Repaired** · [p. 5 · L244–255](https://arxiv.org/pdf/1505.05630v1#page=5) · [`Strip.lean · create`](../SparseV1/Strip.lean#L128)

Construct an extremal state maximizing dirty clusters. A segment touching at least m plus its old-vertex exits in new clusters could be bought using buy and gain. Saturation rules this out. Every subfamily of t strips touches at least mt clusters.

### Multiplicative subroutine [2]

**Proved** · [p. 5 · L276–282](https://arxiv.org/pdf/1505.05630v1#page=5) · [`Mult.lean · small_mult`](../SparseV1/Mult.lean#L11)

Maximize edges subject to high girth. A short complementary path witnesses coverage of every missing edge. Moore.moore_edge_bound yields at most 4n edges and edge stretch 2L. Only the required specialization is proved.

### Lemma 2 · direct hits fail

**Counterexample** · [p. 6 · L283–286](https://arxiv.org/pdf/1505.05630v1#page=6) · [`Run.lean · loss`](../SparseV1/Run.lean#L64)

Lean triangular ladder. The x row has no direct strip or clean-cluster hits. Its input distance is B−1 and both output distances are 2(B−1). Take k = 1. See family for unbounded loss.

### Ladder · consistency of choices

**Proved** · [p. 3 · L191–199](https://arxiv.org/pdf/1505.05630v1#page=3) · [`Rail.lean · coherent`](../SparseV1/Rail.lean#L193)

Any two geodesics with the same endpoints have the same vertex set. Their order follows from distance from the start. EmptyRun.select supplies existence.

### Ladder · interval intersections

**Proved** · [p. 3 · L191–199](https://arxiv.org/pdf/1505.05630v1#page=3) · [`Rail.lean · interval`](../SparseV1/Rail.lean#L151)

An internal vertex separates the two sides. Every geodesic containing the endpoints contains the segment. Applies even above the cutoff. See catalogue for short paths.

### Ladder · columns

**Proved** · [p. 4 · L216–225](https://arxiv.org/pdf/1505.05630v1#page=4) · [`Columns.lean · clustering`](../SparseV1/Columns.lean#L23)

All q-vertex columns are disjoint stars centered at y. They cover the graph, so the stopping condition holds and no unclustered edges remain.

### Ladder · actual strip choices

**Proved** · [p. 5 · L244–255](https://arxiv.org/pdf/1505.05630v1#page=5) · [`Columns.lean · all_strips`](../SparseV1/Columns.lean#L54)

Each y–z edge is an eligible strip with one fresh cluster and no earlier intersection. See no_clean and stopped for termination.

### Ladder · multiplicative greedy order

**Proved** · [p. 5 · L276–282](https://arxiv.org/pdf/1505.05630v1#page=5) · [`Order.lean · order`](../SparseV1/Order.lean#L66)

Every omitted tree edge separates its endpoints in every partial tree. Insert this tree first. Each remaining edge has stretch two, and the tree costs at most 2n edges. Proves the edge criterion for every stretch ≥ 2.

### Ladder · graph distances

**Proved** · [p. 6 · L283–286](https://arxiv.org/pdf/1505.05630v1#page=6) · [`Chain.lean · row`](../SparseV1/Chain.lean#L66)

Input column and retained-graph height bound progress per edge. Explicit paths attain those lower bounds on the x row.

### Lemma 2 · sufficient local premise

**Repaired** · [p. 6 · L283–286](https://arxiv.org/pdf/1505.05630v1#page=6) · [`LocalRepair.lean · corrected`](../SparseV1/LocalRepair.lean#L25)

Cover only the starts of missing steps by radius-three neighborhoods of t exact strips or diameter-two clusters. At edge stretch s the additive loss is at most (9s+6)t. Taking t = O(k) recovers the conclusion.

### Lemma 2 · routing repair

**Repaired** · [p. 6 · L283–286](https://arxiv.org/pdf/1505.05630v1#page=6) · [`Route.lean · route_cost`](../SparseV1/Route.lean#L75)

A label is a clean cluster or a strip enlarged by all its touched clusters. Jump to the last occurrence of the label and pay one base step. Each label costs at most 2L+8. The route proof does not count direct hits alone.

### Lemma 3 · short remainder

**Counterexample** · [p. 7 · L339–354](https://arxiv.org/pdf/1505.05630v1#page=7) · [`Original.lean · short_remainder`](../SparseV1/Original.lean#L350)

Lean proves a one-vertex example for every positive cutoff, m=2 and k=1. The last incomplete block need not force any distance. See the review for growing examples.

### Lemma 3 · unbounded violation

**Counterexample** · [p. 7 · L339–354](https://arxiv.org/pdf/1505.05630v1#page=7) · [`Remainder.lean · remainder_family`](../SparseV1/Remainder.lean#L8)

One complete graph for every requested size threshold and constant. Take a single cluster, d = n and m = 2. A path of length one meets one clean cluster and no strips.

### Lemma 3 · retained range

**Repaired** · [p. 7 · L339–354](https://arxiv.org/pdf/1505.05630v1#page=7) · [`Original.lean · lemma_three`](../SparseV1/Original.lean#L337)

The original stopping rule gives length ≥ kd/(4m) when k ≥ 4m and fewer than k/2 strips are hit. The proof uses interval intersections and available short segments supplied by Choice.

### Lemma 3 · original stopping rule

**Repaired** · [p. 7 · L339–354](https://arxiv.org/pdf/1505.05630v1#page=7) · [`Original.lean · blocks`](../SparseV1/Original.lean#L274)

Under availability of short designated subsegments and interval intersection, kd ≤ length·m + (hits+m)d. See lemma_three for the kd/(4m) bound when k≥4m and hits<k/2. Uses a clean pivot.

### Lemma 3 · replacement bound

**Repaired** · [p. 7 · L339–354](https://arxiv.org/pdf/1505.05630v1#page=7) · [`Count.lean · sections`](../SparseV1/Count.lean#L9)

Split a segment of length at most qd into sections. At most (q+1)m plus exits clean clusters are met. distinct_exits injects exits into the nearby strips for paths chosen by track_exists.

### Claim 2 · capped number of clean clusters

**Proved** · [p. 7 · L363–400](https://arxiv.org/pdf/1505.05630v1#page=7) · [`Original.lean · claim_two`](../SparseV1/Original.lean#L261)

A prefix meeting exactly m clean clusters would still be eligible. In claim_three the strip-count hypothesis follows from packing and n ≤ m²e. The cutoff n includes all geodesics.

### Theorem 1 · alternate integer construction

**Repaired** · [p. 7 · L357–362](https://arxiv.org/pdf/1505.05630v1#page=7) · [`First.lean · theorem_one`](../SparseV1/First.lean#L12)

For n ≤ m²e a revised purchase rule yields at most 3m route labels. The next entries treat the source construction separately.

### Algorithm 3 · edge bound

**Proved** · [p. 7 · L363–400](https://arxiv.org/pdf/1505.05630v1#page=7) · [`Printed.lean · before`](../SparseV1/Printed.lean#L45)

The exact union of the multiplicative graph, all induced strip edges and all unclustered-to-unclustered edges adds at most 2n + ne. Consecutive vertices are the only adjacent pairs on a geodesic.

### Claim 3 · local charging

**Repaired** · [p. 7 · L363–400](https://arxiv.org/pdf/1505.05630v1#page=7) · [`Printed.lean · claim_three_path`](../SparseV1/Printed.lean#L93)

If a step is absent, at least one endpoint is clustered. A clean cluster or an intersecting strip provides an anchor within three input edges. Charge all strips, including those reached indirectly.

### Claim 3 · all legal outputs

**Repaired** · [p. 7 · L363–400](https://arxiv.org/pdf/1505.05630v1#page=7) · [`Printed.lean · claim_three`](../SparseV1/Printed.lean#L132)

For any compliant paths, cluster packing, stopped strip history and multiplicative subgraph with edge stretch s, the additive error is at most 2m(9s+6).

### Algorithm 3 · simultaneous witnesses

**Proved** · [p. 7 · L363–400](https://arxiv.org/pdf/1505.05630v1#page=7) · [`Printed.lean · algorithm_three`](../SparseV1/Printed.lean#L155)

Supply path choices, clustering, history, stopping and a multiplicative graph with at most 4n edges. The cutoff n represents infinity on shortest paths.

### Claim 3 · real parameters

**Repaired** · [p. 7 · L363–400](https://arxiv.org/pdf/1505.05630v1#page=7) · [`Consequences.lean · first_printed`](../SparseV1/Consequences.lean#L11)

The printed selection rules with ceilings give 14 n^(1+ε) edges and error at most 4(18L+6) n^((1−ε)/2). Proof bypasses the false Lemma 2.

### Alternative hitting construction

**Proved** · [p. 8 · L420–440](https://arxiv.org/pdf/1505.05630v1#page=8) · [`Zone.lean · all_hits`](../SparseV1/Zone.lean#L6)

Iterated half-coverage for the revised zones gives (floor(2n/r)+1)k selected vertices when the number of demands is below 2^k.

### Lemma 4 · greedy work

**Proved** · [p. 8 · L420–440](https://arxiv.org/pdf/1505.05630v1#page=8) · [`Greedy.lean · greedy_bound`](../SparseV1/Greedy.lean#L60)

Every maximizing run has a geometric residual bound and an incidence-table operation bound. greedy_run proves existence for every fuel value.

### Lemma 4 · hitting every demand

**Proved** · [p. 8 · L420–440](https://arxiv.org/pdf/1505.05630v1#page=8) · [`Greedy.lean · lemma_four`](../SparseV1/Greedy.lean#L104)

For |Q| < 2^k and minimum size at least r > 0, floor(n/r)+1 rounds per bit suffice. Choose k = 1+floor(log₂ |Q|) for a nonempty family. Empty families can stop immediately.

### Lemma 4 · random sample

**Proved** · [p. 8 · L420–440](https://arxiv.org/pdf/1505.05630v1#page=8) · [`Greedy.lean · sampling`](../SparseV1/Greedy.lean#L135)

Among uniform tuples of (floor(n/r)+1)k draws with replacement, at most |Q|/2^k of the mass misses some set. Choose the extra bits according to the desired confidence.

### Terminal-pair replacement for [12]

**Proved** · [p. 8 · L420–440](https://arxiv.org/pdf/1505.05630v1#page=8) · [`SubsetPlusTwoFold.lean · integer_subset_construction`](../SparseV1/SubsetPlusTwoFold.lean#L90)

Actual terminal pairs get +2 for at most 8ns edges if |T|≤s² and s≥1. The text's stronger terminal-to-all definition is not used. Public CGK proof dependencies are included and audited.

### Ladder · exact parameters

**Proved** · [p. 8 · L441–468](https://arxiv.org/pdf/1505.05630v1#page=8) · [`Failure.lean · parameters`](../SparseV1/Failure.lean#L25)

At ε = 1/p for p = 5 or 4 and n = q^p, the printed e, m, d are q, 1, q. Includes the real exponents μ and Δ.

### Algorithm 4 · demand rule

**Counterexample** · [p. 9 · L469–517](https://arxiv.org/pdf/1505.05630v1#page=9) · [`Run.lean · run`](../SparseV1/Run.lean#L40)

Lean checks a legal empty-demand run. Every geodesic hits at most two strips and no clean clusters. For q ≥ 5 the threshold is never reached. Open EmptyRun for all conditions.

### Ladder · qualifying paths

**Proved** · [p. 9 · L469–517](https://arxiv.org/pdf/1505.05630v1#page=9) · [`Columns.lean · atMostTwo`](../SparseV1/Columns.lean#L102)

A path can visit a strip only in an endpoint column. See contact for the internal-vertex argument.

### Algorithm 4 and 5 · empty continuations

**Proved** · [p. 9 · L469–517](https://arxiv.org/pdf/1505.05630v1#page=9) · [`Run.lean · continuations`](../SparseV1/Run.lean#L104)

The demand family is empty independently of the demand generator. Empty T is a hitting set. No terminal pair exists, and the empty graph meets even the source-to-all condition. This uses the natural empty-family extension of hittingSet.

### Algorithm 4 · first crossing

**Proved** · [p. 9 · L469–517](https://arxiv.org/pdf/1505.05630v1#page=9) · [`Demands.lean · requests`](../SparseV1/Demands.lean#L64)

For each reachable ordered pair triggering the guard, choose the least triggering prefix. If both tests fire, the strip branch takes priority. Empty inputs create no requests.

### Algorithm 4 · terminal selection

**Proved** · [p. 9 · L469–517](https://arxiv.org/pdf/1505.05630v1#page=9) · [`Size.lean · algorithm_four`](../SparseV1/Size.lean#L101)

Construct the ranked paths, legal clustering, saturated history and bounded hitting set together. This proves selection and coverage only.

### Claim 4 · demand lower bound

**Repaired** · [p. 9 · L518–551](https://arxiv.org/pdf/1505.05630v1#page=9) · [`Demands.lean · demand_size`](../SparseV1/Demands.lean#L16)

The radius-two neighborhood contains every touched cluster. The other branch uses repaired Lemma 3 when d ≥ 4m, and nonemptiness otherwise. In both cases 32 times the demand size exceeds m³e².

### Claim 4 · number of demands

**Proved** · [p. 9 · L518–551](https://arxiv.org/pdf/1505.05630v1#page=9) · [`Demands.lean · query_bounds`](../SparseV1/Demands.lean#L72)

At most n² distinct demands. Every selected prefix has the proved size bound. No assumption of an exact threshold crossing.

### Claim 4 · greedy terminals

**Proved** · [p. 10 · L518–551](https://arxiv.org/pdf/1505.05630v1#page=10) · [`Size.lean · claim_four_hits`](../SparseV1/Size.lean#L10)

At most 32(floor(2n/(m³e²))+1)R terminals suffice for the original requests. Includes empty and singleton families.

### Claim 4 · emulator edges

**Proved** · [p. 10 · L518–551](https://arxiv.org/pdf/1505.05630v1#page=10) · [`Consequences.lean · emulator_size`](../SparseV1/Consequences.lean#L33)

At most (14+20480R²)n^(1+ε) edges using all reachable terminal pairs and the printed filters. See claim_four_emulator for the integer bound.

### Claim 4 · subset edges

**Conditional** · [p. 10 · L518–551](https://arxiv.org/pdf/1505.05630v1#page=10) · [`Consequences.lean · spanner_size`](../SparseV1/Consequences.lean#L51)

At most (14+36 A R²)n^(1+ε) edges under the explicit external [12] edge allowance with a uniform A. The main Theorem 3 has no such premise.

### Claim 5 · unbounded loss

**Counterexample** · [p. 10 · L552–594](https://arxiv.org/pdf/1505.05630v1#page=10) · [`Failure.lean · family`](../SparseV1/Failure.lean#L38)

For each upper endpoint and all C, j, N, a graph of size n ≥ N has an allowed run losing more than C L^j q where q = n^Δ. The same loss exceeds C L^j for Lemma 2. This refutes a universal output guarantee. The existence theorems survive.

### Algorithm 4 · replacement hitting step

**Repaired** · [p. 9 · L469–517](https://arxiv.org/pdf/1505.05630v1#page=9) · [`Zone.lean · select`](../SparseV1/Zone.lean#L102)

Hit all large zones for subsegments of one chosen path per ordered reachable pair. There are at most n²(n+1)² possible indices. light and zone_close yield short routes outside terminal neighborhoods.

### Claim 4 · revised zone construction

**Repaired** · [p. 9 · L518–551](https://arxiv.org/pdf/1505.05630v1#page=9) · [`Final.lean · terminal_square`](../SparseV1/Final.lean#L123)

Write d=m²e and threshold=m³e². The terminal count is at most (floor(2n/threshold)+1)R. Use n≤threshold²e for the emulator or n≤threshold·e² for the spanner. See terminal_linear and Count.volume.

### Claim 5 · ordered access

**Repaired** · [p. 10 · L552–594](https://arxiv.org/pdf/1505.05630v1#page=10) · [`Bridge.lean · bridge`](../SparseV1/Bridge.lean#L10)

The first and last vertices within distance d+4 in the built graph of any terminal are ordered. Outside portions are cheap except for a single step each. prepare gives either a direct bound or an ordered terminal-pair route.

### Claim 5 · relaxed terminal error

**Repaired** · [p. 10 · L595–598](https://arxiv.org/pdf/1505.05630v1#page=10) · [`Consequences.lean · flexible_error`](../SparseV1/Consequences.lean#L73)

In the ordered construction, an additional graph with terminal-pair error at most d increases the proved error allowance by at most d. It need only preserve distances between terminals.

### Emulator continuation · revised inputs

**Repaired** · [p. 9 · L469–517](https://arxiv.org/pdf/1505.05630v1#page=9) · [`Final.lean · theorem_two`](../SparseV1/Final.lean#L154)

Keep the base and join reachable terminal pairs, with weights given by input distances. The shortcut walk, edge count, and noncontraction are proved in Final.

### Algorithm 5 · revised spanner inputs

**Repaired** · [p. 9 · L469–517](https://arxiv.org/pdf/1505.05630v1#page=9) · [`Final.lean · theorem_three`](../SparseV1/Final.lean#L162)

Union with a checked terminal-pair subgraph. Apply edist monotonicity and the ordered route. Integer theorem then uses terminal_linear.

### Parameter choices and rounding

**Proved** · [p. 8 · L441–468](https://arxiv.org/pdf/1505.05630v1#page=8) · [`Tradeoffs.lean · distortion_round`](../SparseV1/Tradeoffs.lean#L35)

Use ceilings of n^ε and n^μ. product and rounded control all endpoint cases, including μ=0. Real powers are formal. The explicit logarithmic factors imply the paper's soft-O notation.

### Abstract and comparison ranges

**Background** · [p. 1](https://arxiv.org/pdf/1505.05630v1#page=1) · [`Tradeoffs.lean · first_tradeoff`](../SparseV1/Tradeoffs.lean#L59)

The three upper bounds are the main mathematical claims. Historical comparisons and external results are outside this proof.

### Conclusion and references

**Background** · [p. 11](https://arxiv.org/pdf/1505.05630v1#page=11) · [`Tradeoffs.lean · second_tradeoff`](../SparseV1/Tradeoffs.lean#L93)

No optimality or open-problem resolution is asserted. Bibliography occupies pages 11–12. The source word index covers all twelve pages.
