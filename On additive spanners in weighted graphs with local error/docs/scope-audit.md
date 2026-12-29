# Second fidelity review of arXiv 2103.09731v2

This historical audit describes the 56-module checkpoint. The [third audit](original-rates.md) supersedes its limitations on sampling constants and the longest-first deletion argument.

This review uses the versioned 20-page text and the prior page checks listed in the source record. It reconstructs obligations from the statements and looks for counterexamples to the transitions. The independent evidence consists of a raw Lean contract for each headline bound, three further sampled contracts, an alternative graph implementation and exact enumeration. One verification process wrote the code and review. There has been no outside sign-off.

## Domain and benchmarks

The paper’s two numbered headline theorems have five and two parts respectively. The host is an undirected finite simple graph. We take positive real weights, including for formal nonedges whose weights play no role. The zero-path negative illustration in §4 needs separate treatment on this convention. No zero-weight extension is claimed. A walk witness uses host edges with inherited weight. A shortest host walk is a lower bound on every witness cost. If there is no host walk, the demand is vacuous because no subgraph can connect it. Empty walks have peak zero. For every demand, the upper bound uses a maximum over its own host shortest walk. The final universal quantifier covers even ties with a smaller maximum, so a large global edge never increases that demand’s allowance.

For Theorems 1.1–1.5, p counts ordered pairs and can be zero. The code checks explicit power inequalities. Taking nonnegative roots gives the exponents in the statement. No lower bound on p relative to n is assumed. For 2.1 and 2.2 the host is connected and nonempty. The same returned graph competes against **every** connected spanning edge set. Minimizing this comparison weight gives the minimum spanning weight. With strictly positive costs a redundant edge cannot occur in a minimum. The code does not require a separate acyclicity theorem. Direct weight inequalities cover a singleton without assigning a value to 0/0. The reciprocal dependence on ε is polynomial, with clipping at large ε in the light proofs.

## Twelve checks

| Lemma | Check against v2 |
| --- | --- |
| 1 | attached_count gives actual incident host edges in H and positions on the chosen walk. The distinct count is at least dm/6. The weaker distance interface in lemma1 suffices for trees. The cited result is proved here. |
| 2 | The stage decomposes a single shortest walk with purchased outer portions. Zero endpoint slack, middle slack W and failure at 2+ε give both 2W comparisons and a strict drop greater than εW/2 for at least one side. |
| 3 | Endpoint and middle slacks W give both 4W comparisons and the same strict drop. The count in the application uses the full purchased portions. See review.md for the left-endpoint counterexample. |
| 4 | The actual completion argument uses d rounded up from the cube root, m=floor(n/d²), and charges d(m+1) per new edge. The case m=0 is included. The coefficient is linear in ceil(8/ε)+1. |
| 5 | The fourth-root version uses m=floor(n/d³), and charges d²(m+1). A half-unit additive allowance on unit edges can be removed by integrality. |
| 6 | Rooted exact routes suffice. Concatenating through a light incident edge incurs at most 2W. A construction with at most n edges is proved. It does not export an acyclicity certificate. |
| 7 | The slack premise ranges over every remaining subset, with real exponent c>0 and fixed real success fraction in (0,1]. The base handles equality at the cutoff. The sum has denominator 1−(1−α)^c. The imported citation is unnecessary. |
| 8 | Outer portions occur in path order. If their attachment order is reversed, consistent outer portions already cover the path. Constrained connectors compare with an explicit admissible detour, avoiding any assumption that an unrestricted shortest path obeys the missing-edge cap. |
| 9 | With a unit-edge connected seed and budget stopping rule, the center plus funded neighbors gives the squared bound. The second bound applies to 0<α≤1 and w≤vertex count. originalNine transports the bound from the actual budget rule on old vertices. New subdivision vertices have no missing incident edge. |
| 10 | The proof packs equal-radius balls along a shortest walk. It covers the entire cost and hence the missing weight. originalTen constructs a shortest lift with no larger peak and uses the original missing weight and original W. For a tied unrelated path the general lemma needs an explicit edge upper bound W, as prescribed by the chosen-path convention. |
| 11 | Stage.lemma11 gives both εW/2 comparisons and a strict rather than weak εW/4 improvement. An absent old route qualifies. |
| 12 | The endpoint variables on page 18 conflict. The proof uses Figure 5’s two endpoint neighbors and one middle neighbor. Both errors are at most (2+ε)W and one improvement is strictly greater than εW/4. The literal conflicting names are excluded. |

## Sampling repair

In §§3.2–3.3 the unconditioned formula cannot be applied to a sample conditioned on a size bound. This invalidates that derivation, without implying that the original constant success conclusion is false. The repaired procedure has explicit finite outcomes. With n≤bt, threshold t≤c|A| and c positive, choose B of size min(t,768c) in Fin t. Select v exactly if f(v) belongs to B for a uniform function f from vertices to Fin t. Accept at most 1536cb selected vertices. Bernoulli.count counts all functions meeting coordinate constraints. The mean calculation proves at least half of all draws are accepted. The unconditioned miss count is exactly (t−|B|)^|A| times t^(n−|A|). The integer inequality in missBound gives a miss rate at most 1/768. The accepted miss rate is therefore at most 1/384. Independence is used only before rejection and between independent trials.

trialTwo buys all short missing sets and rooted paths for one accepted sample. trialFour buys bounded end portions and rooted paths, then links ordered pairs in one shared second sample via constrained connectors. For both rounds the initial missing counts are frozen. Full payment at up to 2m missing edges avoids overlapping end purchases. The long-path threshold is k+1, where k=floor(n/d²). The denominator t is d(k+1) for long paths and d(m+1) for the ends. Clipping, changed absolute constants, integer rounding and freezing are explicit deviations from the printed pseudocode. No expectation identity for a conditioned distribution is assumed.

For each fixed pair the failure set has size at most 1/128 of the product sample space. Trial.slack double-counts failures to give a suitable draw, used recursively in sampled13 and sampled14. Trial.repeatBound counts independent accepted tuples. With m=0 and d=r² where r=ceil(n^(1/5)), sampledAll bounds the fraction of all-pairs failures by n²/128^j after j trials. Taking j=floor(log₂(n²))+1 gives sampled15. The constants differ from the greedy results. The finite probability bounds do not claim an executable sampler or a verified running time.

## Subdivision

Each step replaces an actual undirected edge uv by two edges via a fresh Option.none vertex. For k=ceil(w)>1 their costs are w−w/k and w/k. The remainder has ceiling k−1 and the same unit piece length. Induction on the total sum of ceilings minus one gives an exact vertex formula and a count of the final tree pieces for every test function of their length. The intermediate edge-set expansion always inserts both pieces. Its cost and metric equalities require that the old edge belongs to the selected set.

The reverse proof allows entering the new vertex and immediately doubling back. On arbitrary subgraphs, collapse retains the old edge only when both pieces occur, so projection preserves reachability between old vertices without increasing weight. This verifies the lower bound on competitors independently of the upper bound from expanding the original tree. After scaling, at most 3n/2 vertices remain, the seed is connected with all pieces at most one, and the minimum weight is unchanged. The old graph’s subgraph metric is preserved for every superset of the seed. originalError compares against the old W exactly. pullSpanner separately permits any spanner of the expanded graph on all vertices to project with no added cost or error.

The headline lightness argument still proceeds by weighted mass directly on the old graph. The subdivision and transported lemmas provide a separately checked justification of this section of the paper. They are not represented as dependencies of the direct proof. The longest-first packing argument and the manuscript’s exact random constants are not asserted verbatim.

## Independent finite checks

transfer_tests.py constructs chains directly, without the Option recursion, and compares Floyd–Warshall distances, peaks and Kruskal weights under exact fractions. It also checks all edge subsets of the small expanded examples and uses binomial multiplicities for finite rejection tests. The §4 illustration can use positive path costs 1 and cross-edge cost 2m with m vertices on each side. The minimum weight is 4m−2. Each vertex has at most two cheap incident edges, so for 4≤d≤m the union includes at least m(d−2) cross edges. This gives lightness at least nd/8. This historical checkpoint had a mathematical argument and finite test only. The [additional audit](context.md) now includes a Lean proof.
