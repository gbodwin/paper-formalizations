# Multi-level Weighted Additive Spanners · Approved proof crosswalk

[Lean formalization] · [arXiv:2102.05831v3](https://arxiv.org/pdf/2102.05831v3) · 29 March 2021  
Private candidate · 29 December 2026 UTC

**The original Theorem 5 bound stands.** Use positive integer edge weights
in [1,W] throughout Theorem 5. Its new proof gives Õ(n/√|S₁|) with
additive 2W and expected polynomial time for W = O(log n). Section 2 now
skips already-covered demands. Section 5 extracts simple path certificates
from feasible binary supports. Figure 1 is schematic. Its verified comparison is 57 > 52.
These changes preserve every numbered conclusion. The paper and website have not been edited.

**Historical experiments remain unreproduced.** The available inputs
and outcome records are incomplete. Lean guarantees the mathematical
results under the documented conventions. It does not verify the
historical solver runs, approximation ratios, timings or plots.

This is the current ledger. Earlier embedded notes preserve the state
at their respective dates, including now superseded recommendations.
Reader text SHA-256
`81356f6de6a4c2a47fd0ec6374cabd9e2cd682111e1c097d28441e158c25f6fd`.
The PDF file bytes were unavailable. Line numbers refer to this pinned
extraction. Mathematical notation is normalized from the typeset version.

## Definitions and conventions · L54, L121–142, L261–270

Finite undirected simple graphs have unchanged edge lengths when
restricted. A pair must be served within its budget relative to each
input walk, equivalently relative to the shortest one (distance_iff).
Unreachable pairs impose no restriction. Equal endpoints have the
empty walk. Each level pays the cardinality of its installed edge set.
Repeated nested terminal sets are permitted. The single-level case
of Definition 3 is subsetwise spanner construction. Levels in Lean
start at zero. Names below are under MLWAS, with the original-claims
extension under MLWAS.Continuous.Original.

## Section 2 and Lemma 1 · L152–195

**Approved insertion before L184.** “If the current spanner already
satisfies the +2W requirement for this pair, proceed to the next pair.”
Keep the printed threshold t = ⌈√(sW)⌉ with s = |S|. Otherwise use the
original test cost(π) ≤ (2W+1)value(π). Use the empty output if t = 0.

ExactSkip.lean makes this a mandatory decision in Amended.Scan.
Each step removes one unordered pair. A previously covered pair must
be dropped. Every other step uses a shortest path and the original
purchase comparison. Amended.scan_exists constructs a complete run.
Amended.zero_fee reduces every such run to the zero-charge case below.
Amended.section_two proves existence and the following result for
**all** accepted clusterings, pair orders and shortest-path ties.

    dist_H(x,y) ≤ dist_G(x,y) + 2W
    |H| ≤ 12 n √(sW) ≤ 12 n W √s

A singleton with positive threshold may retain seed edges here.
Theorem 5 separately removes all trivial levels. Sketch.line194 proves
the proof-sketch statement for any shortest path with t′ missing edges.
It meets at least t′/(2W+1) clusters, hence Ω(t′) for fixed W.
The unweighted t′/2 observation is cited to [21].

The paper claims a construction with O(nW√s) edges and leaves the
tie policy unspecified. Every execution of the approved procedure
satisfies that size claim. The following analysis explains why the
extra line matters. It concerns the unedited comparison without a skip.

### What every literal run satisfies

Let r count new edges retained at steps where the current pair already
had a route within its additive allowance. Edges added on a later step
are counted only if still absent at that step. This quantity is an
account of decisions made during the run. It does not purport to identify
edges that can be deleted afterward.

For positive t, **MLWAS.Spending.original** proves, for every legal
clustering, seed and full run under the printed rule, stretch +2W and

    r ≤ |H| ≤ 12 n √(s W) + r.

The argument in Spending.lean and Necessary.lean preserves the
original decisions. Pass additionally allows dropping an already
covered pair. The induction account embeds every Layer.Process.
For each terminal x and cluster C, consider the 2W+1 integer radii
from dist_G(x,C) through dist_G(x,C)+2W when reachable. Mark a radius
if the current graph reaches C from x within it. Marks only accumulate.
On an uncovered shortest path each missing edge has a clustered tail.
At its position either the forward prefix or the reverse suffix fails
to reach that cluster in the old graph. Otherwise the two old routes
and the cluster diameter would suffice. The new marks have distinct
positions since the path has positive lengths. The earlier Guarded.bill
proves this injection. The present argument invokes it only when
uncovered. The unchanged purchase comparison succeeds on every such
path by the argument proving Lemma 1 (MLWAS.bought). For a covered pair, charge all newly bought edges to r.

Thus if q clusters are formed, at most sq(2W+1) edges beyond the seed
are charged outside r. Since qt ≤ n and the seed costs ≤ n(2t+1),
multiplying by t gives

    (|H|−r)t ≤ n(t² + (t+1)t + s(2W+1)).

For positive t the right hand side is at most 6nt² and t ≤ 2√(sW).
The proof uses integer weights throughout. In particular a uniform
O(nW√s) size bound on a class of literal runs is equivalent to that
bound on its already-covered purchase costs r.

### Exact obstruction and the role of choices

Use the existing Layer construction, parameter l ≥ 2. It has
n = 16l⁵+1, s = 8l⁵, W = 2l, t = 4l³. There is a hub at height 2l.
Make l² blocks each of source, destination and port vertices, and
l² row blocks indexed by pairs in {0,…,l−1}². Every block has t
vertices. All sources and destinations are terminals. Their heights
are 0 and 4l respectively. A port of index a has height l + (a mod l).
Row i has height 3l+i. For distinct vertices take the greater of
the absolute height difference and a floor of l if either height is
below 2l, or 1 otherwise. Include the edge with that weight exactly
when it is at most 2l. The hub gives connectivity and W is attained.

The hub can form each block as a cluster. A bad run handles 4l⁸
designated source–destination demands first. Each path goes through
a port and one vertex in each row, then to its destination, with
total length 4l. Ordering by decreasing port height gives an improving
source-to-port-cluster distance on every designated demand, so the
test accepts each path. An injection of demand indices into pairs of
row positions, alternating the two positions, makes the l−1 row edges
per path distinct across demands. See Layer, Corridor, Purchases,
LayerCount and Failure for the exact finite sets, embedding, order and
completion. The output has at least 4l⁸(l−1) edges. Taking
l = 2601c² + N + 2 witnesses a size above c n W √s with n ≥ N for
arbitrary natural c and N. W here grows faster than log n.

**New check of the opposite quantifier.** Layer.contrasting_runs
gives a second literal execution on the very same graph, terminals,
clustering and seed, costing at most 24 n √(sW). For two different
sources or two different destinations choose their direct shortest
edge. For opposite types the shortest two-edge route via the hub has
length 4l by the height lower bound. Both executions meet +2W.
This excludes treating the bad family as a counterexample to the
existence of good choices. The theorem does not assert equality of
the two processing orders.

More generally Spending.tie_bound proves a **conditional** literal
bound 12 h n √(sW) when every reachable distinct terminal pair has
a shortest path with at most h edges missing from the seed, h ≥ 1.
Choose those paths. Each positive-cost purchase improves at least
one marked radius and costs at most h edges. In particular h = O(√W)
suffices. This hypothesis is additional. It is not used in the repair
or in Theorem 5.

## Corollary 2 and Section 3 · L196–201, L271–289

Amended.substitute inserts the approved solver on the sampled set.
Two attachment edges and their detours add at most 4W to the subset
allowance 2W. Amended.stages_exist uses the proved preparation at
D = 64. It requires no external neighborhood hypothesis.
Amended.stages_spec bounds every valid stage trace when W ≥ 1.
Amended.corollary_two gives +6W with at most **1664 n W p^(1/4)**
edges for p ordered demands. If W = 0 there are no edges.

For one stage the initialization and path pieces cost at most
64 n p^(1/4), and the sampled set R has √|R| ≤ 64 p^(1/4).
The +2W solver therefore costs at most 12·64 n W p^(1/4).
The residual count drops by a factor of 16, so the fourth roots drop
by at least two. Summing gives 2(64 + 12·64) = 1664.
The prior independent deterministic result corollary_two still gives
150 n W p^(1/4).

This is the proved amplified preparation variant, with integer choices
for the light initialization and prefix lengths and an explicit residual
test. Draw.trial proves a failure probability at most 1/2 using independent
vertex inclusion of probability 1−(1−√p/n)^1024. Coin.prepare also gives
a finite rational implementation. Neither bound is assigned to the
unamplified pseudocode with its unspecified update of m₀. The paper cites
Algorithms 1–3 to [3] and refinements to [4]. No reproof of external
claims is required for this substitution.

## Definition 3 and Theorem 4 · L261–270, L290–320

rank_iff, recover, attainable and cost_rates establish the equivalence
of nested graphs and priorities with the same attainable costs. The
rate of an edge is its highest level, with unused rate zero. job_level
identifies the rounded sets. twice and rounded_optimum include any levels
created above the old height and prove OPT(rounded) ≤ 2 OPT. theorem_four
establishes the factor 4 for an exact single-level subroutine. With a
uniform q-factor oracle the charging proof gives 4q. These statements
do not require polynomial-time exact subset optimization.

## Theorem 5 · L328–333

The theorem line leaves integer weights implicit. The author-confirmed
interpretation uses Section 2's [1,W] integer domain (L152–153, L736).
FirstSet.theorem_five proves the original first-set denominator with
the independent Las Vegas search at **every** retained dyadic job.
Write b = bits(n), with bits(0) = 1. For 1 ≤ W ≤ Cb and s₁ = |S₁| > 0,
every accepted output A satisfies against every feasible nested R

    cost(A) ≤ 31680 (C+1)³ b³ n cost(R) / √s₁.

There is no restriction on the number of levels or their repetition.
Disconnected inputs are allowed. Trailing levels with ≤1 terminal
receive no edges. All-trivial and zero-optimum inputs give zero cost.
Correction.zero_weight_bound covers W = 0. See THEOREM5.md for the
complete proof and written runtime.

L332–333 uses s−1 as a lower bound. This holds for mutually reachable
terminals by source_lower, and is Ω(s) for s ≥ 2. Two isolated terminals
contradict it without reachability. Even on connected inputs the
printed single-level argument gives a uniform denominator using the
smallest nontrivial count. On an n-vertex unit star take all terminals
first, then the center and a fixed leaf for n−1 levels. star_witness
gives cost at least n²/2 for the suggested original procedure against
a comparator of cost at most 2n. That witness concerns a procedure.
The independent first-set guarantee above is unaffected. Neither
the new skip nor a special tie policy is a premise of that theorem.

The separate real-weight four-stage O(n^(11/18) log^9(2n)) result
and its first-set consequence through s₁ ≤ n^(7/9) are unchanged
historical improvements outside this integrated audit. No unrestricted
positive-real extension is claimed.

## Theorem 6 and Corollary 7 · L334–402

Use b > 0 as explicitly required in the proof at L391. Read the
comparison with the preceding level starting at i = 2 as in L395,
since S₀ is undefined in the paper. Given fixed 0 < α < 1 and a
uniform subroutine bound D|S|^b, theorem_six proves the full cost
bound D|S₁|^b/(1−α^b)² under that decay. Its proof sums the
arithmetico-geometric series with the level multiplier. The new
Amended.corollary_seven uses the approved algorithm at each level
for unit lengths, yielding +2 with cost ≤12n√|S₁|/(1−√α)².

## Section 5 · Path certificates

At L451–453 the text says “Inequalities (3)–(4) enforce that for
each u, v ∈ S, the selected edges corresponding to u, v form a path”.
In the connected unit graph with edges 01, 12, 23, 34, 42, install all
five, take c = 3 and select 0→1 plus 2→3→4→2 for (0,1). Total length
4 equals 1 + 3W. Every balance, outdegree, orientation and installation
constraint holds, and all other distinct demands can use shortest
paths. Vertex 2 cannot be reached from 0 using these selected arcs.
Flow.extra_cycle is a counterexample even with (2), (5) and (6).

**Approved proof clarification.** Replace “form a path” with
“contain a directed u–v path. Delete all other arcs for this demand.
This preserves feasibility and cannot increase length or change the
objective.” Leave the binary formulation unchanged. Read the demands
as distinct reachable pairs. The two orientations in the prose near
L453–458 are (i,j) and (j,i), as in (5).

Purge.lean proves this directly under MLWAS.Continuous.Original.Flow.
For distinct endpoints, balance and unit outdegree force exactly one
outgoing arc at the source and no incoming arc there. Remove this arc
and apply the same argument at the next vertex. The old source is now
absent, giving an ordered simple directed path by finite induction.
At the sink stop, even if there are further outgoing arcs. The removed
remainder has equal indegree and outdegree everywhere, so it is a
circulation. Cycles can touch the sink. The path uses only original
arcs and has strictly smaller length if anything was discarded, by
positive edge lengths (take_chain, purge). prune_all removes arcs
pointwise on all levels for an arbitrary given certificate family.
path_iff proves equivalence for each fixed installed family. pruned_costs
equates all attainable objectives for arbitrary positive real lengths
and nonnegative ordered-pair budgets. This includes global and local
budgets. No additional ILP constraint or tie-breaking objective is needed.

Integrated.lean adds Flow.path_optimum. It produces an optimum
installation with simple directed certificates and compares its
cost to every feasible original binary installation. This is the
approved interpretation for Section 5, including the multi-level
extension through L481. There is no additional cycle constraint.

## Figure 1 · L322–327 · Approved schematic

![Figure 1, schematic edge accounting for two nested levels](Figure1.svg)

> Schematic edge accounting for two nested levels. The upper selections
> have 9 and 12 edges. Both lower selections initially have 40. Propagating
> the upper edges gives totals 9 + 48 = 57 and 12 + 40 = 52. This diagram
> illustrates the cost of taking unions. It makes no claim of feasibility
> or optimality for a specified input.

**57 > 52.** Both panels use “Comparison solution” for the right-hand
choice. The drawing makes no assertion about an optimum. The caption
and labels supersede the v3 illustration in this private package.
The arXiv paper and any earlier public materials are unchanged.

The page 8 rendering has SHA-256
`84cddfe4f629c261164c955a2c25c36ed53af3d6ce4cab1850b58d3f6aa349eb`.
The drawing and caption in the source do not identify the complete
weighted input, allowance or terminals. No instance was reconstructed.
FigureOne.counts and FigureOne.figure check the edge accounting.
FigureOne.comparison proves a strict cost comparison conditional on
feasibility. No numbered theorem uses the figure.

### Scope of the original illustration

The page shows the two upper graphs superimposed on the inner nine
vertices of a 5 × 5 grid in the lower union. Read positions by rows
from 0 to 24 as in the unchanged FigureOne.lean. The crossings without
dots are not vertices. The arithmetic is correct. The nine-edge choice
shares one edge with the 40-edge grid, giving a union of 48 and total
57. The 12-edge inner grid is already contained in the 40-edge grid,
giving 52. For two levels the priorities are unchanged by rounding,
so an exact independent solution at each level has size at most the
corresponding level of any feasible nested solution. That observation
does not certify that the drawings are those solutions. Given feasibility
of the pieces, the strict comparison 57 > 52 needs no optimality claim.

### Independent obstruction proved in Lean

Use the standard overlay above. Let G have arbitrary positive real edge
lengths with upper bound W, and let B be a common additive allowance
for the upper level. Let a ≥ 0 be any lower bound on all input edge
lengths. The following statements allow extra edges, additional
vertices and arbitrary terminal labels. Vertices are numbered using
natural numbers, with a finite edge support and finite terminal set.
Unreachable distinct pairs impose no distance requirement.

1. If the pictured nine-edge upper solution is an exact minimum and
   the inner grid edges are available in G, then **B + a < 2W**.
   In particular the drawing cannot illustrate upper optimality at
   +2W or larger. This conclusion needs no assumption that the
   40-edge lower solution is optimal.
2. If the pictured 12-edge inner grid also serves the upper terminals,
   then **4a − 2W ≤ B < 2W − a**, hence **5a < 4W**. Even without a
   specified B this excludes all unit instances and every instance
   whose minimum length is at least four fifths of its maximum.
   For a common unit length choose W = 1.

The proof is in MLWAS.Continuous.Caption. The nine-edge drawing uses
the four center-to-corner diagonals, a four-cycle through the side
midpoints and one edge joining that cycle to vertex 12. The union with
the inner grid contains an eight-edge star at 12. A distinct reachable
terminal pair served by the drawing must lie in the inner nine, since
the first and last edges of its replacement walk lie there. The star
connects it within 2W, and its original distance is at least a. When
B + a ≥ 2W the star is therefore feasible and strictly smaller. See
drawing, supported, star, small_budget and no_twoW.

For the second bound, the two opposite corners 6 and 18 are leaves of
the nine-edge drawing. An unused leaf could be retracted to 12, deleting
the incident edge without increasing any terminal distance. Thus both
must be terminals for that drawing to be minimum. They are joined in G
through 12 at length at most 2W. Every path in the inner grid between
them needs at least four edges, since row plus column changes by at most
one per edge and differs by four at the endpoints. See project, terminal,
geom, rise, necessary and unit_impossible. The proof reasons about actual
walks and edge counts using the predecessor's finite drawing. It does
not assume that all nine inner vertices are terminals.

Two independent readers checked the overlay and star obstruction,
including the leaf argument. One also checked the final Lean module.
An independent hop-distance check covers all 512 inner terminal sets.
For 384 sets a chosen corner can be pruned. The other 128 contain both
opposite corners. None of these tests assigns weights to the historical
instance. The proof does not settle the remaining weighted region.
Figure 1 precedes Theorem 5 and does not state its allowance. In
particular the Theorem 5 allowance must not be imputed to this figure.

## Other mathematical claims and runtime

Line numbers refer to the pinned v3 reader text. This table distinguishes internal results, inherited assumptions, citations and empirical statements.

| Lines | Result of checking against the source |
|---|---|
| 20–37, 54–60, 69–72, 118–142 | Definitions, motivation and novelty statements. Fixed additive error bounds the permitted excess independently of distance. The objective counts installed edges with multiplicity across levels. Experimental comparisons have the qualifications below. |
| 61–68, 73–117, 144–150 | Literature statements and open problems. The lower-bound side of L63–67 should be checked against the cited source. Tightness of the usual exponent at general k is commonly conditional on the Erdős girth conjecture. The cited upper bound and every proof here are independent of that qualification. No new verification of those citations is asserted. |
| 151–195 | The approved skip precedes the original purchase comparison at the original threshold. The integrated all-runs result gives +2W and ≤12n√(sW). Repeated clustering and all pair scans take polynomial time. Sketch.line194 gives the weighted cluster count t/(2W+1), hence Ω(t) at fixed W. The unedited comparison still has a uniformity obstruction for growing W. |
| 196–258, 271–289, 483–490, 736–737 | +6W and ≤1664nW p^(1/4) follow from the approved solver and the proved amplified finite sampling procedure. The two attachments cost ≤4W beyond the subset allowance. The finite rejection test succeeds with probability ≥1/2 per fresh trial. Residual sizes decrease by a factor of 16. The runtime analysis below gives the polynomial implementation. The three cited algorithms and [4] local refinements are external, including footnotes 1 and 2. No guarantee is asserted for literal execution with m₀ left without an update. |
| 261–270, 290–320 | One level gives exactly the subsetwise definition. Rates and nested installations have equal attainable costs. Power-of-two rounding preserves feasibility at ≤2 OPT, including levels above the old maximum. Theorem 4 gives 4 with an exact subroutine and 4q with a common q-factor. Its proof does not assert polynomial exact optimization. |
| 328–333 | Retain the approved integer-weight Theorem 5 with first-set denominator, additive 2W and W = O(log n). The printed s−1 bound needs mutual reachability and s ≥ 2 for a proportional lower bound. Even then the printed division alone uses the smallest active set. The independently proved search gives ≤31680(C+1)³ bits(n)³ n/√s₁ times each comparator cost when s₁>0 and 1≤W≤C bits(n). Repeated levels and disconnected inputs are allowed. Trivial tails are empty, and zero optimum is preserved. |
| 334–402 | Use the stated b>0 in the proof and compare consecutive sets from level 2, since S₀ is undefined. The cost sum is bounded by the first-level size envelope divided by (1−αᵇ)². Unit lengths give the polynomial +2 construction of Corollary 7. The empirical plausibility of decay is separate. |
| 403–481 | Interpret constraints for distinct reachable demands, in both orientations as needed. Equation (5) links opposite arcs to installation despite the repeated index in the prose. The approved path extraction preserves objective and feasibility even if cycles touch the sink. Feasibility, attainable objectives and minimum cost coincide for the binary formulation with global or local nonnegative budgets. For an unreachable pair a literal balance constraint across components would be infeasible. Omitting it implements the distance convention. |
| 482–547 | Generator connectivity thresholds cite [24] and [30]. The repository conditions on connectivity. Terminal order follows Definition 3, correcting the direction at L503. A two-vertex priority assignment 1,2 gives S₁ of size two and S₂ of size one. L532–534 needs an integer deletion count. Exact table enumeration has 2^(mL) possibilities before filtering, with polynomial screening for rational inputs. This supplies an exponential exact algorithm, not a general lower bound on solver time. |
| 548–667 | Increasing the pairwise allowance can only weakly decrease optimum for fixed demands, by inclusion of feasible installations. In particular OPT(global) ≤ OPT(local) at a common multiplier, since local maxima are at most W. Equal weights can give equality. No ordering of achieved ratios follows. L542 and L650 mix local and global labels. L623–624 and L655–656 need absolute versus relative trend clarification. |
| 668–688 | At L674–677 the cost is divided by the best of four outputs when that denominator is positive. Thus ratios are ≥1 and some ratio equals 1. Different additive budgets can apply to those outputs. This statistic does not measure approximation to a common optimum. Size alone need not increase distances. For instance a unit clique has diameter one at every size ≥2. |
| 689–711 | Positive integer floor-halving gives exactly 1+⌊log₂ d⌋ trials, including d=1. With feasible outputs the best is no worse than the initial one, possibly equal. Time is bounded by the count times a common per-trial upper bound including scoring. No unconditional bound relative to actual first-run time follows. “Tend to be” is empirical. A triangle of lengths 1,1,3 at d=2 includes the weight-3 edge in the initialization although it lies on no shortest path. |
| 712–742 | For L positive levels there are 1+⌈log₂ L⌉ dyadic jobs before trimming, equal at L=3 and 4. Counts rise in steps. Neither time monotonicity nor the empirical solver growth rate follows. Section 7 restates the results, identifies empirical observations and asks an open question about unequal allowances. |

**Runtime boundary for Theorem 5.** The alternate algorithm has a
polynomial expected runtime under the approved domain. With m edges,
cap(m) = 2(bits(m)m + 1), the Lean tail sums bound expected vectors by
2m cap(m) per retained job with a vanishing survival probability.
The number of tickets per vector is polynomial. The integer clock ends
at (n+1)W, and multiplicative updates increase the bit length by at
most bits(2m+1)+2 each. Prefix sums and exact rejection sampling avoid
arrays of exponential length. The expected number of attempts per
ticket is at most two. The written argument in THEOREM5.md counts
the dynamic programs, region choices, route recovery, toll tests and
input/output over explicit levels. A clock minimum over walks of length
**at most** the given time permits cycle removal. An exact-time table
would first need prefix minima before using that argument. The formal
result controls accepted outputs, tails and expected sampling work.
Machine operations are analyzed on paper. There is no deterministic
worst-case random-bit guarantee.

**Qualification to L554, L571, L607 and L639.** The first expression
n/√s₁ grows linearly in n only at fixed s₁, suppressing logarithms.
At fixed level count the paper's linear and exponential initial
selection rules both give s₁ = Θ(n). Doubling n with s₁ = n/2
multiplies the displayed factor by √2. An upper bound alone predicts
no monotone average trend. The approved first-set proof uses a different
algorithm from the experiment, and Theorem 5 is not a rate theorem
for all three pairwise algorithms. Recommended wording is to report
measured trends separately from this upper bound.

### Runtime and logical scope

These are written implementation arguments with the stated Lean
counting lemmas. The distinction matters for the timing statements in
the experiments.

* In Section 2 at most n positive-size clusters can be removed.
  Scan candidate centers repeatedly. There are at most s² demands.
  All old and proposed distances, including distances to clusters,
  can be recomputed with polynomially many shortest-path operations
  per demand. Compare the printed integer test directly. Square the
  threshold comparison to compute its ceiling exactly. Positive
  integer shortest paths use at most n−1 edges when represented
  simply, so distances fit in polynomially many input bits. For
  Corollary 7 run this procedure on each explicitly listed level
  and take downward unions. Theorem 6 carries the runtime of its
  assumed subroutine plus polynomial overhead.
* For Corollary 2 use the rational variant in prem and Coin.prepare.
  Take c = ⌈p^(1/4)⌉, a = ⌊n/c³⌋ and r = 2c². Compute the light
  initialization and path pieces by sorting incident edges and
  scanning shortest paths as in Prepare. With p > 0, choose a fixed
  set of min(n,128r) vertices and sample a fresh uniform map V → V.
  Take the preimage of that set. Each coordinate can be drawn by
  rejecting out-of-range integers from a power of two less than 2n
  (use the unique vertex when n = 1). Test the sample size and the
  residual count. SampleHit needs only the shortest input distance,
  since all longer walks allow the same witnesses. Unreachable pairs
  pass automatically. For reachable pairs test the direct old route
  or enumerate the four vertices a′,b′,u,v in Bridge.lean and check
  the two attachment edges and the three shortest distances. This is
  polynomial. Coin.good_count bounds rejection by 1/2, giving at most
  two trials in expectation per successful stage. There are at most
  1+⌊log₁₆ p⌋ stages for p > 0, and none for p = 0. This gives an
  expected polynomial implementation without drawing irrational
  probabilities or enumerating all maps.
* L311–315 and L725–726. The full rounded schedule for L > 0 has
  1+⌈log₂ L⌉ calls by depth. The count is nondecreasing, with three
  calls at both L = 3 and L = 4. The alternate Theorem 5 algorithm
  can first omit the trivial tail. Its expected bit complexity and
  deterministic per-trial operations are detailed in THEOREM5.md.
* L520–521. search_size and finite_opt give an exact exhaustive
  alternative over 2^(mL) installation tables for m available
  edges. For graph inputs, nesting and distances permit polynomial
  screening per table with exact arithmetic, in polynomial bit time
  for rational data. This proves an exponential upper bound for this
  enumeration. It supplies no runtime lower bound for CPLEX or for
  every exact solver. No efficiency of the exact oracle is used in
  Theorem 4.
* L700–703. For a positive integer d use all positive floors
  ⌊d/2^i⌋. trial_iff and best give 1+⌊log₂ d⌋ trials and a feasible
  best result costing at most the original one if each is feasible.
  Multiply that count by a common per-trial upper bound, including
  scoring if charged. The runtime of the first trial alone need
  not bound the later trials. No empirical improvement follows.
## Historical evidence · Sections 6–7

The local 2021 snapshot 780a7fd3cfd243be2343e8bdd966992d12cf8905
has 333 files. All are identical in snapshot
75ca037b500e8216db37708f5d2a6c7e4fc18fe9, which adds four ZIPs
of small graphs. The latter archive matches the paths in the complete
cached repository tree. There are 12 job manifests, 271 rendered plots,
10 Python sources, four shell scripts, a command list, a large radius
table, 34 large geometric graphs and the four small graph archives.
The static inventory reads every graph and verifies support, connectivity,
weights and terminal lists without executing historical code.

* The manifests contain 1,920 small graph names and 4,000 distinct
  large graph names, compatible with five replicates per design cell.
  All 1,920 small files and 34 large files are present. The other
  3,966 large graphs are missing. Of 1,954 available inputs 640 have
  two levels. None has 25 vertices. There is no identified Figure 1
  input among the archives, scripts or experiment files. The plot
  images and manifest names cannot establish a hidden historical run.
* The 4,000-row large table records ER radii 2–4 and GE radii 4–12.
  Earlier direct checks agree on all 34 available large graphs. Small
  ER and GE ranges are respectively 1–3 and 2–7. Restrict the printed
  ranges to the large table. The radius is measured in hops.
* At L535–536 the paper says weights 1 through 10. Every available
  file exceeds 10. In graph_BA_40_2_E_10_0 edge (1,10) has weight
  91. The generator draws from 1 through 100. The archived terminal
  lists are deterministic prefixes in increasing size, with linear
  lengths ⌊nj/(L+1)⌋ or exponential lengths ⌈n/2^(L+1−j)⌉ for
  j=1,…,L. Reverse this order to read the largest set first. These
  are evidence about the files. Whether historical preprocessing
  randomized labels, changed weights or used other files is unknown.
* L41–43 makes a broad availability claim. The snapshots lack the
  complete large inputs, some referenced scripts, matched solver
  results and optimality statuses. In particular a planned exact job
  does not establish that it ran. The objective output alone does not
  certify optimality after timeouts. The CPLEX path in one source
  differs from the reported version, without proving what was loaded.
  No runtime, plotted trend or solver result is certified here.

For a historical reproduction supply the exact input and implementation
versions including preprocessing, random seeds where needed, solver
version, parameters, status and gap records, per-instance outputs,
censoring treatment and aggregation scripts. Until then describe the
experimental results as reported by the paper. These evidence limits
are independent of all numbered mathematical conclusions.

### Additional static checks of the archived code

Static reading of the pinned subsetwise_2W.py gives additional reasons
to distinguish experimental code and mathematics. It scans each center
once (12–28), compares hop counts along weighted shortest paths (34–42),
iterates ordered terminal pairs and counts at most one endpoint per
cluster (51–68). Its multi-level loop iterates the supplied sets
(122–136). These differ from the repeated clustering, weighted
comparisons and unordered-pair accounting in Section 2. For example,
on a unit complete bipartite graph with k left and 4k right vertices,
four terminals and any vertex order, the threshold is
two. Each left center takes at most two right vertices, leaving at least 2k right
vertices that can never be grouped by another right center. The final
incident-edge step retains at least 2k² edges. This is an observation
about the one-pass code only. The printed clustering loop must repeat.
The repository also lacks input_functions.py and the local exact
solver named in two large manifests. Static differences cannot establish
which code or data produced a historical plot. No CPLEX rerun, solver
outcome, ratio or runtime reproduction is claimed. Request the exact
experiment revision, instance files, preprocessing and per-instance
solver records if historical reproduction is desired.

* Large manifests naming exact solvers establish planned jobs only.
  The archived additive_spanner_exact_algorithm.py adds a CPLEX
  12.7.1 path at line 2, while L495 cites 12.6.2. A path entry
  cannot identify the loaded library. The entry point at 1966–1969
  and 1944 uses single_flow_ilp with continuous installation rates
  and integer binary arcs (1843–1871, 1889–1896). Lines 1915–1923
  return an objective without a visible optimal-status check.
  The Lean equivalence concerns the Section 5 binary formulation.
  These code observations alone establish no solver error.
* pairwise_d.py uses ceiling division of |P|^(1/3) by d_frac
  and unordered pairs at 105–114. Its branch at 118 mentions Gs
  and st without local definitions there. The floor-halving result
  above concerns a specified schedule. For the large scoring loop
  at 362–383 verify whether counting new edges at each supplied
  level produces the intended sum after propagation before drawing
  comparisons from that code.
