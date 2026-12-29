# Theorem 5 · Original first-set bound for integer weights

The original approximation and additive allowance hold under the
intended integer-weight convention. The proof uses a different
single-level algorithm. This note supersedes the interpretation in
the earlier rounding analysis embedded here. All prior Lean inputs
are unchanged.

## Source

Ahmed et al., [Multi-level Weighted Additive Spanners, arXiv:2102.05831v3](https://arxiv.org/pdf/2102.05831v3),
29 March 2021. The exact reader extraction has SHA-256
`81356f6de6a4c2a47fd0ec6374cabd9e2cd682111e1c097d28441e158c25f6fd`.
This is a text fingerprint. The original PDF file bytes were unavailable.
The theorem below is typeset from reader lines 328–329.

> Theorem 5. There exists a Õ(n/√|S₁|)-approximation algorithm to compute
> multi-level weighted additive spanners with additive stretch 2W when
> W = O(log n).

The introduction (L54) specifies undirected weighted graphs, and L121
sets W equal to the maximum edge weight. Definition 3 (L261–270)
uses nested vertex sets allowing equality, weighted subgraphs nested
in the same direction, and the sum of edge counts across levels.
Theorem 5 leaves determinism and worst-case runtime unspecified.
Its lines do not repeat the integer restriction. We apply the
Section 2 domain at L152–153 throughout Theorem 5, in accordance
with the intended scope of the proof at L330–333 and L736.
The extension to arbitrary positive real weights is separate.

## What is proved

Let n count the vertices of a finite simple undirected graph, let
b = 1 + floor(log₂ n) for positive n and b = 1 for n = 0, and fix
a natural C. Assume positive integer lengths in [1,W] and
1 ≤ W ≤ Cb. Allow disconnected inputs and any finite number of levels.
Distance constraints apply to every reachable ordered pair, with the
empty walk for equal endpoints. For s₁ = |S₁| positive the alternate
Las Vegas algorithm returns a nested family A with exact additive
allowance 2W satisfying, for **every** feasible nested comparator R,

    cost(A) ≤ 31680 (C+1)³ b³ n cost(R) / √s₁.

The same output works against all comparators. When all levels have
at most one vertex, including the empty input, the result has zero
edges. The prefix up to the last set with two or more vertices is
rounded first. All trimmed levels receive no edges. If optimum cost
is zero, every accepted output has zero cost even with multiple
unreachable terminals. If W = 0 and positive weights are required,
there can be no edges, as covered by Correction.zero_weight_bound.

The Lean theorem MLWAS.FirstSet.theorem_five in Approved.lean
gives existence of job transcripts, correctness for every accepted
collection, vanishing tail probability at each job and the expected
total number of sampled vectors via their tail sums. SearchState
specifies the transitions, with certified outputs. Adaptive uses
fresh uniform vectors at each step. The operations and bit-complexity
argument below is written. Classical choices model finite
minimizations, tie breaking and ticket enumerations. The mathematical
proof uses only their specifications. Efficient choices implementing
these specifications are described below. There is no extracted
executable or Lean proof of a machine-level time bound.

## Proof and the role of the denominator

Use the revision 7 integral search on **every** retained job. Using
the Section 2 solver selectively at well-connected levels would
not justify this step. Full single-level correctness and the
multiplicative update proof are in the embedded base's REPAIR.md,
Repair.search_bound and their dependencies. Write m for |E|,
B = floor(√n) + 1 and F for Repair.overhead. The accepted-edge
bound is 4FB times each feasible single-level cost. It is uniform
in the terminal count. The solver tests actual distances, and a
terminal with no reachable distinct partner needs no route.

On the retained prefix use the paper's dyadic rounding and downward
union, costing at most four times that uniform factor. Restrict any
comparator to the prefix and restore the empty tail to the output.
Prefix restriction cannot increase comparator cost. Restoring the
empty tail preserves nesting and total output cost. Thus

    cost(A) ≤ 16FB cost(R),
    cost(A) √s₁ ≤ 32Fn cost(R).

The second inequality uses B√s₁ ≤ 2n. The explicit bound
F ≤ 990W(b+W)² and W ≤ Cb give the stated coefficient. The
proof works for repeated sets, even with many levels having just
two terminals and a first level containing all vertices. Only dyadic starts
need certificates. If h levels remain, take zero-based starts
0, 1, 2, 4, ... below h with respective assigned rates 1, 2, 4, 8, ...
For h = 0 no job runs. For h > 0 the count is 1 + ceil(log₂ h).
The first two jobs together cost at most three times the single-job
factor times the first comparator size. For j ≥ 2 charge rate 2^j
at start 2^(j−1) to indices 2^(j−2) through 2^(j−1)−1. Each of these
2^(j−2) comparator sizes dominates the one at this job by nesting.
The charged blocks are disjoint. The installed union can only
lower the sum. The Lean proof installed completes unused indices
by existence and proves that they cannot affect any installed edge.

The printed proof at L330–333 instead divides the Section 2 size by
a terminal lower bound, valid for mutually reachable terminals.
Its uniform rate uses the smallest nontrivial set. If every retained
terminal has a distinct reachable partner, incidence gives s/2
as a lower bound for s terminals. The balanced threshold gives
192nW/√s_min after rounding. The literal threshold incurs another
√W in this estimate, still polylogarithmic here. The earlier
supplement proves these qualifications and handles isolated terminals
by a fallback. On the n-vertex unit star with n levels, take all
vertices first and the center and a fixed leaf at every later level.
MLWAS.star_witness gives size at least n²/2 for the suggested
procedure against a feasible cost at most 2n. This linear loss rules
out the claimed analysis of that procedure. The existential theorem
uses the different construction above.

## Expected running time

The complete search, patch and cut definitions appear in REPAIR.md
in the included base. The following bounds explain why the accepted
trace theorem yields an efficient randomized algorithm on the stated
integer inputs. Let d = bits(2m+1), q = 2W+1,
J = bits(4d(n²q(m+1)²+1)), and U = (n+1)W+1.

1. If no distinct reachable pair exists, stop at once with no edges.
   Otherwise m ≥ 1. For g = 1 through m start sampling weights at
   one. Each state draws a vector of 8dgJBq independent uniform
   tickets with replacement from the current sampling mass Z.
   The trial buys the sample and patches, then tests the actual
   distance conditions. On a failure use a missed pair. Either
   perform a certified low-cost update or retry without changing
   the state. No optimal comparator, cut enumeration or expensive
   feasibility oracle is used by the algorithm.

2. At any reached state, the set of vectors for which some missed
   pair could demand a retry has cardinality at most half the vector
   space by Repair.retry_count. In RetryBound.lean, state_risk and
   tail_count bound its probability and j-fold product by 1/2 and
   2^(−j). This is an upper bound even for a history-dependent choice
   among missed pairs. Conditional on the history at state entry,
   j actual retries require j fresh draws in that set. The conditional
   expected count including the nonretrying draw is at most two
   by the geometric tail sum in expected_at_state.

3. A guess is discarded after cap(g) = 2(bits(m)g+1) updates.
   Discarding proves g smaller than every feasible edge count
   by Repair.exhausted. At g=m the full graph prevents exhaustion.
   The number of visited states, ignoring unchanged retries, is
   at most the sum of these caps, bounded by m cap(m) in slot_bound.
   An accepted sample consumes the final state of its guess. Summing
   conditional expectations, assigning zero cost to unvisited states,
   gives at most 2m cap(m) expected vectors per job. Infinite retry
   sequences have probability zero.

   More explicitly, SearchState uses rank
   (m−g) cap(m) + cap(g)−t after t updates at guess g.
   Each update decreases the positive rank, including when the
   budget is exhausted and the next guess starts with t = 0.
   Every other continuation keeps the same state and belongs to
   the rejection set. Write P_j(s) for survival after j vectors,
   with P_0(s) = 1 at a live state. P_(j+1) averages P_j over
   successor states with zero for accepted outputs. By induction
   the first N terms sum to at most twice the rank. Indeed a
   nonretry branch costs at most twice the rank minus two in
   continuation, and the exceptions add back at most one on average,
   paying for the leading term. Nonnegative summability gives a
   vanishing tail and the same infinite-sum bound. Empty jobs have
   all tails zero. Linearity adds the finitely many job bounds
   without any independence requirement between jobs.

4. Every input shortest path can be simple, with at most n−1 edges.
   For every source and integer time up to (n+1)W compute the
   minimum number of newly purchased traversals by a recurrence over
   incoming neighbors at time reduced by each positive edge length.
   Keep the zero-length source option. Removing cycles from a walk
   reduces length without increasing cost. This minimum equals the smallest
   cardinality of an additional edge set supporting a suitable walk.
   Break minimum-cost ties by fewest hops. This makes predecessor routes simple, since deleting a cycle either lowers the cost or preserves it with fewer hops. The tables cost O(nU(n+m)) operations.
   Live times for a vertex are restricted to at most q integer offsets
   by the triangle inequality and the 2W allowance. Scanning pairs,
   vertices, scales and offsets costs O(d n³q). Greedy coverage by
   scanning at most n² regions for each candidate over at most n
   iterations costs O(d n⁴). Route recovery costs O(d n³q), and the
   missed-pair toll scan costs O(d(m+n)q). Ordinary all-pairs distance
   verification is polynomial as well.

5. An update multiplies each sampling weight by 2^d(1+t) for a dyadic
   toll 0 ≤ t < 2. These products are integers of at most
   1+cap(g)(d+2) bits. Prefix sums use at most bits(m) additional
   bits. Uniform sampling by rejecting out-of-range bits(Z)-bit
   integers needs at most two attempts in expectation, followed by
   binary search over m prefix sums. For Z > 0, exactly Z of the
   2^bits(Z) equiprobable strings succeed, and each ticket has one
   successful string. Fresh strings give uniform independent draws.
   The conditional expected random bit count of a vector is thus at most
   twice its ticket count times bits(Z). All per-vector limits are
   uniform over reachable states, so the expected work is bounded
   by summing these conditional costs over trials actually entered. Time and space need no array
   of Z entries. Counts, tolls and rational scores admit exact
   arithmetic on polynomially many bits.

6. For h positive retained levels at most 1+ceil(log₂ h) jobs
   suffice, plus polynomial input and output work, e.g. O(ℓ(n+m))
   for explicit levels. All bounds are polynomial for W ≤ Cb. This
   is an **expected** polynomial bound. There is no finite worst-case
   bound on the number of random draws over all possible bit streams.
   Every returned output meets the stated comparison and stretch.

## Separate results

The earlier four-stage positive-real construction gives
O(n^(11/18) log^9(2n)), implying the same advertised numerical
rate for 1 ≤ s₁ ≤ n^(7/9). That result is separate from this
archive. The unrestricted positive-real extension remains open
here. GridLimit.lean documents why a direct change of units
can have exponentially large numerical cost.
