# What runs and what is counted

This document describes an earlier checkpoint. [The new +4W map](four.md) implements the previously existential all-pairs construction on rational graphs.

This extension checks the two procedures below against the immutable mean-cap development. It also proves an unconditional all-pairs sampling theorem. The graph predicates, tie quantifiers, seven headline results and twelve documented lemma scopes are unchanged. Source locators refer to the versioned extraction described in [source.md](source.md).

## Lemma 10, pages 15–17

`Scan.run w keep α es` takes the ordered edge keys along a shortest path. The executable inputs are rational edge costs, a Boolean missing-edge function and rational 0 < α ≤ 1. The network theorem requires agreement with the real costs and missing flags only on this path. The host has positive weights. T is a connected spanning seed of edge weight at most one, T ⊆ H, and every path edge has weight at most W ≤ n. The name UnitTree imposes connectivity and the weight bound. Acyclicity and minimum total weight are unnecessary here.

Coordinates proves that shortest walks have no repeated edges and that host distance between two edge starts equals the absolute difference of prefix costs. Scanning the path records costs even across edges already in H. The resulting candidate list contains exactly the missing edges. The implementation takes the first maximum on ties. It deletes every candidate whose start is at distance at most 2α times this maximum, including equality. Tags and Screen show that every step conforms to the earlier deletion relation. Fuel equal to path length suffices. The earlier all-runs argument covers every maximum tie choice.

In `Network.executeDeletion`, write J for the returned set, z for total missing weight and q for the number missing. The output has no duplicates, uses only missing edges, and satisfies z ≤ (1+4α)w(J). The start-centered hop balls for J are disjoint. Their union has at least αz/10 vertices beside the path within the original αW budget.

For path length L and s selections, M maximum comparisons and D radius checks satisfy M+s=D and 2D ≤ q(q+1). Three charges per path edge cover cost access, coordinate addition and a missing flag test. Each selection uses two multiplications. Each screen uses subtraction, absolute value and comparison. The certified total is

    3L + M + 2s + 3D ≤ 3L + 2q(q+1) + q ≤ 2n² + 4n.

This counts rational primitives. It does not price bit sizes, list allocation, recursion, counter instrumentation or the internals of input lookups. It neither builds the shortest path nor counts materializing the hop balls. No distance oracle is used.

## Pages 11–14 and the original sampling rates

For a vertex enumeration vs without duplicates, `Bernoulli.sampleTape vs k tape` consumes up to j rows. Each row labels the n vertices in Fin t, t > 0. With b = min(k,t), select labels below b and stop at the first count at most floor(nb/t). Output includes the accepted row and its chosen vertices, or an explicit timeout with an empty list. An accepted empty sample is distinguishable from timeout. The deterministic program never enumerates a space of random outcomes. Uniform input tapes implement independent labels via finite counting.

* `sample_spec` identifies the first accepted row, attempts, exact roots and absence of duplicates. The theorem assumes vs enumerates the vertex type once. Probability bounds require n > 0.
* `work` counts three setup operations for clipping, multiplication and quotient, two per inspected label for reading and comparing, one count increment per inclusion even in rejected rows, and one cap comparison per attempt. If a rows are consumed and h is the total number of inclusions, the bill is 3 + 2na + h + a ≤ 3 + (3n+1)j. `totalWork` gives the sum over all tapes divided by their count at most 3 + (3n+1)(nb+t), for every j.
* `event_card` proves equal input multiplicity for every accepted labeling. Swapping two acceptable rows at each index permutes tapes and preserves the first success index. The proof never assumes independent vertex choices after conditioning. `halfPass` uses the expected attempt bound at horizon 2(nb+t). Each timeout consumes the entire horizon, so at least half the tapes pass.
* `singleTape` and `bothTape` retain hit fractions 1/5 and 1/81 among passing tapes under the earlier size hypotheses. `Network.tapeTwo` uses k/t = 6/(d(m+1)). `Network.tapeFour` uses 6d/n and 6/(du), with the same frozen initialization, integer windows, size and cap premises as exactFour. Both constructions consume the actual selected vertex lists. The first gives a conditional 8nd edge bound and the second 153nd. Their graph-building maps are existential, fixed before the tape is drawn.

## Unconditional all-pairs theorem

For positive integer r with r² ≤ n ≤ r⁵ take d = r², u = 1, m = 0 and connector budget floor(n/r⁴). Two independent passing events have joint fraction at least 1/4. A failed sampler contributes an empty graph for the entire trial. For each ordered pair the success fraction among all inputs is therefore at least 1/324. The integer inequality 128·323^1600 ≤ 324^1600 reduces per-pair failure to at most 1/128 per block. This is a finite-horizon modification of the mean-cap proof with 400 already accepted draws per block. The extra factor accounts for exhaustion.

`Network.tapeAll` chooses the graph map K before quantifying over all tape stacks f. For j blocks the union has at most 244800 j n r² edges on every input. The exceptional set occupies at most n²/128^j of the complete input space. Every other input satisfies +4W for all pairs simultaneously, for every shortest-path tie. `Bernoulli.cubicBill` bounds the sum of the two sampler bills in each of the 1600j trials on every stack by

    1600j (6 + (3n+1)·4(n²+n)).

`Network.chargedAll` proves existence of a successful stack with these bounds when n² < 128^j. The earlier originalRate15 covers all graph sizes without this r-range restriction. No step charges the time to find a favorable stack. The unconditional counting theorem applies to a uniformly supplied stack without searching for one.

The bound assumes one label access as a primitive. It excludes generation of unbiased labels from bits, evaluation of input functions and their tail adapters, list length and storage overhead, instrumentation, success flags, conversions to sets, graph unions, trees, constrained shortest routes and the remaining graph algorithms. It certifies selected operation counts only. The polynomial-time assertion on page 1 remains open in this formalization. The deletion and sampling arguments serve different parts of the paper and their costs are kept separate.

## Independent checks

`scripts/Contract.lean` expands the graph guarantee, sampling cost and deletion mass directly from the public inputs. `scripts/RunCases.lean` executes the functions. `scripts/execute_tests.py` independently recomputes deletion distances by summing intervening edges, handles rational boundaries and checks full distributions against direct finite enumeration. The logs cover 8,736 paths and 7,866 tapes in 54 parameter settings, including 2,652 maximum ties, 1,240 exact-radius comparisons, 1,439 exhausted tapes and 738 acceptances after retry. These are implementation checks within the same verification process. They provide no premises to the proofs and imply no external human review.
