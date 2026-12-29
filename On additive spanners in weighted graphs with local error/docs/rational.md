# Executable +2W spanner and bounded binary sampling

**Version note.** The current +2W entry point is [TwoDP.run](two-dp.md). References below to exhaustive search concern the preserved Ordered.run. The [author-review guide](author-review.md) compares all current interfaces.


This document describes an earlier checkpoint. [The new +4W map](four.md) implements the previously existential all-pairs construction on rational graphs.

## What is new

The runnable construction implements the deterministic greedy proof of Theorem 1.3 in PlusTwo.lean. This is a replacement for the randomized selection in §3.2 of arXiv 2103.09731v2. The original clipped-rate development remains separate. Theorem 1.3 concerns positive real weights. The executable implementation accepts exact positive rationals. Its guarantee uses the very same real-valued network predicates as the unrestricted proof.

Run the small example after building the two roots.

    lake build LocalError.EdgeTable LocalError.BitAll
    lake env lean -DautoImplicit=false -DwarningAsError=true --run scripts/Example.lean

The example output is saved in verification/example.log. The first three cases show the selected shortest path followed by the actual returned edges. The fourth shows two binary words feeding the clipped sampler.

## Input and result

For n vertices numbered 0 through n−1, supply a list L of unordered edges paired with rational weights and a finite set P of ordered demands. The concrete Lean entry point is `LocalError.Ordered.run L P`. It returns none on loops, nonpositive weights or repeated undirected edges, including a reversed duplicate. A clean input returns some H, even when H is empty. The graph is the simple graph of the supplied edge set. The total weight function defaults to 1 off this set, which cannot change any host walk cost. The theorem `entry` proves agreement with every row, and the independent contract `RationalCheck.table` proves that every returned edge was supplied.

The theorem `run_spec` proves that the returned H satisfies Spans P H 2 and

    |H|³ ≤ 16³ n³ |P|.

For every demanded pair and every shortest host walk p, there is an H-walk costing at most cost(p) + 2 peak(p). The peak is the maximum along p, with 0 for a trivial walk. There is no obligation to connect different components. The empty demand set yields the empty output. The more general `build_spec` accepts any finite graph with decidable adjacency, a vertex enumeration covering every vertex, and an exact rational realization of the weight function.

## Refinement to the existing construction

| Executable choice | Evidence | Abstract interface discharged |
| --- | --- | --- |
| degree | degree_spec | The previous cubeRootUp, including p=0 |
| walks and optimum | walks_complete, candidates, disconnected, optimal, first_min | All shortest routes are enumerated. A result minimizes cost and the specified secondary key |
| incident and seed | low_spec, seed_spec | initLight, with at most nd edges |
| hop and rooted | hop_spec, rooted_spec | tree, including the ≤n size bound and all routes toward a root |
| around and purchase | around_spec, purchase_spec | demand, with the exact attachment predicate and d times the missing purchase size at most six times the attachment count |
| roots | first_heavy, roots_aux, cover_spec | cover, with at most d roots and the same residual incidence bound |
| assemble and build | assemble_spec, build_spec | plusTwo and theorem13 on the actual computed union |

Each row supplies a concrete witness to the indicated specification. The earlier theorems use existential choices, so identity with some previously hidden choice is neither necessary nor asserted. The final proof applies the original inequalities to the returned components. It does not search over subgraphs for one satisfying the target guarantee.

The light seed takes the d cheapest incident edges, where d is the least integer with p ≤ d³, or all incident edges at smaller degree. The demand path minimizes cost, then peak. The root parent path minimizes cost, then hops. Each tie remaining after both keys is resolved by the earliest enumerated walk. Enumeration emits the trivial walk when possible, then extends through neighbors in increasing vertex order. The first_min prefix is strictly worse, so skipping an earlier equal key is impossible. The first_heavy prefix contains no earlier qualifying root. All choices are made on rational costs, with price_cast and top_cast proving the comparisons agree with the network.

The seed stays fixed while computing each attachment set. Pick the first vertex hitting more than p/d of the outstanding demands, add its rooted first-hop edges and remove its covered demands. The implementation unions the selected trees after computing all roots, which does not affect the frozen attachment sets. Buy the remaining demands' missing edges. The positive weights ensure every shortest walk uses fewer than n edges. The exhaustive enumeration also includes walks with repetitions. Dense graphs can require exponentially many walks and the implementation may recompute them. No polynomial-time claim for this search, table validation or graph assembly is made.

## Binary supplies

For m possible outcomes, use b = ceil(log₂ m) bits per word when m > 0, with b = 0 at m = 1. Low indices carry low bits. `Bits.read` examines at most q complete words, skipping values ≥ m. Every integer below m decodes by a checked equivalence. The generic proofs give

* exactly (2ᵇ − m)^q supplies with no usable word, and failure fraction at most 2^(−q) for m > 0,
* equal multiplicities for every decoded outcome, via the exact cross-product identity in `Bits.uniform`,
* at most bq charged bit reads on every supply and at most 2b on average over the full uniform supply space.

For j rows on n vertices with t labels, m = (tⁿ)^j. The code uses base-t digits in vertex order within each row and row order within the tape. `Bits.sample n t j k f` runs the earlier clipped sampler on the first decoded tape. Only binary words are retried at the outer layer. A decoded tape that exceeds its row cap throughout is an inner timeout. An accepted empty vertex set has a present label. These three outcomes stay distinct in the returned data.

For t > 0, `sample_spec` and `mean_bits` give an upper bound of q j n ceil(log₂ t) bit reads per supply and 2 j n ceil(log₂ t) on average. Charging one comparison per word and the previous sampler operations on a decoded tape gives a total at most

    q j n ceil(log₂ t) + q + 3 + (3n+1)j.

This is a finite counting model with uniformly supplied bits. It charges each bit of an examined word once. It excludes creating a physical random source, computing large powers, converting the binary integer to digits, representing functions and actual machine execution. The decoder uses whole tapes, so these excluded arithmetic costs can be substantial.

## Transfer to the earlier +4W guarantee

`Bits.stackCode` gives an explicit equivalence for the entire stack of tapes in the all-pairs construction. For positive integer r with r² ≤ n ≤ r⁵, j blocks and q binary words, `Bits.bitAll` proves an exceptional fraction at most

    2^(−q) + n²/128^j.

Outside that set, the output has all-pairs +4W. Every output has at most 244800 j n r² edges. Exhaustion of all words returns the empty graph. The argument counts every input and fixes the graph map before choosing an input. The underlying +4W tree and bridge map remains existential. Only the deterministic +2W algorithm above has executable graph assembly here.

## Checks and limits

The audit includes the three additional raw contracts RationalCheck.allTies, RationalCheck.table and RationalCheck.exactBits. A separate Python implementation enumerates simple paths by permutations, reconstructs the seed, attachment sets, greedy choices, trees and final edges, and checks all shortest ties directly. It uses rational arithmetic. The executable driver covers 729 four-vertex tables with each edge absent or weighing 1/3 or 2/3, two demand families per table, six additional cases and four malformed tables. Among the valid cases are 171 demand instances with different shortest-path peaks, 70 with the same minimum key, 183 runs adding residual edges and 21 tree additions contributing new edges.

The binary tests exhaust 16 parameter spaces, including zero words, singleton outcome spaces, zero rows, non-power-of-two ranges, retries and clipped probabilities. They compare all 13,049 supplies with direct digit arithmetic and check counts and uniformity. These comparisons are independent implementations within this verification process. They do not establish external human review or an independent kernel. The source pin and original PDF limitations remain in [source.md](source.md).
