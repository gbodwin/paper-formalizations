# Author review

This earlier review describes its own checkpoint. See [the current constructions and operation model](runtime.md) for later changes.

**On additive spanners in weighted graphs with local error**  
Reyan Ahmed, Greg Bodwin, Keaton Hamm, Stephen Kobourov and Richard Spence  
[arXiv 2103.09731v2, 8 May 2021](https://arxiv.org/pdf/2103.09731v2)

## What is ready to review

For finite simple undirected graphs with strictly positive real edge weights, Lean proves the seven quantitative existence bounds and the supporting statements in the [twelve-lemma map](statement-map.md). The three executable graph constructions cover Theorem 1, parts 3–5, for positive rational weights. All three use finite relaxation tables. None enumerates walks. The [verification record](verification.md) distinguishes new work from preserved earlier runs. Human author review remains pending.

| v2 statement | Runnable interface | Output and proof | Relation to v2 |
|---|---|---|---|
| 1.3, lines 598–779 | TwoDP.run L P | Every demand, +2W, at most 16 n p^(1/3) edges | Deterministic greedy root selection replaces the random trial and slack argument. See [choice and charges](two-dp.md). |
| 1.4, lines 780–864 | Pairwise.run L P | Every demand, +4W, at most 169887768 n p^(2/7) edges | Deterministic covers and recursive slack reduction. The two endpoint covers can differ. See [demand implementation](demand.md). |
| 1.5, lines 865–898 | DP.run L j q f or DP.packed L j q g | At most 244800 j n ceil(n^(1/5))² edges on every input. Failure on any ordered pair is bounded by 2^(−q) + n²/128^j under uniform supplies. | Two samples, explicit size caps, clipping, retry limits and exhaustion. See [randomized implementation](four.md). |

All results use the host weights. Each returned edge is an original edge, and a host shortest walk is a lower bound for every subgraph walk. Every upper bound uses that demand's own shortest-path peak. The footnote at lines 160–161 fixes consistent ties. The formal conclusions quantify over every shortest walk individually, hence include every consistent choice. The internal demand selector minimizes peak and need not itself give a globally consistent family. Disconnected demands impose no finite upper-bound obligation. The all-pairs probability statement assumes n > 0. The pairwise programs accept empty graphs and empty demand sets.

## Points to inspect against the printed argument

* **Theorem 1.3.** Lines 618–620 use strict inequalities on both sides of the missing-edge threshold. Equality goes to the long case in the repaired rate proof. The probability displayed at lines 637–642 is a pre-rejection calculation. The accepted samples have a size-conditioned law. The [rate audit](original-rates.md) explains the replacement bounds. The executable uses the same local detour principle via a different covering rule.
* **Theorem 1.4.** The paid prefix and suffix use the full outer pieces of the chosen path. When m = 0 the pivots still supply light neighbors. For a connector, the graph is compared to an explicit feasible detour under the frozen missing-edge budget. No unconstrained shortest-path premise is required. Endpoint order is ensured before applying the local inequality.
* **Theorem 1.5.** The program retains the two printed rates after clipping to one. It adds caps to obtain a worst-case edge budget, and it accounts for exhausting the supplied words or a label tape. The exceptional set is simultaneous over ordered pairs. Choosing the failure exponent proportional to log n recovers a high-probability statement with logarithmic overhead.
* **Other results.** The first two sparse bounds and both lightness bounds are mathematical proofs. The three interfaces above do not implement those four algorithms. See [scope audit](scope-audit.md) for the subdivision result, the direct weight proof, the lightness example and the repaired lemma statements.

## Why the pairwise +4W constants differ

Both proofs take r = ceil(p^(1/7)), d = r², m = floor(n/r⁵) and k = floor(n/r⁴). Both pay at most 1 + 2 units for the seed and ends, where one unit is n r². They differ in how the remaining edges are chosen.

| Cost source | Deterministic Pairwise.run | Existential originalRate14 |
|---|---|---|
| Root trees | 384·6 = 2304 units | 6 units |
| Constrained bridges | (384·12)² = 21233664 units | 12² = 144 units |
| Total per pass or accepted trial | 21235971 units | 153 units |
| Repetitions per residual reduction | 1 | 400 |
| After geometric sum and rounding | 21235971·2·4 = 169887768 | 153·400·2·4 = 489600 |

In the deterministic proof the factor 384 pays for three exceptional families. Their union has size at most p/128. In the sampling proof a passing trial has success probability at least 1/81 for each fixed demand. The inequality 128·80^400 ≤ 81^400 and averaging yield a choice with at most p/128 residual demands. This step selects an outcome by existence. It gives no 489600 guarantee on the edge set returned by Pairwise.run. The separate all-pairs finite-supply program uses 1600 trials per block to accommodate exhaustion. Its coefficient 244800 multiplies j n r² before rounding. The [final fidelity review](fidelity-review.md) distinguishes this from the coefficient after rounding and from the accepted-sample law.

## Verification boundaries

The pinned extraction matched the 65,084-byte digest and all 19 recorded section hashes again. The original PDF byte hash remains unavailable. The [source record](source.md) documents that distinction. No paper-specific external assertion enters the Lean proofs as an axiom. The alternative proofs, repairs and executable classifications above are substantive review items. Tests use independent mathematical implementations within the same verification process. They do not provide external expert sign-off, a proof of entropy generation or full RAM running time.
