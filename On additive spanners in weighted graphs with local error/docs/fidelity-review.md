# Fidelity review of the 126-module release

This earlier review describes its own checkpoint. See [the current constructions and operation model](runtime.md) for later changes.

This document describes the preceding release. See the [additional audit](context.md) for the six unnumbered results and current totals.

**On additive spanners in weighted graphs with local error** · [arXiv 2103.09731v2](https://arxiv.org/pdf/2103.09731v2) · 8 May 2021

A separate AI reviewer and the packaging agent independently compared the pinned text, theorem statements, executable proof paths and companion. They found wording and source-link issues. Neither found a mathematical defect in the reviewed Lean guarantees. No proof changed. Human author review remains pending.

The source is the labeled 65,084-byte extraction with SHA-256 `24477400ec413f638ba167e4e562fe131490cbed5fc83dc3d08a7f6a5d9f6ab5`. The L61 stamp and all 19 consecutive section hashes cover lines 0–1304. The [source digest record](source-digests.json) records the extraction. Original PDF bytes were unavailable, so this digest identifies the text only.

## Quantifiers and the local benchmark

Definition 2 at L112–114 uses the heaviest edge on a shortest path for that demand. L160–161 fixes consistent shortest paths. For finite simple undirected graphs with strictly positive real edge weights, the Lean conclusions cover every tied shortest walk, including any such consistent selection. For example, if two shortest routes of cost four have peaks two and three, +2W requires cost at most eight under the smaller peak. A route of cost nine passes only the larger local budget. A large edge elsewhere cannot relax either test.

For a reachable demand the minimum-peak shortest route suffices because the multiplier is nonnegative. The pairwise programs select such routes. Root tables minimize cost and then hops. Remaining deterministic ties can yield different paths and edge sets from the historical exhaustive reference. No global consistency of the internal selections is asserted. A diagonal demand has the empty route. A disconnected demand has no shortest walk to test. Each output is a subset of host edges with unchanged weights. For lightness the comparator is connected and spanning, and the direct weight inequality avoids dividing by a zero tree weight.

The three runnable interfaces take finite tables on Fin n with positive rational weights, unique undirected edges and no loops. Invalid tables are rejected. Both pairwise interfaces accept empty demands and n = 0. The randomized guarantee requires n > 0. The other four headline results remain mathematical proofs. No zero-weight extension follows from the informal example at L907–908.

## Which edge bound belongs to which construction?

Let p count ordered demands and H denote the returned or existential edge set. The paper gives asymptotic rates at L143–151. The numerical constants below come from the formal proofs.

| Claim | Program on rational input | Accepted-sample existence proof |
|---|---|---|
| 1.3, L612–779 | TwoDP.run_spec gives card(H)³ ≤ 16³ n³ p | originalRate13 gives card(H)³ ≤ 12800³ n³ p |
| 1.4, L798–864 | Pairwise.run_spec gives card(H)⁷ ≤ 169887768⁷ n⁷ p² | originalRate14 gives card(H)⁷ ≤ 489600⁷ n⁷ p² |
| 1.5, L865–898 | DP.run_spec gives card(H) ≤ 244800 j n r² and card(H)⁵ ≤ (979200 j)⁵ n⁷ | originalRateAll gives ≤ 61200 j n r² on accepted inputs. originalRate15 gives card(H)⁵ ≤ (244800 j₀)⁵ n⁷ |

In row 1.5, r = ceil(n^(1/5)), j counts blocks and j₀ = floor(log₂(n²))+1 for positive n. Rounding r² costs a factor of four. The two occurrences of 244800 have different meanings.

The deterministic +2W cover uses coefficient 16. The accepted-sample proof budgets eight units for each of 400 trials with factors two each for recursion and rounding. Its missing-edge threshold includes the equality left open at L618–620. The accepted draws use the conditional law described in the [mean-cap analysis](original-rates.md).

For +4W, the deterministic coefficient is 8·(3 + 384·6 + (384·12)²). For accepted samples, 128·80^400 ≤ 81^400 permits averaging over 400 trials to reduce the residual count to at most p/128. This gives 8·400·(3 + 6 + 12²) = 489600. **Only the existence argument obtains this latter coefficient here.** It cannot be assigned to Pairwise.run. Both proofs use a frozen seed. Constrained connectors are purchased only when feasible, as stated at L880–882.

## Finite sampling and exhaustion

Section 3.3 uses rates 6d/n and 6/d with d = r². The program clips rates to one and adds floor-of-mean caps and finite retries. One binary word codes a whole stack. For m ≥ 1 possible stacks the width is b = ceil(log₂ m). Under uniform q-word supplies exactly (2^b − m)^q inputs fail to decode. This is at most a fraction 2^(−q). The first usable word gives equal multiplicities for all stacks. Conditioning on success requires positive success probability. The conventions include q = 0 and width zero for m = 1.

Outer exhaustion returns an empty graph. A decoded trial with either label tape exhausted contributes no edges and incurs sampling charges but zero graph scans. The other trials remain available. The success lower bound for a fixed demand on a uniform stack is 1/324 per trial, including label exhaustion. The inequality 128·323^1600 ≤ 324^1600 gives a factor 1/128 per block. For each fixed P one exceptional set of supplies has fraction at most 2^(−q) + p/128^j. All supplies satisfy the size bound. Outside that set the union satisfies all demands in P and all their shortest ties simultaneously. Taking P to be every ordered pair, q = a+1 and j = j₀+q gives failure at most 2^(−a) by DP.allPairs.

Two checks explain the corrected companion text.

* For n = 25, d = 4, a tree tape has 1250 rows and cap 24. Selecting all vertices in every row forces exhaustion. With q = 4096 and j = 512, the probability of decoding and seeing this particular exhaustion is at least (1−2^(−4096))·(24/25)^31250, greater than 2^(−4096) + 625/128^512. Hence the bound cannot cover every inner exhaustion.
* For n = 55, join two disjoint unit-weight ten-vertex cliques by one edge of weight two and add 35 isolated vertices. The nine-light seed omits the bridge. Selecting just one isolated tree root and no connector vertices is legal at rates 54/55 and 6/9. This completed trial misses a cross-clique demand despite paying for 163350 neighbor positions.

## What the counters measure

Write h = max(n−1,0) and s(k) = h n²(k+1). For +2W, T distinct targets and R chosen roots cost S = (T+R)s(0) neighbor positions. Key comparisons C ≤ S and compared edge terms U ≤ 2hC. With input numerators and denominators bounded by 2^b, sublist sums have numerator and denominator bounded by 2^((b+1)h) and comparison cross products by 2^(2(b+1)h).

Pairwise.run bounds slots by (p.log₂+1)·((p+n)s(0)+n s(n)), with natural log₂ of zero defined as zero. In DP.run each completed trial with samples A and B uses card(A)s(0)+card(B)s(floor(n/r⁴)) positions. The program also bounds label charges and supplied binary digits. The earlier cubic label estimate assumes r² ≤ n. The full graph proof allows r² ≤ 3n, covering n = 2, 3 as well. See [two-dp](two-dp.md), [demand](demand.md) and [four](four.md) for the definitions and limits. These polynomial component bounds omit parts of the computation, including lookups, allocation, full integer costs and entropy generation. The abstract's machine-time assertion remains unverified here.

## Review trail

The [statement map](statement-map.md) now resolves ambiguous names and corrects proof line ranges. The companion links Lemma 1 to incidence on the actual walk, states the light-attachment condition for Lemma 6 and links the separate feasible-detour proof for Lemma 8. It distinguishes exhaustion from final failure and clarifies the sampling and runtime hypotheses.

All 126 modules and the verification manifest match the reviewed candidate. The strict build, kernel replays and recursive axiom checks are preserved evidence from that candidate and its stages. This review read the compiled environment afresh and checked all 1,741 declaration names. The [crosswalk](../verification/crosswalk.tsv) originally resolved 178 references to 176 distinct declarations across 47 rows, plus a separate Graph.lean file reference. Resolving names checks links. The mathematical comparison was a separate reading of the statements and arguments.

Run the following from an extracted package. The last two lines require the built dependencies and project modules. The Python checks include the two examples and 80 finite binary-law cases. They supplement the Lean guarantees.

    python3 scripts/check_archive.py
    python3 scripts/check_crosswalk.py
    lake env lean -DautoImplicit=false -DwarningAsError=true scripts/ReviewIndex.lean > review-names.local
    python3 scripts/check_crosswalk.py review-names.local

With the labeled extraction available, run `python3 scripts/check_source.py PATH_TO_EXTRACTION`. See the [verification notes](verification.md) for the preserved proof evidence.
