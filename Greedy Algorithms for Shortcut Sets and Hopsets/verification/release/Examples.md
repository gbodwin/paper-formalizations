# Why the source qualifications matter

## Algorithm 1

**Claim at issue.** The paragraph immediately before [Algorithm 1](https://arxiv.org/html/2511.20111v2#alg1) attributes a uniform size bound of \(O(n^2/\beta^2)\) to the displayed maximum-potential-decrease rule for both shortcuts and hopsets. Here the potential includes the full hopdistance of each pair strictly over \(\beta\), and zero for all others.

**Finding.** The claim fails on directed acyclic graphs. It fails also on the very same inputs interpreted as directed hopset instances with unit weights. The size returned by every maximizing tie rule can exceed any constant times \(n^2/\beta^2\). This is a counterexample to the bound itself, independently of defects in the argument in §2.2.

### A diagram of the obstruction

Take \(k\ge1\), set \(a=2^k+3k\) and \(\beta=a+3\). Each batch \(i=0,\dots,k-1\) has \(2^i\) sources and three private internal vertices. Each last private vertex connects to both common arms. There are no other edges.

~~~text
    one source    → x₀ → y₀ → z₀ ─┬─→ A₀ → A₁ → ··· → Aₐ
    two sources   → x₁ → y₁ → z₁ ─┤
    four sources  → x₂ → y₂ → z₂ ─┼─→ B₀ → B₁ → ··· → Bₐ
        ⋮                          │
    2^(k−1)       → xᵢ → yᵢ → zᵢ ─┘      i = k−1

    The vertical bus denotes all zᵢ→A₀ and zᵢ→B₀ arcs.
    It contains no vertex and no path between different zᵢ.
~~~

The layers have ranks zero for all sources, 1, 2, 3 for x, y, z and \(4+j\) for either arm at position j. Every arc advances one layer. There are \(n=3a+1=3\beta-8\) vertices and \(n+k-2\) edges. All ordered reachable pairs have a unique original path. Exactly the demands from each source to the two tips have length \(\beta+1\). A closure edge in the weighted interpretation has weight equal to the rank difference. These differences telescope, so every augmented route is shortest in weight and both objectives agree at every legal state.

Suppose the surviving batches are 0 through m. Their combined source count is \(2^{m+1}-1\). Adding \(x_m\to z_m\) retires both tip demands from each of the \(2^m\) sources of batch m. Each retirement saves the entire \(\beta+1\) potential units. An edge ending on an arm can retire at most one demand per surviving source, hence at most \(2^{m+1}-1\) in total. An edge ending in any other private batch cannot affect batch m and has at most \(2(2^m-1)\) demands available. No new violation can arise. Every maximizing choice must therefore clear exactly batch m. This argument also handles m = 0.

After exactly k rounds all demands are served. In contrast, the two edges \(A_0\to A_a\) and \(B_0\to B_a\) suffice for all the original demands. With \(k=6\) one gets \(n=247,\beta=85\), and successive numbers of retired demands 64, 32, 16, 8, 4 and 2. The asymptotic contradiction is the unbounded k against \(n^2/\beta^2<9\). In fact \(k=\Theta(\log n)\).

The checked roots are Batch.no_constant and Batch.weighted_no_constant. The informal attribution to the displayed algorithm now uses Õ(n²/β²). Generic existence and the matching comparison retain their own statements.

## The comparison following Theorem 1.4

For the bidirected path on n = 2^(k+20) vertices, take β = n/2. The samples are processed by the original RawGeneralGreedy driver.

    0 ↔ 1 ↔ 2 ↔ ··· ↔ n−2 ↔ n−1

The checked SamplePath.family inequality gives at least (2k+41)² − 3 output pairs. Here the expression F = (n/β)^(3/2) + n²/β³ equals 2^(3/2) + 8/n. Thus F log n cannot bound the output up to a universal constant. SamplePath.unbounded quantifies over the constant and starting index. This example concerns the specified driver. It gives no lower bound for all kernel choices. The approved polylogarithmic comparison follows from RawGeneralGreedy.output_card_log.

## Figure 2, minimum subpaths and phase constants

Use $n=1000$, $D=10$, $L=20$ and 38 chains. The two nontrivial components are a fork with a common tail and a separate directed path on vertices 20 through 39. Vertices 40 through 999 are isolated and uncovered. Every path has at most one uncovered vertex. Every vertex of the two components has its own singleton chain except for the two indicated pairs. No preprocessing changes a normalized distance.

```text
        1 → 2 → 3 → 4 → 5 → 6 → [ 7 →  8 ] ──┐
      ↗                                        ↘
    0                                           17 → 18 → 19
      ↘                                        ↗
        9 →10 →11 →12 →13 →14 → [15 → 16 ] ──┘

    Additional arcs     every 1…6 → 16       every 9…14 → 8
    Separate path       20 → 21 → … → 39
```

Both early vertices 7 and 15 are reachable from 0, so paths valid from 0 cannot use the cross arcs. From 1 the early vertex 15 is unreachable, so 1 can enter 16 directly. Similarly for the other arm. From 0 to 19 the minimum is 11. The segment from 1 to 19 on the upper minimum has cost 10, whereas the valid route through 16 costs 5.

At every row below, the gain is maximized over **every** strict reachable pair of the original DAG. Use the indicated maximizing edge to advance to the next row. Steps 0 through 5 affect only the separate path.

| Step | Maximum | Potential | Fork best | Path best | One maximizing edge |
|---|---:|---:|---:|---:|---|
| 0 | 20 | 2025 | 28 | 294 | 25 → 33 |
| 1 | 14 | 1731 | 28 | 126 | 33 → 37 |
| 2 | 13 | 1605 | 28 | 90 | 21 → 25 |
| 3 | 11 | 1515 | 28 | 90 | 27 → 31 |
| 4 | 11 | 1425 | 28 | 42 | 28 → 33 |
| 5 | 11 | 1383 | 28 | 48 | 23 → 28 |
| **6** | **11** | **1335** | **28** | **28** | 1 → 6 |

At step 6, 11 > 10, but 28 × 216 < 8000 and 28 × 256 < 8000. The gain increase between steps 4 and 5 is intentional.

Run check.py for the exhaustive finite calculation. The code includes the endpoints of same-chain pairs and compares two methods. The 38-chain cover is within the 200-chain budget. Run witnesses.py for a separate finite test of the named chord and for the uniqueness issue in §4. These are executable diagnostics. The Lean progress proof uses the best legal edge anywhere in the closure.

## Literal halving fails at the cutoff

At n = 8, take eight singleton chains and only the two edges shown below.

    [0] → [1] → [2]    [3]    [4]    [5]    [6]    [7]

Initially L = 3. The only improving edge is 0 → 2. After it is inserted the maximum is 2, the stopping threshold. No insertion can make the distinct endpoints count as one chain. This is ChainActiveHalvingCutoff.active_floor_blocks_literal_half. The [progress proof](Progress.md) and ShortcutRAM.phase_exit give the corrected budget.
