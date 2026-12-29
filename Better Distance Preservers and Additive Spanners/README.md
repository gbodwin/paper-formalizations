# Better Distance Preservers and Additive Spanners

Lean 4 formalization of [Greg Bodwin and Virginia Vassilevska Williams, arXiv 1505.05599v4](https://arxiv.org/pdf/1505.05599v4). See the [source-to-proof ledger](LEDGER.md) for the precise statement of each result, assumptions and repairs. The entry point [LongPath.lean](LongPath.lean) imports the full development.

## Results

| Paper result | Lean statement | Scope |
|---|---|---|
| Theorems 1 and 6 | [Better.theorem_six](Better/Lower.lean) | Every size n = 4ʲ with j ≥ 1 and 0 ≤ p ≤ n² admits a consistent scheme with at least min(n + √n p, n√p)/16 overlay edges. |
| Lemma 8 | [Better.Greedy.size](LocalSize.lean) | Any deletion order gives at most 3(n + √(npσd)) edges. The source diameter is measured in the input graph. |
| Theorems 2 and 10 | [Better.Greedy.ten](GreedyRate.lean) | Any fixed shortest-path table admits a schedule. Every completed run preserves all requested distances and uses at most 18(n^(2/3)p^(2/3) + np^(1/3)) edges. |
| Lemma 7, necessity of the linear term | [Better.LongPath.sharp](LongPath.lean) | One endpoint pair on an n-vertex path forces n−1 edges and has zero branching events. |
| Theorems 4 and 12 | [Better.Balls.unit_error](Coefficient.lean) | For each ε > 0, one constant K works for all graphs and all real 1 ≤ E ≤ n^(1/3). The spanner uses at most KnE edges and has additive error at most n^(3/7+ε)/E^(9/7). |

The last row is an alternative unconditional argument. The [weighted sweep](LiteralBalance.lean) follows the paper's conditional approach with the explicit uniform preserver conjecture. Conjectures 3 and 11 remain open here. Cited external results and the scope of the general exponent formula are listed in the ledger.

## How the proofs differ from the text

- Minimizing undirected edges does not control every branching event of the selected routes. [Retie.lean](Retie.lean) controls directed support on the same overlay. The [deletion proof](LocalDelete.lean) uses that support only for analysis.
- The printed average-degree threshold k can leave fewer than k² demands for a round. [BatchObstruction.lean](BatchObstruction.lean) proves this on cliques. The [corrected schedule](Rounds.lean) uses 8k, preserving the theorem's edge bound up to a constant factor. Selection is existential. The [matrix implementation](MatrixRuns.lean) counts reads and writes in the executable deletion calls.
- The clustering proof floors a selected real radius once to obtain an integer. [BalancedConflict.lean](BalancedConflict.lean) shows why this matters. The general single-term formula in §3.4 needs a positive denominator. [Denominator.lean](Denominator.lean) tests the unrestricted version.

## Check the proof

Run from this paper directory with elan, Git and a Linux shell. The package pins Lean 4.34.0 and mathlib revision 5ed2965256430c3649e86755f9576b54eca72435.

```bash
sha256sum --check --quiet SHA256SUMS
lake exe cache get $(grep -h "^import Mathlib" *.lean Better/*.lean | cut -d" " -f2 | sort -u)
lake env bash verification/check.sh
```

The script compiles every module in dependency order in fresh storage, rejects placeholder tokens, checks recursive axioms and replays each module with leanchecker. It also replays LongPath as a single extension of the preceding verified modules. For ordinary development, use `lake build LongPath`. The package is self-contained within this directory and has its own verification commands.

The proof modules contain 2,533 declarations. The audit permits only propext, Classical.choice and Quot.sound. The verification drivers are outside the proof imports.
