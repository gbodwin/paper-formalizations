# Optimal Vertex Fault-Tolerant Spanners in Polynomial Time

[Lean formalization] of the results in [Bodwin, Dinitz and Robelle, arXiv:2007.08401v3](https://arxiv.org/abs/2007.08401v3). This source tree targets the specified preprint. The [statement ledger](Ledger.md) maps the results to source pages and Lean declarations. [Review notes](Review.md) distinguish original statements, corrected calculations and alternative proofs.

## Main results

For finite undirected simple graphs with nonnegative weights, the development proves the vertex-fault-tolerant stretch and size guarantees, the high-probability and deterministic constructions, and their bounds in the paper’s normalized operation model. The edge-fault consequence uses the same output. Worst-case vertex-fault size optimality is independent of the girth conjecture.

| Result | Starting point |
|---|---|
| Theorems 1.1 and 1.3, randomized constructions | [Paper](PolynomialVFT/Paper.lean), [Runtime](PolynomialVFT/Runtime.lean), [Cap](PolynomialVFT/Cap.lean) |
| Theorem 1.2, deterministic construction and incidence generation | [Generate.Paper](Generate/Paper.lean), [Scans](Generate/Scans.lean) |
| Page 4, weighted non-fault-tolerant speedup | [Weighted.sortedHop](Weighted/Result.lean), [algorithm](Weighted/Output.lean) |
| Edge faults and worst-case size comparison | [Edges](Ledger/Edges.lean), [Applications](Ledger/Applications.lean) |
| Lemmas 3.3 and 4.4, one-sample and empirical fractional moments | [Power](Empirical/Power.lean), [Mean](Empirical/Mean.lean) |
| Theorem 5.1, arbitrary real δ>1 | [Distinct](Generate/Distinct.lean), [Training](Generate/Training.lean) |
| Theorem 5.2, prescribed alphabet 2≤q≤n | [Exact](Universal/Exact.lean), [Tail](Universal/Tail.lean) |

The page 4 construction sorts weighted edges, then makes decisions by hop reachability. It outputs a weighted (2k−1)-spanner with at most 2 n^(1+1/k) edges and at most 452 k n^(2+1/k) charged operations. There is no extra logarithm. The theorem requires no agreement with the exact weighted greedy edge set. The proof covers ties, zero weights, empty graphs and every integer k≥1. Freeze contains separate results about exact distance decisions.

The ledger records the avoidance correction in Lemma 4.2, a constant correction in Lemma 5.3 and the range needed by multiplicative balance. Intermediate calculations and constructions that require replacement are identified there. Runtime theorems count declared operations, including unit-cost comparisons and indexed memory access. They do not assert a bit-cost bound for arbitrary real weights or benchmark a compiled implementation.

## Reproduce the proofs

Use Lean 4.34.0, Lake, Git, Bash, Python 3.11 or newer and the pinned packages in lake-manifest.json. From the repository root run

    lake exe cache get
    bash verify.sh

The script checks the tracked byte manifest, source origins, import coverage and independent numerical tests. It builds [Release.lean](Release.lean), checks signatures and recursively audits the new declarations, then [replays the full project](checks/Replay.lean) in an empty kernel and compares the type of every dependency. Only propext, Classical.choice and Quot.sound are permitted as axioms. For a focused build use `lake build Weighted.Result`. Full verification also includes the analytic dependencies for Theorem 5.2.

[ORIGINS.json](ORIGINS.json) gives source digests and original package names. [SHA256SUMS](SHA256SUMS) covers all other files. Project code uses the inherited [MIT license](LICENSE). The two external source subsets under vendor retain their respective Apache 2.0 licenses and upstream metadata. See [Third-party sources](ThirdParty.md).
