# Independent review of the spanner encoding repair

**Verdict.** Faithful for unit weights, with two qualifications about the literal constant and the dependence on f. No proof gap found in this scope.

Reviewed `files/Oracle.lean`, SHA-256 `b66ee5e82d4fd0b32c40e9c86ae85f66f109d0b411233f3eee703c1b09813295`, against arXiv:1710.03164v1 lines 157–186 and 200–201, extraction SHA-256 `5980b7571402d9706c5d79a19e24869cbc404dc4356f7960b4fd3206cbdec1f6`.

- `reader` fixes one encoder and reader per public vertex type before the mode, stretch, budget and graphs. The reader recovers H from a Boolean list and returns surviving unit distance in H. Subgraph inclusion gives the lower inequality and `span_distance` the upper. Failures are legal in G, including edges absent from H. The list length is observable. This proves information-theoretic existence with unrestricted query time. It gives no storage bound for arbitrary real weights.
- `fits` chooses one budget for all orders per mode and positive k,f. For n ≥ 2 it gives at most 144⌈log₂ n⌉ n^(1+1/k) f^(1−1/k) bits. Orders zero and one have no edges. Theorem 5 at k ≥ 3 displays f^((k−1)/(2k)), leaving an extra factor f^((k−1)/(2k)) in the comparison besides the logarithm. Fixed f absorbs this factor. Uniform logarithmic optimality in varying f does not follow, even from matching displayed powers alone.
- `six_bits` addresses literal lossless storage. On eight labels, choose two of 28 edges in 378 ways. There are only 127 strings of lengths zero through six. Each graph can serve as its own spanner. This defeats the exact coefficient-one binary bound on arbitrary labelled spanners. It leaves O(|E| log n) intact and does not by itself prove any lower bound for approximate readers allowed to merge inputs.

Signed by the independent automated mathematical reviewer, Codex fidelity subtask. Source review and independent counting only. No Lean rerun.
