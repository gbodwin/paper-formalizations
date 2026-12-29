# Greedy Algorithms for Shortcut Sets and Hopsets

[arXiv 2511.20111v2](https://arxiv.org/abs/2511.20111v2) · [Source audit](verification/source-scope.md) · [Lean declaration index](verification/release/claims.json) · [Reproduction](verification/release/README.md)

The proofs use the original greedy scores. Both algorithms allow any maximizing choice in their progress arguments. The executable implementations resolve ties deterministically. The proof of cubic progress works with the source-dependent validity rule in Algorithm 2.

| Statement | Verified result |
|---|---|
| Theorems 2.1 and 1.4 | Algorithm 1 gives the tilde size bound for hopsets. For shortcuts the DAG analysis pays one logarithm. The sampled general directed construction pays at most four. |
| Theorem 1.7 | For nonnegative directed or undirected weights the matching guarantee uses the paper’s benchmark with the enlarged input budget and reduced comparison budget. |
| Theorems 1.5 and 5.1 | On DAGs with n ≥ 8, Algorithm 2 has O(n(1 + log* n)) edges and O(n^(1/3)) hops. The verified dense implementation starts from raw records. |
| Corollary 5.3 and Lemma 5.6 | The stream is output-linear on nontrivial chain rows. The directed chain-cover algorithm runs in almost-linear time given the explicitly cited minimum-cost-flow theorem [16]. |

Three corrections govern this verification. The original Algorithm 1 needs a tilde in the introductory size attribution. After Theorem 1.4 the general directed comparison holds **up to polylogarithmic factors**. Lemma 5.7 halves the maximum only down to the stopping threshold and uses a larger constant. The [examples](verification/release/Examples.md) explain each correction. The displayed main asymptotic theorems are unchanged.

The [release directory](verification/release) contains the two exact proof closures and build instructions. Its manifests select the version of each module for each Lean toolchain. The older library at the repository's default build target and the chronological diagnostics predate these results. Use the release checks for the full claims. The source audit distinguishes Lean results, mathematical explanations, cited inputs and limitations.
