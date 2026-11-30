# Depth-first ordered support traversal

`EdgeFactorOrderedGeneration.foldUntil` visits loopless supports with nondecreasing outdegree in the order used by `edgeLists`. The equality `foldUntil_eq_foldl` holds for every accumulator, consumer, and stop predicate. The traversal tests the predicate before opening another branch, so the compiled evaluator receives one completed support at a time.

`RationalUniversalEdgeFactor.compute_compiler_eq` still gives the exact universal integer factor for real weights and prices at rational budgets. In the general branch, reaching the proved ceiling of `n - 2` ends the traversal. The reached row choices and demand and region lists are enumerated locally. The general search can still be exhaustive.

`OrderedDepthFirstSmoke` compares the complete order of the 26 supports at three vertices and tests a consumer on 65 vertices that stops at the first support.
