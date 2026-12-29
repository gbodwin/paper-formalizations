# Preserving Distances in Very Faulty Graphs

Earlier mathematical review of [arXiv 1703.10293v1](https://arxiv.org/pdf/1703.10293v1), 30 March 2017. The pinned 1,930-line text extraction has SHA-256 b493229614a558e62d22c3a3409269d9d8ef3ea756b1b7bf6f3be4878aca02a7. Page and line references refer to that extraction. See README.md for provenance and the full statement map.

## Findings

A separate Codex reviewer read the source and v1 statements for B.3 and B.6 independently. Both auxiliary conclusions and both input supplies survived review. Two arguments in the printed transfers need care. The Lean proofs use global distance potentials. This review does not certify the external papers cited in v1 and does not constitute human peer review.

### B.3 · L1540–1547

One family is chosen before the exponent loss. Each graph has exactly n vertices, admits a two-coloring and has two disjoint equally sized terminal sets. Eventually each set has floor(√n) vertices. For each integer p≥1 the same family eventually has |E|^(10p) ≥ n^(11p−1). The threshold can depend on p. The comparison has slack 8p+12 in the integer exponents. With p=1 the displayed bound is linear. The family covers arbitrarily small positive losses by letting p increase.

The asymptotic lower estimates apply eventually. At n=1 disjoint singleton sets are impossible. The family has a graph at every size, with empty sets allowed initially. Isolated terminals are permitted by L1547. Their infinite distances cannot create extra short demands.

The minimizing subgraph retains every originally length-L pair. If some remaining edge were avoidable for all of them, deleting it would give a smaller admissible subgraph. Separation excludes shorter walks. The resulting conclusion applies to every retained edge and every shortest path for its witnessing pair, including ties. The proof makes no indispensability claim about edges discarded before taking that minimum.

### B.6 · L1640–1649

The same δ=1/30734 determines both requirements. The terminal count is floor(n^(15366/30734)), where 15366/30734 = 1/2−δ. The set P consists of all length-L cross pairs in G. It is fixed before H. Only the failing member of P can depend on H. For sufficiently large n, taking H empty forces P to be nonempty. Taking H=G would be impossible under the strict edge cutoff, so the assertion cannot hold by sparsifying an already sparse G.

For |H|^20000 < n^20001, every surviving walk of length a for the missed pair satisfies (a−L)^30734 > n. Equality at a perfect power would fail this test. Disconnection also satisfies it. This pointwise result gives the stated little-o implication for ε=1/20000. All sufficiently large integer sizes are covered. The exponent comparison gives 30738·20000−30735·20001 = 29265.

### The two reduction checks

Review.viaB3 composes supply34 with family34. Review.viaB6 composes supply35 with family35. The latter uses the underlying Additive.build estimates, including the budget (g+3)d² ≤ 4n. The exported lemmaB6 statement alone does not carry those internal numerical choices. With core scale t the gap is g=t² and the selector tolerance is β=t. After resizing to N vertices the transfer gives N ≤ 274β^30735. For example, N ≥ 274^30736 suffices to obtain β ≥ N^(1/30736) from this inequality.

At L1570–1579, a suffix starting inside the target tree need not contain a core crossing. For B.4 one can instead use the full path between opposite leaves. Before the first visit to the target side, the segment after the last source-side leaf lies in the core. It costs at least L. An excursion outside adds at least one more edge.

At L1758–1788, a different good leaf encountered after entering the core can be much closer in the whole graph than it is in the selector tree. The tree bound alone cannot be applied to that whole-graph distance. The checked reduction uses attached selectors and a feasible potential on all surviving edges, including routes that reenter a tree. These issues concern steps of the printed arguments. They do not contradict B.3, B.6 or either main lower bound.

### Main results and boundaries

Theorems 3.4–3.6 have independent direct proofs. None depends on the later Auxiliary aggregate or the B.8 diagnostic. The direct 3.5 exponents are 1/10000 for the edge surplus and 1/30734 for the tolerance. The 3.6 result is for a common deterministic decoder, with two-sided additive error and at most three edge faults. No randomized decoder bound is asserted. B.8's disjoint deletions alone do not ensure simultaneous readout. The separate subdivision example also shows that the permitted terminal exponents need not yield superlinear bit count.

For 2.1 and 2.8 the size, correctness, sampling guarantees and specified scan charges are checked. Total RAM runtime remains outside scope. The formula in 2.8 uses 2^f+1 in the denominator. The flattened text at L673 loses superscript formatting. The earlier page review and the balance of L688–704 inform that reading. Literal target pruning in the vertex-fault argument needs the documented repair. Theorems 3.1 and B.9 use explicit sufficiently large size budgets. B.9 constructs at most the budget and proves its edge bound at that budget. The exact-fault and sign conventions in 3.2(3) differ from the checked B.2 version.

Weighted results use nonnegative weights. The 4.2 zero-cost diagnostic concerns quantification over all shortest paths, subject to the tie-breaking distinction in §1.2. The 4.1 proof handles zero weights. The 4.3 and 4.4 lower bounds use integer weights and the oracle result assumes deterministic decoding. Review.exactCount verifies the demand convention in 4.5–4.6 by extending to n ordered pairs in V×V. The numbered results and their boundaries are mapped in README.md. No independent verification is claimed for every introductory summary, the cited literature, the conjectures or the announcement of derandomization in footnote 6.

### Reproducibility

The archive retains every one of the 64 proof-library source files from the Appendix archive, SHA-256 4fe84d08546ac89bb640d9ac531b2679703d8e8f6bd06d366f8b576407083295. These 2,080 declarations remain unchanged. The added checks/Review.lean is a separate check file. It includes three named theorems and inspects project-local dependencies for 18 roots. Its traversal checks required construction dependencies, rejects use of the diagnostic examples and tests independence of the three direct results from the later auxiliary proofs. The full recursive axiom audit covers both proof libraries. See verification.log and review.log for separate fresh kernel replays.

checks/challenge.py tests boundary arithmetic, the two local path-inference issues and all 1,022 nonempty three-by-three incidence cores of uniform lengths one or two, with 6,912 edge tests. The star examples isolate logical steps and do not purport to be the full asymptotic constructions. The other six finite checks are preserved. See README.md for reproduction.
