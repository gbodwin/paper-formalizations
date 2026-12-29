# Light Edge Fault Tolerant Graph Spanners

Lean 4 formalization for [arXiv 2502.10890v3](https://arxiv.org/abs/2502.10890v3), with the three source clarifications below. [The claim index](claims.tsv) links all 37 numbered items and three algorithms to the corresponding PDF pages and available declarations. It distinguishes cited results and open questions from internal proofs.

## Principal results

* [Theorem 10](Proof/ApprovedTen.lean) keeps the upper bound for every positive ε. At stretch (1+ε)(2k−1), the native upper coefficient is 1+16√f(9+2048 ε⁻¹ n^(1/k)) times the minimum 2f-preserver weight. The lower clause uses **0 < ε ≤ 1/k** and gives n/(96 f² k) at competition 2f−1 on every order n≥2. For a one-vertex simple graph the weight denominator is zero and a positive lower ratio is unavailable. An optional result in ElasticLower.lean has a stretch-dependent coefficient. The main theorem does not depend on that result.
* [Theorem 13](Proof/Sharp13.lean) uses the voting construction at q=2f and q=⌊(2+η)f⌋ for arbitrary η>0. Write L=λ(n,(1+ε)2k), d=max(2,f) and h=q+1−2f. The represented-real conclusion has stretch at most (1+9ε)(2k−1) and weight at most 12(1+32dL/h) times the original q-preserver optimum. Here L≤9+2048 ε⁻¹ n^(1/k). For the first budget h=1 and d≤2f. For the second, h=⌊ηf⌋+1>ηf and d/h≤2/η. This gives both stated orders for n≥2 since a single edge witnesses λ≥1. At zero optimum we state the weight inequality directly.
* [Algorithms 2 and 3](Proof/LightEFTApproved.lean) sample each previously accepted nonseed ID independently at **1/max(2,f)**. This changes only f=1. They take **C log(n+m+2)** trials per host for unrestricted multiplicity. The implementation uses 128(s+6) times the binary digit count of n+m+2 at confidence index s. Compact simple inputs have m≤n², so the count is O(log n) for fixed s. Neither change affects the fault budget, comparison budget, insertion threshold 1/8 or quota h. The original 1/f retains every earlier failed ID at one fault. The original n-only union bound does not account for unbounded host and candidate counts.

## Proof path and scope

The [finite producer](Proof/FrontID.lean) builds a genuine two-approximate q-preserver in the represented rational costs. The proof bounds internal port costs below the spacing of attainable original rational sums. The [packing proof](Proof/RobustPorts.lean) connects every robust pair in each of q+1 colors. Removing projected cycles preserves those paths and congestion at most two. The [tree vote](Proof/TreeBallot.lean) is unchanged when evaluated on the whole forest containing the eligible tree. Fair words yield fresh independent batches and [simultaneous adaptive accuracy](Proof/Accuracy.lean). Both algorithms use one shared prior accepted set. The older deterministic construction and earlier sampling variants remain separately named. The final endpoint is LightEFTSpanners.NativeWeighted.Layers.Sampler.Sharp.theorem13.

The [finite runtime theorem](Proof/SharpJob.lean) allows parallel original IDs, positive rational weights, a rational threshold t>1 and q≥2f. The optional clipping stage retains the q+1 cheapest copies per pair and transfers the result back to the original graph. Failure probability including rejected words is at most (n+m+2)^−s. A uniform polynomial in n+m+b+digits₂(q)+s+3 bounds the metered arithmetic RAM work on every tape. Here n and m are the vertex and ID capacities, b bounds binary rational widths, and s is counted numerically. The two-approximation is passed conservatively to an earlier six-approximation interface for the final bound. The positive-real extension proves existence of a single finite representation, with input weights rounded up by at most 1+min(ε,1). The runtime theorem takes finite loopless records, q and threshold as inputs. It does not price conversion from an arbitrary real oracle or parsing unencoded real parameters.

The lower constructions at competition cf take c fixed, with constants depending on c. The numerical girth-conjecture corollaries retain their hypothesis. [The vertex-fault obstruction](Proof/VertexLower.lean) proves the lower limitation adjoining Question 35. The proposed matching upper bound remains open. Historical comments in imported proofs describe the particular variant proved there. The index and principal endpoints specify the current scope.

## Reproduce

With Lean 4.34.0 via elan, Python 3.11+, Bash, GNU coreutils and the pinned mathlib dependency, run from this directory.

```sh
lake exe cache get
bash check.sh
```

The script reads the exact module order, compiles from source with warnings as errors and implicit variables disabled, audits recursive types and bodies, and replays the entire audited mathematical closure into an empty kernel. It also validates all source references and selected dependency paths. Only propext, Classical.choice and Quot.sound are permitted. Use FULL_IMPORT_REPLAY=1 to additionally invoke leanchecker --fresh on the entire imported environment, including unrelated library declarations. The checker programs Audit.lean and Replay.lean are outside the mathematical import closure.
