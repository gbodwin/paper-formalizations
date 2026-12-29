# Scope of the reconstructed 124R proof

The reference is [Bodwin and Hoppenworth, arXiv 2207.11832v2](https://arxiv.org/pdf/2207.11832v2). Pages are printed numbers. This is a reconstruction from Lean115 and the recovered [historical audit](predecessor/Unlayered-2207.11832v2-Audit124.md). Its links and receipt describe an earlier archive. Use the links below for 124R.

* [Numbered statements](notes/index.md) covers the 11 definitions, 6 theorems, 20 lemmas and 18 propositions. [Scope notes](notes/scope.md) give explicit hypotheses and finite constants.
* [Supporting claims](notes/claims.tsv) maps 61 additional entries by page, including replacements, counterexamples, cited work and informal claims. This updates the historical table. A row can cover several related assertions.
* [Additional declarations](notes/additions.md) maps all 54 historical names and the three subdivision helpers to their new lines. A match of names alone establishes no equivalence of signatures.
* [Mathematical review](REVIEW.md) checks the interpretation and records what remains outside the certificates. [Dependency closures](notes/dependencies.md) list the modules reached by the six compiled roots.

## Numbered results

The graphs are finite, simple, undirected and unweighted. Requests are sets of ordered pairs. An originally connected request disconnected by a subgraph witnesses failure. The [real-error statements](Unlayered/RealErrors.lean) and [quantitative statements](Unlayered/RealBounds.lean) use arbitrarily large sizes, with an arbitrary lower threshold N. The budget is at most b n edges.

| Result | Scope in 124R |
|---|---|
| T1, T3 | The cited logarithmic stretch bounds, exact preserver bound n + p² and obstruction above the square-root threshold have internal proofs. |
| T2 | For every nonnegative real error function of order o(n^(1/7)) and every fixed real budget coefficient there are arbitrarily large hard graphs. |
| T4 | For every fixed real allowance and budget, a demand count with p(n)²/n tending to infinity and p(n) ≤ n² admits hard sets of exactly p(n) requests on arbitrarily large graphs. |
| T5 | Uniform A and threshold B. For each real b ≥ B and each N, a witness of size n ≥ N has guaranteed gap d ≥ 0 with n ≤ (A b⁸⁰ d)⁷. |
| T6 | For each sufficiently large real b there is a B depending on b. Arbitrarily large witnesses have n ≤ B p² and p² ≤ B n and guaranteed gap at least b. T4 chooses slack for strict failure. |
| D1–11, L1–4 | D4 restricts equality to nonzero coefficients. L1 is an existence reading. L2–3 use the grid hypotheses. L4 is before pruning, with arbitrary matching and a positive integral connector length within the area budget. Simplicity holds for this generality. |
| L5–10, L20, P4–5 | Integer dimensions and compatible scales. The annulus proof supplies a singleton term for arbitrary sectors and chooses radius and stripe count jointly. The active graph uses the prescribed matching and keeps all inner vertices. The historical hull and greedy selection steps are replaced. |
| L11–19, P1–3, P6–11 | Simple path decomposition, costs and potential bounds. L15 handles arbitrary inner walks. L17–19 apply to simple competitors. The lower bounds also have a direct walk argument. The P10 calculation uses cross multiplication. |
| P12–18 | A feasible program has a sparse optimum. P13–15 follow without a sign assumption on its value. P16 preserves the second family. P17–18 concern existence. The witnesses below rule out the stronger universal support claim and two intermediate inferences. |

## What the nine modules add

| Pages | Module | Formal conclusion and boundary |
|---|---|---|
| 3 | [Subdivision](Unlayered/Subdivision.lean) | With k private vertices per edge, a walk avoiding a link of a used edge on a unique shortest route has length at least (k+1)(length+1). For k ≥ 1 there are at most twice as many edges as vertices. Coverage is needed to conclude this for an arbitrary deletion and some request. |
| 4, 11–13, 20–21 | [ComposedUnique](Unlayered/ComposedUnique.lean) | Every walk no longer than the canonical route equals it for every demand in the actual pruned construction. Generic uniqueness uses a positive gap and the move certificate. |
| 4, 7, 9, 12, 16–19, 24, 33 | [ConstructionAudit](Unlayered/ConstructionAudit.lean) | At most one visiting request per direction, two available incidence slots per visitor, an empty corner, and bounds on total nonterminal visits. Direction length and width obstructions, maximum angle, vertical component bound and the disjoint half-route count. |
| 22, 32–33, 40–42 | [IntermediateBounds](Unlayered/IntermediateBounds.lean) | Chord length ≤ 1/t + ψt³. For positive subdivision count, separate connector and inner edge totals for quiet walks. Opposite weights cancel and the second family compresses to index c. |
| 28–32, 38–39 | [LPBoundary](Unlayered/LPBoundary.lean) | Two simultaneous bounds for all feasible real weights. At i = 1, negative horizontal residual forces a negative objective. A feasible optimum with two positive first-family weights exists at b = 1. |
| 31–32 | [ZeroResidual](Unlayered/ZeroResidual.lean) | Legal grid witnesses using actual distances. One has negative b and negative optimum. The other has b = 0 and vertical residual −1. |
| 15–16, 24–27 | [NegativeMove](Unlayered/NegativeMove.lean) | A simple same-stripe move with negative unadjusted cost and nonnegative adjusted cost exists in the product. This is a local move assertion. |
| 37–38 | [LatticeAudit](Unlayered/LatticeAudit.lean) | Euclidean lattice-ball count, injective short differences, cyclic sign obstruction, nonwrapping monotonicity and a skip inequality. Injectivity is explicit in the count. |
| 2, 9, 20, 23–25, 34 | [ProofArithmetic](Unlayered/ProofArithmetic.lean) | Request feasibility, zero coefficients, positive subdivision remainder, additive slack, corrected slope identity and unbounded radius and gap at fixed budget. |

## Dependency exclusions

The conditional reductions [Parameters](Unlayered/Parameters.lean) and [Forcing](Unlayered/Forcing.lean) are compiled and audited. A proof of their abstract input package is outside the scope. Every one of the 2,240 declarations outside those modules has zero direct references into them. A transitive path would require such a first step into the pair. The six closures in [the compiled export](evidence/dependencies.tsv) exclude both modules. T2, T4, T5 and T6 each reach the corresponding Round.Pruned theorem. All six stay within the predecessor, so the nine additions cannot change the conclusions or supply a hidden assumption. See [the traversal](closure.py) and [results](evidence/closures.log).
