# A Unified View of Graph Regularity via Matrix Decompositions

Lean 4 formalization of [arXiv 1911.11868v5](https://arxiv.org/abs/1911.11868v5). The [source map](source-map.csv) records the printed statements, corrections, algorithmic reductions and scope limits for 29 groups of claims. Names below omit the initial GraphRegularity namespace.

## Main results

* The original greedy mathematical definition uses a single positive diagonal. The constructive approximation uses a separate positive vector and an ordered signed list. There is no claim of a polynomial exact signed greedy trajectory.
* Calibration.signed gives the signed symmetric existence result of Lemma 10. [Gate.Trial.Symmetric.ten](src/SymEndpoint.lean) covers the constructive version at the requested accuracy. The full ordered search returns the first passing length or the exact singleton fallback.
* [Gate.Trial.Partition.weakBound and strongBound](src/PartEndpoint.lean) charge the partition procedures under the ordinary signed service contract. See the source map for the mathematical schedules and error estimates.
* Theorem 16 uses a supplied model with cut residual at most ε|E|/4. The direct comparison retains exact bisection cardinality and all three additive ε|E| guarantees. Reference [14] does not supply the exact-cardinality result. Gate.Trial.Handoff.loopless and Gate.Trial.Partition.Looped.loops give graph executions for Corollary 17. The looped packet supplies row delimiters, diagonal tags and a half-accuracy header.
* [Gate.Trial.Partition.Linear.nineteen](src/PartNineteen.lean) gives exact normalized selection on nonnegative rational matrices. Time is polynomial in the dimension, input width and **numerical** sum of the natural costs. At zero sum there is no admissible positive-volume pair. The approximation result is unchanged. The exact LP argument does not cover arbitrary signed residuals.

## Symmetric output

For n positive the unary parameters are n, b and κ. The compact rational header contains 0, 1, n, 8κ, ε, a, C and 4. The compact matrix is on a second tape. The input must encode the graph adjacency matrix with bit bound b on its entries and on a, C and ε. The theorem assumes ε positive, a and C at least one, inverse-square coverage at scale a, and the prefix budget C W. The real vector estimate and ordinary signed service are explicit hypotheses.

The machine computes τ = 8aCεW using the matrix sum and the diagonal sum so each undirected edge counts once. Zero mass or ε above one gives an empty list with unit weights, a zero model and a copy of the input as residual. Otherwise the machine processes the ordered record from newest to oldest. It writes each mask and its transpose on separate streams, both with the exact half coefficient. It restores increasing term order and retains the shared length r, so the index set is Bool × Fin r. Each update contributes to the stored matrix M. The residual tape contains every entry of A − diag(e) M diag(e) in row-major order.

[SymDecode](src/SymDecode.lean) specifies the output layout. [SymProgram](src/SymProgram.lean) proves the time decomposition and the bound (n+b+κ+2)^d (U+1) for a fixed d and port charge U. [SymAccuracy](src/SymAccuracy.lean) applies the calibrated count, per-term mass and cut error bounds to the returned record. The final theorem absorbs a polynomial port charge into the exponent.

## External algorithms and cost model

The local work is measured in finite-control transitions with a fixed number of stacks over finite alphabets and unary counters. This interpretation relies on the individual transition definitions and physical solver contracts. The general Lean type for a machine alone does not enforce locality. Theorems assume correctly formatted inputs and the stated promises.

The ordinary cut service supplies a deterministic absolute rectangle for a signed matrix and returns the input tape intact. It charges the solver, conversions and quadrant evaluation in U. Alon and Naor [Theorem 3.3](https://web.math.princeton.edu/~nalon/PDFS/cutnorm3.pdf#page=7) gives a deterministic sign estimate of 0.03. [PartCut](src/PartCut.lean) proves the mathematical reduction using four quadrants. The resulting factor 3/400 suffices for κ = 200. The separate real vector estimate uses the real Grothendieck inequality.

The LP service supplies exact optimization over bounded rational programs with valid optimal witnesses on feasible requests, polynomial output width and polynomial time including encoding. The [rational LP theorem](https://www2.isye.gatech.edu/~nemirovs/OPTITR2024.pdf#page=464) and basic-solution minor bounds support these hypotheses. The local proofs include request construction, transport and reply handling. Neither the SDP solver nor the rational LP solver is implemented here.

## Reproducible checks

Use Lean 4.34.0 at commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b` and mathlib at `5ed2965256430c3649e86755f9576b54eca72435`. From the repository root with the pinned Lake dependency cache prepared, run

```sh
paper='A Unified View of Graph Regularity via Matrix Decompositions'
python3 "$paper/verify.py" --inventory
lake env python3 "$paper/verify.py" --jobs 3
```

The inventory checks SHA-256 digests and the import graph. The full command builds all 808 modules in a fresh temporary directory with automatic implicit declarations disabled and warnings treated as errors. It rejects project objects on the initial dependency path. [Closure](Closure.lean) traverses declaration types and bodies, allowing only propext, Classical.choice and Quot.sound. [Joint](Joint.lean) replays the project declarations against a fresh external baseline at trust level zero. Compiler-generated partial recursors are outside kernel replay. Both smoke drivers exercise finite cases. The six symmetric checks use small test widths to exercise actual subroutines. The quantified theorems establish correctness at the generated widths.
