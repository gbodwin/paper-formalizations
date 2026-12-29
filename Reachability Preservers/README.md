# Reachability Preservers: New Extremal Bounds and Approximation Algorithms

Amir Abboud and Greg Bodwin · [arXiv 1710.11250v3](https://arxiv.org/pdf/1710.11250v3) · Lean 4.34.0

[Source-to-proof ledger](COVERAGE.md) · [Runtime and DAG reduction](RUNTIME.md) · [Figure 1](REGIME.md) · [Approximation guarantee](AUTHOR-REVIEW.md) · [Source fingerprints](SOURCE.md)

The four main extremal bounds have finite proofs for directed graphs. The algorithmic results have Lean proofs of the size, probability and service guarantees, with a separate written runtime analysis. Some arguments replace or correct printed steps. The ledger records the domain and dependencies of each numbered item.

## Results

For n vertices, p distinct ordered requests and σ allowed sources, let m count retained edges. Write RP for the least edge bound valid for every instance with those counts.

* Theorems 1 and 2 give m ≤ 3n + ⌊√(npσ)⌋ and m ≤ 6n + 3(⌊(np)^(1/3)⌋+1)² respectively. See [collisions](ReachabilityPreservers/Collisions.lean), [hitting](ReachabilityPreservers/Hitting.lean) and the [sampling proof](PROBABILITY.md).
* Theorems 5 and 13 give RP ≥ n^(2/(d+1)) p^((d−1)/d) / C(d) for integers d ≥ 1, n ≥ 2 and 1 ≤ p ≤ n² in the unrestricted problem. Theorems 6 and 15 give n⁴pσ ≤ (180 RP)⁵ for n ≥ 2, 1 ≤ σ ≤ n, 1 ≤ p ≤ nσ and n⁴σ⁶ ≤ p⁹. [Both proofs](LOWER-BOUNDS.md) are independent of the external geometric results. The separate [torus argument](NUMERICAL.md) takes the precise vector input explicitly.
* The corrected Figure 1 implication uses p = ω(n^(2/3)) and pσ = ω(n). The small-source conclusion holds for σ³ ≤ n. The displayed lower bounds alone do not establish superlinear growth at equality p³ = n². See [Regime.lean](verification/Regime.lean).
* Theorems 3 and 9 retain general directed inputs. [Uniform.theorem_nine](ReachabilityPreservers/Uniform.lean) avoids computing the extremal function. Every lifted output has at most 6 RP edges. The high-probability O(Mσ log n) work argument, with M input arcs, uses indexed input and random words. [The implementation analysis](RUNTIME.md) handles isolated vertices and the sparse shortcut.
* For Theorems 4 and 11 the [finite approximation theorem](verification/Author.lean) gives exponent 4/7+1/b and failure fraction at most n^(−c) in powered form for n ≥ 2, b ≥ 1 and c ≥ 1. It applies directly to arbitrary directed graphs. Exact fallback is potentially expensive. The paper's polynomial-time reduction for fixed ε invokes the cited small-OPT service at α = 3/35. The [full Lemma 3 repair](LEMMA-THREE.md) includes polynomial sampling and a shortest-path baseline. No verified polynomial-time rational LP implementation is claimed.

## Checking the proofs

Use the repository root with its pinned toolchain and dependency manifest. The explicit Lake target contains 148 library modules. The verification scripts below use Linux and Python 3 with assertions enabled. Install the pinned dependencies or populate the mathlib cache first.

```sh
lake --wfail build ReachabilityPreservers
python3 -B 'Reachability Preservers/verification/check.py'
python3 -B 'Reachability Preservers/verification/coverage.py'
python3 -B 'Reachability Preservers/verification/ledger_check.py'
python3 -B 'Reachability Preservers/verification/regime_check.py'
python3 -B 'Reachability Preservers/verification/dag_check.py'
```

The first driver checks the library, axiom dependencies and separately stated contracts. The coverage driver compiles all 16 supplemental modules into a fresh temporary directory, replays the aggregate with imports in a fresh Lean kernel, replays each supplement and checks the recursive dependencies of all 4,645 declarations in scope against propext, Classical.choice and Quot.sound. [Coverage.lean](verification/Coverage.lean) is the final supplemental entry point. These are Lean kernel checks, with no claim of verification by a separate kernel.

The other scripts check the ledger, integer regimes and SCC projection and lift. The Python deletion simulator is a reference implementation. Its containers, pseudo-random generator and running time are outside the Lean proof. The implementation bounds in RUNTIME.md concern the specified indexed algorithm.
