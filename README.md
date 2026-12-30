# Improved Online Reachability Preservers

Lean formalization of Greg Bodwin and Tuong Le, [arXiv:2410.20471v1](https://arxiv.org/abs/2410.20471v1). The [source map](SOURCE_MAP.md) records mathematical conventions, corrections to the preprint and the status of remarks. The [library entry point](Improved%20Online%20Reachability%20Preservers/OnlineReachabilityPreservers.lean) imports the paper proofs and their complete local module dependencies.

The [corrections and conventions](SOURCE_MAP.md#corrections-and-conventions) specify the common reference graph in the remark after Theorem 15, the inclusive online branching windows in Lemma 28 and the late hub charges in Lemma 22. The headline guarantees are unchanged.

## Results

The fixed-input graph algorithms work on general finite directed graphs. They cover the online pairwise and endpoint-restricted guarantees, the separation from the insertion model, the offline pairwise bound and both non-adaptive models. The uniform-cost directed Steiner guarantee is in expectation on each fixed feasible trace. Feasibility holds on every tape.

The internal bridge benchmarks use split closure at every cutoff. The last arc and river keep their original arrival tags. The full cleaning lemma uses the full benchmark. The ordinary bridge type and the external literature's extremal function retain their usual meanings.

## Check locally

Use the toolchain specified by `lean-toolchain`, Git and Python 3. The manifest pins mathlib and its dependencies. From the repository root run

```sh
lake exe cache get
bash scripts/check.sh
```

The script checks the source closure, builds the paper target with warnings fatal, runs the recursive dependency and axiom checks, and replays the declarations in a new Lean kernel environment. The build may reuse valid Lake outputs. Replay starts with upstream imports only. It checks all safe local declarations together, including generated names. The audit traverses types and values from every safe local declaration and rejects any reachable unsafe or partial declaration. Compiler-generated recursion helpers outside the kernel proof graph are listed separately. One private partial metaprogram, `proveReplayPolynomial`, constructs ordinary proof terms for arithmetic bounds. The kernel checks those terms independently. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Reading order

Start with the [source map](SOURCE_MAP.md), then follow the named modules in [the source directory](Improved%20Online%20Reachability%20Preservers/OnlineReachabilityPreservers). Most of the code supports explicit algorithms, input processing, randomized subroutines and running-time bounds. The controller statements specify which primitive operations they charge.

The [license](LICENSE) covers this repository's contributions. The paper is linked separately.
