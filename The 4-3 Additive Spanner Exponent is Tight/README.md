# The 4/3 Additive Spanner Exponent is Tight

Amir Abboud and Greg Bodwin, [arXiv 1511.00700v2](https://arxiv.org/pdf/1511.00700v2), 11 May 2020.

The Lean development proves the three lower bounds for every positive ε. It also records a counterexample to the strict local bound in Claim 7, proves the sufficient non-strict version, and checks both subdivision conventions from footnote 1. The dimension comparison in footnote 2 uses explicit external exponent data. [The crosswalk](CROSSWALK.md) identifies the scope of each result and each correction.

## Verify

Use the repository's pinned Lean 4.34.0 and mathlib, with the dependency cache populated. From the repository root run

```sh
lake env python3 'The 4-3 Additive Spanner Exponent is Tight/verify.py'
```

This paper has an isolated verification driver. It creates a new object directory under the repository's Lake directory, excludes the checkout's previous project objects, compiles all 44 modules with implicit variables disabled and warnings as errors, loads [Complete.lean](Complete.lean), audits the recursive dependencies, runs finite tests, and runs both module replay and fresh aggregate replay with Lean's official checker. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Python uses only the standard library. Root Lake targets and workflows are unchanged.

## Entry points

* [Additive.lean](Additive.lean) gives the labelled graph and variable-length bitstring statements.
* [Fidelity.lean](Fidelity.lean) fixes the graph family before the edge-budget multiplier and checks encoders that can depend on graph order.
* [Shorter.lean](Shorter.lean) supplies the optional short-chain proof. [Details.lean](Details.lean) covers the spanner definition, the dimension comparison and the original sphere construction. [Independent.lean](Independent.lean) consumes these results.
* [Review.lean](Review.lean), [ExactFamily.lean](ExactFamily.lean), [Split.lean](Split.lean) and [Appendix.lean](Appendix.lean) cover weighted emulators, deletion masks, integral segment selection and the layered family.
* [Obstacle.lean](Obstacle.lean) specifies the executable incidence format. [Main.lean](Main.lean) runs the generator. The output describes the original long-chain family. The independent tests also reassemble it with shorter chains.

## Run the generator

After verification, use the new object directory printed in the compile commands as the first entry in LEAN_PATH. For example, from the paper directory with the Lake dependency environment active, run `lean --run Main.lean 1 1 2 68`. The arguments are the horizontal dimension, positive base length, coordinate range and any disabled demand IDs. An optional leading `--edges` enumerates all oriented adjacent pairs by testing all ordered vertex pairs, which is costly on large outputs.

A G row lists the parameters followed by the order, number of demands, chain length L and original distance. Each A row gives a chain ID a and its two clique IDs. Join consecutive vertices from a(L+1) through a(L+1)+L. Group the first and last vertices at their respective clique IDs and join each group into a clique. Each Q row contains a demand ID, disabled bit, terminal IDs, 2k chain IDs and 2k−1 pairs of turn endpoints. Delete just the listed disabled turns in both directions. The compressed field count and the optional E rows are certified in `Obstacle.field_count` and `Obstacle.edgeRow_exact`.
