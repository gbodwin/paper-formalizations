# Testing Core Membership in Public Goods Economies

[Combined statement map and current scope](../README.md) · v7


This baseline includes the closed-cube characterization, first-order analysis, counterexamples and the rational LP reduction. See the [statement map](STATEMENTS.md), [corrections](CORRECTIONS.md) and the [combined scope](../README.md). The later Log-Deletion project gives the general primal tester.

## Reproduction

Use the toolchain in `lean-toolchain`. In this directory with Git, Lake, Python 3 and the pinned mathlib cache available, run

```bash
lake exe cache get Mathlib.Analysis.Convex.Deriv Mathlib.Analysis.Convex.Continuous Mathlib.Analysis.LocallyConvex.Separation Mathlib.Analysis.Calculus.LineDeriv.Basic Mathlib.Analysis.Calculus.Deriv.Inv Mathlib.Topology.Connected.PathConnected Mathlib.Analysis.Normed.Module.FiniteDimension Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp
bash checks/verify.sh
```

The first command may need network access for the pinned dependency checkouts. Compiled dependencies and build products are excluded from the source archive. The independent checks are separate tools and do not enter the proof dependency graph.
