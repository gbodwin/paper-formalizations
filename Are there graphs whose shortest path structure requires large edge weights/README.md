# Are there graphs whose shortest path structure requires large edge weights?

Aaron Bernstein, Greg Bodwin and Nicole Wein · [arXiv:2308.13054v4](https://arxiv.org/pdf/2308.13054v4) · 27 June 2025

This directory verifies the six numbered theorems, eleven numbered lemmas and the internal mathematical claims catalogued in the maps below. The proof uses finite simple paths, positive real weights on a common edge relation, and symmetric relations and input weights for undirected examples. Directed copies of undirected edges are allowed to receive different weights in the lower-bound conclusion, which makes the obstruction stronger. Reachability follows from the common support. The quotient in Definition 1.1 requires an edge. The all-DAG statement also has a pairwise form that includes edgeless graphs.

**Interpretation of page 3.** A preserver satisfies SP(H) ⊆ SP(G) including every H tie. Realizing a subsystem on the same support has exactly this meaning. Equality of the full systems can require exponentially larger aspect ratio. See [the approved correction and counterexample](SUBSYSTEM.md) and [earlier source corrections](CORRECTIONS.md). No numbered theorem or lemma depends on this distinction being erased.

## Reading the proofs

| Result | Main Lean declarations |
| --- | --- |
| Definitions 1.1, 1.2, 1.6, 1.9 | [Aspect, Preserves, OneSided, TwoSided](Weights.lean) |
| Theorem 1.3 and Figure 2 | [theorem13 and theorem13_all](DAG.lean), [Chain.matching](Chain.lean) |
| Theorems 1.4, 1.5, 1.7, 1.8 | [all14, all15, all17, all18](AllSizes.lean), [directed](Directed.lean) and [undirected](Undirected.lean) constructions |
| Theorem 1.10 | [all110](AllSizes.lean), [finite_grid](Growth.lean), [asymptotic estimate](Asymptotic.lean) |
| Pointwise interpretation and separation | [subsystem and full](supplement/Systems.lean), [separation](supplement/Split.lean), [pointwisePolynomial and systemClasses](supplement/Powers.lean) |
| Tie models and footnote 3 | [common-minimizer variants](supplement/Models.lean), [symmetric tie-breaking](Perturb.lean), [diamond and pentagon clarifications](supplement/Clarifications.lean) |

* [Register](register.csv) lists 37 entries at 43 PDF locations. Coordinates count the cover as page 1 and use page-local lines from Poppler with layout preserved.
* [Base crosswalk](proof-map.csv) gives 39 declaration references. [Additional crosswalk](additional-map.csv) covers 41 prose and illustration ranges. [Combined index](locations.csv) resolves 148 references to lines and file hashes. The original modules are here and the additional files are in [supplement](supplement/). A crosswalk prefix denotes a filename, not a Lean namespace.
* [Prior review](SECOND-READER.md) covers the earlier proof tree. [Extended review](FIDELITY.md) covers the additional modules. All theorem names live under BBW. The numbered results retain their original sources and signatures.
* The four open questions, explicit hypotheses, prior results attributed to other papers and informal algorithmic motivation are outside the result list. There is no assumption of a cited graph theorem. Incorrect informal steps are identified in the correction notes. Some arguments use equivalent or stronger estimates.

## Reproduce

The PDF must have SHA-256 `2e86a5665a8cf48dbabda05bb0997d96d4f9d2fba6474dab5eee804b76fcd632`. Use the v4 URL above. The repository pins Lean 4.34.0 and mathlib `5ed2965256430c3649e86755f9576b54eca72435`. Use compiled dependencies at these pins, Python 3, Bash, GNU coreutils and Poppler. From the repository root with the locked dependency cache available, run

```bash
paper='Are there graphs whose shortest path structure requires large edge weights'
lake env bash "$paper/replay.sh" /absolute/path/2308.13054v4.pdf
```

When using the pinned binaries directly with absolute paths to the compiled packages in LEAN_PATH, omit the two words `lake env`. The dedicated command runs in a fresh temporary directory. Use `replay.sh` for the complete audit. The inner `check.sh` covers only the original modules. The paper-only change does not extend root Lake targets or repository CI.

The driver verifies source hashes, regenerates and compares registers, compiles with warnings as errors, checks theorem types and collects transitive axiom dependencies by module, including private and generated declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Leanchecker replays every mathematical module against its imports. This uses Lean's kernel. The deterministic executable checks are supporting tests and supply no proof premises.
