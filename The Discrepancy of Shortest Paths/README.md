# The Discrepancy of Shortest Paths

Greg Bodwin, Chengyuan Deng, Jie Gao, Gary Hoppenworth, Jalaj Upadhyay and Chen Wang. [arXiv:2401.15781v4](https://arxiv.org/pdf/2401.15781v4), 17 August 2026.

The positive entry point is `DiscrepancyFinal.lean`. It imports the unchanged predecessor proofs and the reviewed supplements. `RawDiagnostic.lean` is a separate counterexample. The checked claims use the [corrected source register](CORRECTIONS.md). External inequalities remain explicit theorem parameters.

## Reading the proofs

* [Statement map](statements.csv) covers 53 entries. [Anchors](anchors.tsv) record page and line for all 54 numbered appearances in the pinned PDF extracted with pdftotext -layout. “Conditional” identifies mathematical consequences of explicit inputs. “Corrected” identifies scope or proof changes and may also require outside inputs.
* [Independent review](INDEPENDENT.md) identifies the follow-up checks for Tables 1–2, the rectangular trace estimate and the directed lower bound. [Source inventory](proofs.tsv) distinguishes proof files, import roots, audit drivers and the isolated diagnostic.
* [Sampling crosswalk](uses.tsv) enumerates 17 type-preserving replacements. Audit16 checks that only the sampling binder was removed. Use the names ending in `_grid`. The original parameterized lemmas remain available.
* In `Grid.Dyadic.Net`, `sample` constructs shifts and rises over any linearly ordered field, at every integer a ≥ 5 with k = 2^a. A bit-reversed period of length q = 2^(k−12−a) places a threshold in each dyadic window. This controls overlap without independence assumptions. `exact_induced` and `paper` give n = 2^b with b = 20+2k+2a, n b paths and their exact restrictions. `selected_rate` uses [45]. The basic and planar maximum-norm losses are √log and log² respectively. Lower graph families are at unbounded sizes. Finite estimates keep powers and logarithms as integer inequalities.
* The constructive upper bounds use `Search.graph_trials` in the arithmetic model. For the executable list trials `Search.Word.shared_runtime` assumes signed inputs with a positive common scale and charges shared operations once per trial. The claim covers mathematical word and probe costs. Compiler, allocation, input conversion and random-bit generation costs are outside that model.
* External inputs include the cited tails [3.10–11], Matoušek [50] on shatter growth, [51, Proposition 4.16] on partial coloring, Chazelle–Lvov [20] for the historical lemma, Larsen [45] for trace and spectral estimates with standard Gram facts, [52] for factorization, and the standard simple planar arc count m ≤ 6n. See the relevant theorem binders. The deterministic sampling theorem itself has no external sampling premise. Background literature, figures and open questions are outside the theorem inventory.

## Reproduce

This is an additive paper directory for `gbodwin/paper-formalizations` at `7bacf7871a0dddd88d72e1ab50a219967e9464f4`. It leaves root targets and existing CI scripts unchanged. In a checkout with its pinned Lake dependencies prepared, run from the repository root

```bash
lake env bash "The Discrepancy of Shortest Paths/verify.sh"
```

The standalone driver uses a fresh temporary object directory and checks the manifest before and after. It also accepts an absolute SHARED_LEAN_PACKAGES path to the same prepared dependencies with the pinned Lean binaries on PATH. It leaves the output directory for inspection. Checks use Lean 4.34.0, mathlib `5ed2965256430c3649e86755f9576b54eca72435`, one worker, autoImplicit=false, warnings as errors, recursive axiom review and leanchecker replay. The only permitted transitive axioms are propext, Classical.choice and Quot.sound. See [verification](VERIFICATION.md) for the actual staged run and checksums.
