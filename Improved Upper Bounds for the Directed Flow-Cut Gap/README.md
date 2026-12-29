# Improved Upper Bounds for the Directed Flow-Cut Gap

Independent Lean development for [arXiv 2604.03412v3](https://arxiv.org/pdf/2604.03412v3), Greg Bodwin and Luba Samborska. The paper-only package contains sources and pinned build metadata. Start with [the ledger of all 33 statements](LEDGER.md) for the precise scope, proof repairs and external inputs.

**Corrected Corollary 7.** In a normalized optimal sparse LP solution (w,d) choose τ > 0 with τ |D| ≥ 1/H_|P|, where D = {p ∈ P | dₚ ≥ τ}. The sparsest-cut gap is at most n^{o(1)} min(n^{1/3}, √W_D), where W_D is the sum of weights in a minimum-cost fractional multicut of D. The all-demand weight W_P retains its ordinary flow–cut meaning. [Harmonic.lean](Harmonic.lean) proves the harmonic threshold, scaling and rounding, including the actual number of separated demands and a uniform eventual estimate.

## Verification

From this directory with the pinned Lean toolchain, run the following commands.

```sh
lake exe cache get
bash scripts/verify.sh
```

The verification script checks the source manifest, builds the entire FlowCut import closure with strict options, audits recursive axiom dependencies and runs Lean's fresh kernel replay. The only allowed axioms are propext, Classical.choice and Quot.sound.

* `SparseCut` imports `Threshold` and `Accepted`. Read [PATHS.md](PATHS.md) for the two corrected witnesses and zero-mass accounting.
* `Outer.Final` covers computational bounds. See [EXECUTION.md](EXECUTION.md) for the algorithm and [RUNTIME.md](RUNTIME.md) for arithmetic reservations and the supplemental exact rational optimization theorem.
* `Source.Final`, `Source.Main` and `Source.Algorithm` give the exponent transfer, charging and finite-tape guarantee. `Repair.Phase` states the current-mass replacement for Lemma 15.
