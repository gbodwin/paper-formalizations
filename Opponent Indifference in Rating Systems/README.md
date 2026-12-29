# Opponent Indifference in Rating Systems

Greg Bodwin and Forest Zhang, *Opponent Indifference in Rating Systems: A Theoretical Case for Sonas*. The source is [arXiv:2209.03950v3, 16 July 2024](https://arxiv.org/abs/2209.03950v3). Page numbers refer to the [versioned PDF](https://arxiv.org/pdf/2209.03950v3) with the cover counted as zero.

The [statement crosswalk](CROSSWALK.md) maps assumptions, all 17 definitions, 17 lemmas, eight theorems, two corollaries, supporting arguments and examples. [Declaration locations](DECLARATIONS.md) link to the Lean source. Historical and empirical assertions, cited results and the three open questions are distinguished from the paper’s own mathematical claims.

## Results

- [Theorems 1 and 4](OpponentIndifference/Global.lean) rule out full scale under global opponent indifference. The [finite bound](OpponentIndifference/Consequences.lean) counts ratings. With step probability at least 3/4 there can be at most three ratings, hence two steps.
- [Theorems 2 and 7](OpponentIndifference/Characterization.lean) characterize ordinary P-indifference for nontrivial systems. [Theorem 8](OpponentIndifference/Strong.lean) gives the linear-bisector criterion for the strong property.
- [Theorem 3, Corollary 2 and Lemma 14](OpponentIndifference/Paper.lean) require corrections. For 0 < P ≤ 1/2, strong P-indifference holds exactly when the curve is constant 1/2, or K is constant on close pairs and a positive slope a gives the linear formula through distance P/a. The [fixed-radius converse](OpponentIndifference/Sonas.lean) requires the endpoint match σ(s,0) − 1/2 = as. [Counterexamples](OpponentIndifference/Counterexamples.lean) separate the obstructions.
- [Elo](OpponentIndifference/Elo.lean) checks the midpoint calculation under fixed stakes and gives a variable-stake counterexample. [Model](OpponentIndifference/Model.lean) and [Intervals](OpponentIndifference/Intervals.lean) check the remaining algebra and local arguments.

## Correction to the example on printed p. 6

Assume opponent indifference on a realized interval of real ratings I. Suppose σ(t+400,t) = 3/4 whenever both ratings are in I. Every pair in I differs by **strictly less than 1,200 points**. If the bisector is affine throughout I, the gap is **at most 800**, with equality possible. Imposing this calibration on the entire line contradicts global opponent indifference. This corrects the example following Theorem 1. Theorem 4 is unchanged.

[Approved.lean](corrections/Approved.lean) proves both bounds and the equality case. Clamp β(t) = t/1600 to [−1/4,1/4], take σ(x,y) = 1/2 + β(x) − β(y) and α(x,y) = 1 − σ(x,y). On [−400,400] the endpoints attain 800, and even −350 and 350 refute the printed bound of 600. [Spread.lean](corrections/Spread.lean) proves sharpness without affinity and handles open endpoints. The distinct 200-point convention on p. 1 would give a limit of 600. The correction retains 400.

## Check locally

This paper has a self-contained Lake configuration. Run the following from its directory using Lean 4.34.0, Python 3, Git and Bash. Use a clean extraction for a clean replay. The included lake-manifest.json pins the dependencies.

```sh
lake exe cache get Mathlib.Topology.UnitInterval Mathlib.Topology.Order.IntermediateValue Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Tactic.LinearCombination Mathlib.Analysis.SpecialFunctions.Exp Mathlib.Analysis.Calculus.Deriv.Basic
bash verify.sh
```

The library index loads 16 proof modules. Its [audit](Audit.lean) scans all 17 modules including the index. The verification script then builds and audits each correction separately in a fresh output directory. All three checks use warnings as errors, autoImplicit disabled, module replay, trust-zero import and fresh Lean kernel replay including imported dependencies. Allowed axioms are propext, Classical.choice and Quot.sound. The [verification record](VERIFICATION.md) identifies the reviewed sources, historical evidence and scope of the independent mathematical review.
