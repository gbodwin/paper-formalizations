# Widths of the generated rational budget records

Let `m = n²` and `d = n² + n³`. For every finite threshold in the exact
budget profile for dimension `n`, Lean bounds the absolute reduced numerator
and the positive denominator by `2^b`, where

```text
b = d + d² + d(2 + m + (d+2)(n + m + m²))
```

`RationalFacetCandidates.boundedCandidates_minimize_with_tight` identifies
tight rows that uniquely determine an extreme minimizer. After clearing
denominators the rows give a nonsingular integer system.
`IntegralSystemWidths.objective_width` uses Cramer's rule and the determinant
sum to bound reduced integral-objective values.

The normalized price region has integer row entries of magnitude at most one.
Every counterexample has a candidate price with reduced fields at most
`max(1,m) · m!`. `RationalEdgeBudgetThreshold.boundedEntries_counterprice`
proves that the bounded price list detects exactly the same violations for
all nonnegative real budgets. The constrained mass optimum has integral
coefficients and bounded rational rows. The width theorem applies after
projection onto the active edge and potential coordinates.

`UniversalEdgeBudgetProfile.dimensionEntry_width` transfers this bound to the
existing profile. Agreement on all nonnegative rational budgets determines
both the threshold and its endpoint flag. This leaves the original profile
computation in place.

`MeasuredEdgeBudgetLookup.lookup_profile_paid` bounds the recorded query for
a packed canonical profile by `1 + (n-1) · (8192 · (w+3)^2 + 3)`, where `w` is
the larger of `b` and a width bound for the input rational code. General
preprocessing time and the surrounding addressed-machine cost remain open.

`BudgetProfileWidthsSmoke.lean` exercises the bounded price search on an
actual one-arc graph. It checks the included threshold at one and both
fields against the proved bound.
