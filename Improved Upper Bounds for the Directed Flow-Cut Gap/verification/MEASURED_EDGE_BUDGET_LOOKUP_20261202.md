# Charged queries for precomputed edge budget cutovers

`MeasuredEdgeBudgetLookup.pack` stores the thresholds from the
[exact budget profile](EXACT_RATIONAL_BUDGET_PROFILE_20261202.md). Each record
is unreachable, always admitted, or a nonnegative rational threshold with an
endpoint flag. A negative threshold is always admitted for the supported
nonnegative inputs. A finite record uses one charged binary rational
comparison. It tests the comparison in the forward direction for a closed
endpoint and negates the reverse comparison for an open endpoint.

`MeasuredEdgeBudgetLookup.lookup_value` agrees with the existing exact profile
query for every supplied table. `MeasuredEdgeBudgetLookup.lookup_exact` returns
`ExactFlowCutGap.efg n W` for every nonnegative rational `W` after the profile
for `n` is built and packed.

`MeasuredEdgeBudgetLookup.lookup_paid` bounds the recorded query work for `m`
records by `1 + m * (8192 * (b + 3)^2 + 3)` when the numerator and denominator
of the input and of each finite record are at most `2^b`. The universal
profile has `m = n - 1` in natural numbers. This ledger includes the charged
comparisons and the fixed per-record fees. Building and packing the table, a
bound on the widths of all generated thresholds in terms of `n`, and the
addressed-machine cost of the surrounding query are separate obligations.

`MeasuredEdgeBudgetLookupSmoke.lean` checks a supplied table with both
endpoint conventions and an unreachable record. It checks the returned
factors and their recorded charges at three budgets.
