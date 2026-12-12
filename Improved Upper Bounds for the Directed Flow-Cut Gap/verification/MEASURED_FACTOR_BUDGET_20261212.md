# Polynomial bound for the charges of the checked parameter scan

The uniform polynomial in `MeasuredFactorBudget.budget_bound` bounds
the scan's recorded allowance by P(x) whenever x bounds the original
graph frame length, the numeric value of the multiplier, and the
per-call fee cap. This also applies when parsing fails. The cap need
only hold on the price vectors specified in `MeasuredCheckedFactorWire.run_paid`
when composing that result with this bound.

For an oracle with a global fee cap, `run_polynomial` gives the direct
execution bound P(frame length + multiplier value + cap). With the
zero-fee empty proposal and multiplier one, `unit_polynomial` gives
P(frame length + 1). The threshold fallback still guarantees a family for
every parsed positive dimension. The empty proposal carries no general
original-factor guarantee.

The proof bounds the original rational mass on each trial's corridor,
the magnitude ceiling, the number of iterations and the widths of the
prices reaching the validator. The sum over at most n trials includes
the parser, demand preparation, arc checks, residual reachability,
binary price validation and the reported proposal fees. These are
charges in the existing model. Complete addressed-machine bit time
still requires the operations listed in the
[scan description](MEASURED_CHECKED_FACTOR_WIRE_20261212.md).
The multiplier may be exponentially larger than its binary encoding.
