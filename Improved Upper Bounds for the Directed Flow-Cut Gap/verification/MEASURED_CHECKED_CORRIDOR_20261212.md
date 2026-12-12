# Charging reached corridor proposals

`MeasuredCheckedCorridor.run` receives the original typed graph, positive
parameters for the correctness theorem, and a proposal routine. A proposal
contains at most n² ordered edge pairs and a reported fee. Duplicate pairs
are allowed and denote one selected arc.

The run prepares the threshold demands of the reweighted corridor once.
Each reached proposal builds an addressed mask, tests every selected arc
against the graph, checks the demands by packed residual reachability and
compares the price with the exact scaled sum. Two binary sum-of-products
scans implement the rational comparison. A refusal stops that trial and
keeps the proposal fee and the cost of checking it.

`run_eq` identifies the returned family and fee with the checked reference
using these fees, plus the single preparation charge and entry overhead.
`run_sound` proves the positive length, horizon, original demand coverage
and marginal at most 40 a w(e) on return for 0 < a ≤ n and positive m.
The proof needs no comparison between a and efg.

`run_paid` bounds the recorded total for either outcome. Original field
lengths bound the stored reweighted fractions. For a query exponent B,
each canonical numerator and denominator is at most 2^B, allowing B+1
literal bits. The supplied routine must respect its fee cap for vectors
in the proved range. The budget depends on the numeric round count.

This model covers the specified validation operations and reported fees.
It leaves corridor construction, reweighting, proposal production beyond
the reported fee, price updates and penalties, conversions between lists
and finite sets, and final family output outside a complete machine bound.
It gives no general guarantee that a proposed cut will pass.
