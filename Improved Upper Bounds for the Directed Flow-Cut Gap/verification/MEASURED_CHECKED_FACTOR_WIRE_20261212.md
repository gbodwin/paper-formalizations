# A total scan from a graph frame and a multiplier

`MeasuredCheckedFactorWire.run` takes a literal graph frame, binary
multiplier m, and a proposal routine. It accepts no factor input. It
returns a typed vertex count, parameter and list of cuts on success.
Malformed graphs and zero multipliers are rejected. An empty graph
dimension has no positive parameter to try.

## Guarantee for every proposal routine

For a parsed graph on n > 0 vertices and m > 0, `run_total` proves
that the search returns by parameter max(1, ceil((n−1)/5)). Once
5a ≥ n−1, the routine switches to a deterministic cut of the reweighted
corridor. It selects actual arcs of reweighted length at least 1/(5a).
A simple path has at most n−1 arcs, so every threshold demand is met.
The selected arcs individually satisfy the trial price inequality.

For any successful return, `run_sound` proves the selected a is positive
and at most n. Earlier trials all failed. Every returned cut meets
the original demands. Its list has positive length at most
2 n m · size(ceil(N (2 W + N))) + 1 for N = n² m and original total W.
Each edge e has uniform deletion probability at most 40 a w(e).

## Additional assumptions for the original factor

Suppose n ≥ 2, m > 0 and W ≥ 1. Write f = efg(n,W). If the clipped
guard holds at f and m and the supplied routine satisfies `Correct`,
then `run_original` proves success by a ≤ f, and hence the bound
40 f w(e). The guard and f appear only in this theorem. The exhaustive
minimum-price routine satisfies the contract, with exponential worst-case
work. Arbitrary suggestions need only be well typed for the first guarantee.

## Cost and tests

`run_paid` bounds the parser, measured validation and reported proposal
charges summed over the possible trials. The ordinary fee hypothesis is
restricted to earlier trials with 5a < n−1 and to the bounded query
vectors. The threshold branch records n² coordinate inspections. The
multiplier enters the round budget by numeric value. Trial control, graph
and rational preparation, internal proposal work, cost updates, host
conversions, and output still require a complete bit-time analysis.

The seven-vertex regression forces a refused first trial, then checks
the 33 cuts at parameter two. A separate test isolates arc incidence
by giving an invalid proposal that passes both separation and price.
It also checks that a repeated arc is charged once in the price.
