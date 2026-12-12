# Finding a family without supplying the universal factor

For a positive multiplier m and a graph on n vertices, the typed
`RationalCheckedFactorScan.run` tries the integers a from 1 through n.
At each trial it removes the arcs already affordable at 40a, builds the
corridor, and tests proposals at the reached prices on the reweighted
corridor. It stops at the first complete family. A rejected proposal ends
that trial and its reported fee stays in the sum. The trial loop calls
neither the clipped guard nor an algorithm for the universal factor.

## What successful validation proves

`RationalCheckedCorridorOracle.cuts_sound_of_success` needs only positive
n, a and m, the range a ≤ n and a successful return. Every returned cut
separates all original threshold demands. Each edge e occurs in at most
a 40a w(e) fraction of the list. The list has positive length at most

    2 n m · size(ceil(N (2 W + N))) + 1,    N = n² m,

where W is the original total arc weight and size is binary length.

The proof separates price control from demand validity. Assigning the
empty set to unaccepted queries gives the price bound for the counting
argument. Every cut in the actual returned list passed the demand check.
The literal entry `RationalCheckedCorridorOracleWire.run_sound_of_success`
still executes its guard. On success its only additional factor hypothesis
is that the supplied factor fits the parsed dimension.

## What guarantees a return

`run_complete` needs the price and demand checks to pass at one trial j
for every price. Then the selected parameter is at most j. With the
exhaustive minimum-price oracle and n positive, `exhaustive_total`
proves success by max(1, ceil((n−1)/5)) from the simple-path bound.
For n ≥ 2 and W ≥ 1, `exhaustive_original` proves success by
f = efg(n,W) if the clipped guard at f and m accepts. This gives the
original-factor marginal bound 40 f w(e) under that hypothesis.

The selected parameter is the first successful trial for the chosen
oracle. It need not be the exact universal factor. The general scan
can fail with untrusted proposals. The exhaustive implementation
counts one call per price and can take exponential time. The recorded
budget covers reported fees, including refusals. Full machine time and
an unrestricted near-linear horizon at the original factor remain open.
