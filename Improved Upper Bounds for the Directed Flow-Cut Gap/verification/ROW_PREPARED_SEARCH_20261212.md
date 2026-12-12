# Preparing the graph in the actual sampler

Each reached trial constructs the light adjacency, the original threshold
demand flags from stored distances, the addressed Boolean reflexive
closure by rows and the two Boolean products that select the corridor.
The price search, shortcut, validation and horizon now share that result.

`RowPreparedScan.scan_add` proves an exact additive identity for any
first-success scan with the same optional outcome in every trial.
`RowPreparedDraw.draw_charge` specializes it to the [pruned
solver](POSITIVE_PRICE_PRUNING_20261212.md). The added charge is the
sum of row preparation fees plus two units per trial, through and
including the first success. Malformed or inactive frames add zero.
`RowPreparedDraw.draw_eq` preserves the entire optional output including
the mask and unused tape. The unconditional marginal and original
threshold-demand cut properties follow on parsed inputs.

The overhead is bounded by a fixed polynomial in the source length.
The earlier bound depending on positive light arcs still applies with
this extra polynomial. The search itself may be exponential. This
does not yet charge every host operation, preparation of processed
weights or the calculation of the factor-sensitive horizon.

The two-vertex native fixture compares the complete output and added
charge with exactly one prepared trial. The seven-vertex fixture
takes the lower branch with an empty residual and verifies the six
paid arcs and exact five-bit offset. Separate checks cover malformed
and inactive inputs and an insufficient tape.
