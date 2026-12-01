# Measured common-arc quotas on original graph bits

`MeasuredCommonArcs.scanMask_spec` identifies exactly those positive original
arcs whose singleton length marker preserves every original threshold demand.
The scan stores one decision per ordered pair in a boolean matrix. Zero
actual weight skips the threshold comparison, including when the input stores
a positive length at a nonarc. The work bound accounts for each reached
comparison, the zero tests, and the matrix layout.

`MeasuredCommonQuotaPreparation.prepare_spec` checks the number of vertices
and the original total weight. The next guard requires at least half a unit
of weight on the selected arcs. On that branch, binary division gives the same
decoded weights as the rational normalization. The unit-budget construction
returns the exact ordered quota list. `prepare_sound` proves every returned
cut valid at the original weights. The list has at most twice the vertex
count. Its uniform deletion marginal for an arc is at most four times the
original exact edge factor times that arc's original weight.

`MeasuredCommonQuotaWire.draw_spec` starts at the literal graph parser, which
requires an empty explicit-demand field. Its recorded-work bound applies on
every source and tape and uses the decoded dimension, source length and
numerical trial count. The full optional output agrees with selecting the
rational quota list and running the existing bounded sampler. A missing
random bit retains the work already recorded. A completed draw has the exact
unread suffix. With the stated finite fair tape, `draw_law` identifies the
rejection probability and bounds deletion marginals at the original factor.

The executable check exercises the twelve ordered cuts at original weight
`17/10`, a field on a nonarc, an interrupted draw, a completed draw and both
weight guards. These theorems cover the recorded costs of the guarded
construction. Complete addressed-machine bit time, efficient general
factor evaluation and priced cut search, and original-factor uniform families
with a vertex-near-linear size for unrestricted dense graphs remain open.
