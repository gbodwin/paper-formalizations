# Measured labeled surplus draws and heavy bridges

The metered typed entry prepares each label that occurs on a vertex exactly
once. An unused label has zero actual weight and contributes only empty cuts.
Lean proves that skipping unused labels preserves the check and the selected
cut. At most `n` local lists are prepared, even when the number of possible
labels is larger than `n`.

`MeteredLabelledDraw.draw_spec` gives the same full optional output, sampler
fee, consumed prefix and unread tape for a typed adjacency matrix, rational
weight matrix and supplied vertex labels under the stated stored-width
hypothesis. Its random input is a literal bit tape. The work bound covers reached adjacency and
label checks, the below-unit and refined surplus row preparation, the binary
bounded draw, and a bit-addressed modular lookup in every selected row. The
bound includes stated allowances for typed layout, label deduplication and
finite unions. It does not establish the full addressed-machine bit time of
those host operations.

A separate `LabelledHeavyResidual.build_spec` begins with at least two
vertices and original actual weight at least one. It pays for every actual
arc of weight at least `1/8`, then assumes the label check succeeds on the
residual graph. A path either hits a paid arc or survives in the residual
threshold instance. Lean proves that the original demands are cut, with
`2n` uniform slots and an arc marginal of at most `8 * efg(n,W) * w(e)` at
the original total `W`.

The metered fixture uses two of a million possible labels, exercises the three
refusal and exhaustion cases, and checks the below-unit empty cut. A separate
22-vertex fixture pays 111 arcs including a bridge that crosses labels. It
selects a cut hitting both residual chains with six consumed bits and preserves
the original unread suffix. The scope assumes supplied labels and guards on
their blocks. Efficient general exact-factor computation and an original-factor
vertex-near-linear family for unrestricted dense graphs remain open.
