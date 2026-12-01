# Measured preparation from original near-unit graph bits

The near-unit sampler requires a positive vertex count and original total
weight `W` with `1 ≤ W` and `n * (W - 1) ≤ 1 / 2`. Its literal frame stores
original rational lengths and leaves the explicit-demand field empty.

`MeasuredNearUnitEdgePreparation.check_value` proves that two binary rational
comparisons test exactly the weight guard. `doubled_value` reconstructs the
earlier raw matrix that keeps and doubles only arcs whose original weight
exceeds the surplus above one. The charged empty-cut check gives the earlier
empty result. Otherwise the binary quota scan returns the same ordered list of
at most `4 * n + 2` cuts. The mass and empty-cut helpers also supply the existing
weight-one preparation.

`MeasuredRescaleWire.unpackPaid` reads the graph once. The source establishes
its dimension and the stored widths of the fields. On every source and literal
tape, `MeasuredNearUnitTotalWire.draw_spec` preserves the earlier complete
optional result. It bounds the recorded parser, preparation and attempted draw
work in the decoded dimension, source length and numerical trial count. This
includes tape exhaustion, malformed and explicit-demand frames, and rejection
outside the near-unit budget. A completed draw retains its exact unread suffix.

The fixtures exercise the upper endpoint at `W = 9 / 8` on four vertices, a
weight one numerator unit above it, padded fields, and the dense empty-cut
case. The original frame fixtures also check a short draw and a complete draw,
plus the off-budget and malformed prefixes. The budget is for the defined
arithmetic, list and layout ledger. Complete addressed machine bit time and
efficient general edge-factor evaluation remain open.
