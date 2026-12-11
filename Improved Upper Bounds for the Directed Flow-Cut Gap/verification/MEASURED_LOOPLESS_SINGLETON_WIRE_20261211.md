# Original-order bit mask for the off-diagonal singleton

The literal program parses the original graph, checks the stored
off-diagonal residual and writes the certified flags in original
row-major order. Reading a produced mask recovers the exact cut.
The cut satisfies the original demands and the factor-two indicator
bound at the original universal factor. Every bit of the tape remains
unread because the accepted cut is deterministic.

Lean bounds the combined recorded parser, certificate, flattening and
writer costs by the source length alone. The bound covers decoded
refusal and malformed input. The native fixture checks all nine
original-order bits, whole-tape preservation and 1,893,536 total units.
Malformed input incurs only its 23 parser units.

The bound concerns the recorded work of this certified route. The
physical addressed-machine runtime of the general fallback and the
unrestricted dense original-factor family remain open.
