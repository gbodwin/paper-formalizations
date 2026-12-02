# A checked original-input sampler for stable bands

The finite catalogue lists every exceptional nonnegative dyadic band.
Above the saturation cutoff at `log₂(n(n−1)) + 1`, the endpoint factors
are equal. For `n ≥ 2` the catalogue has at most `2⌊log₂(n−1)⌋` entries.
Every positive-vertex input below unit weight or outside the catalogue
has a vertex-near-linear uniform family at the original factor up to a
constant.

The original rational wire checks the graph frame and computes its
original total. It admits a positive vertex count and weight at least
one when the band is stable. Below saturation this check uses two exact
factor evaluations. At or above saturation the comparison needs no
factor query. The sampler then uses the existing rational short family.
Lean proves cut validity, the failure probability and edge marginals
under the prescribed fair tape, and the literal consumed prefix and
unread suffix under the tape-length condition. Malformed or unqualified
inputs return before the draw.

The [fixture](RationalStableDyadicWireSmoke.lean) exercises a one-arc
encoded input, two refusals and the saturation check. The underlying
exact factor and weighted cut computations remain exhaustive. The
exceptional dense case and the complete bit-time proof remain open.
