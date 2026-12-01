# Uniform edge families in dyadic weight bands

Let `W` be the original total weight and let `W` belong to the band
`[2ⁱ, 2ⁱ⁺¹]`. If the exact factor at `2ⁱ⁺²` is at most twice the exact
factor at `2ⁱ`, monotonicity bounds the factor at `2W` by twice the
factor at `W`. The doubled-weight family then gives the original
vertex-count horizon and marginal at most `16 · efg(n,W) · w(e)`.
Every member cuts all original threshold demands.

For `n ≥ 2`, the factor is positive at weight one, is monotone in
weight, and never exceeds `n − 1`. The proof counts the bands where
the comparison fails in each parity. Each failure more than doubles
the factor between consecutive endpoints of that parity. Combining
the parities gives at most `2 ⌊log₂(n−1)⌋` failures in every finite
prefix of the dyadic bands.

The unrestricted dense case in the exceptional bands and efficient
general exact-factor computation remain open. This result is an
existence proof for a uniform family.
