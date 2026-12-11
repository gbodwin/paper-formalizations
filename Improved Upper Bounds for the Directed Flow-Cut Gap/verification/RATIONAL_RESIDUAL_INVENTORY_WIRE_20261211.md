# Residual inventory literal sampler

For a computed residual bound of size `r`, the search checks subsets of
those coordinates combined with the same certified paid arcs. Each
candidate is checked against the original threshold demands. Lean bounds
the number of candidate cuts by `2^r` and the number of ordered families
of length at most `r+1` by `(r+1) * (2^r)^(r+1)`.

The proof trims a comparison family without increasing marginals on
arcs outside the paid cut. Paid arcs can be taken with probability one.
Consequently, exact minimization over the restricted inventory retains
the factor-two marginal inequality at the original total weight and
universal factor. The previous exhaustive entry points are preserved.

The literal entry uses a deterministic cut when the coordinate set is
empty, even at zero trials. It otherwise uses the bounded binary
sampler. Lean proves original cut validity, the exact fair-tape failure
probability, the marginal bound, and the unread suffix under the tape
budget. The native fixture checks the singleton route, the exact 2,800
ordered-family inventory on three coordinates, a two-bit acceptance and
rejection, and malformed input.

The candidate count is exponential in the number of residual
coordinates. It leaves complete addressed-machine bit time and a
vertex-near-linear family for unrestricted dense graphs open.
