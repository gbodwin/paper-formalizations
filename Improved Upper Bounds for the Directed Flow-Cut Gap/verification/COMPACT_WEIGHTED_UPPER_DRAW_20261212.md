# Draw from a compact rational upper-factor witness

Writing `M` for the number of actual arcs, `exists_sparse_certificate` gives an accepted certificate with at most `M+1` cuts. The dimension argument uses marginal coordinates only for actual arcs and lifts their cuts back to the original graph. Each positive checked probability is rational. Marginal caps use the original proposed factor.

The bounded sampler checks a supplied certificate before drawing. It scales the rational weights to integer ticket masses and keeps one record per cut. A bounded fair-bit rejection sampler draws a ticket and the weighted selector locates its cut. The event probability equals the corresponding rational witness mass times the probability that a ticket was accepted. A rejected tape has an explicit no-cut output. Every returned cut meets the original demands, and each unconditional successful edge marginal is at most the certificate cap.

When there are `s` supplied masses and each numerator and denominator is bounded by `2^B`, Lean bounds the random bits consumed in `T` attempts by `(sB+1)T`. This is a random-bit count on the supplied finite law. Efficient general certificate or least-factor generation, full addressed-machine bit time, and the unrestricted dense vertex-near-linear uniform horizon remain open.

The exact native path fixture enumerates the eight one-attempt tapes for the two-cut witness and checks two outputs of each cut and four failures. It also checks that an invalid proposed upper-factor witness produces no cut.
