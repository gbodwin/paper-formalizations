# Measured binary all-paid literal cut

`MeasuredCertifiedAllPaidCut.prepare` uses a binary lower certificate
for the original universal factor. It filters the off-diagonal adjacency
at the reciprocal of twice the certificate and checks that the sum of
unpaid weights is zero. A successful check yields exactly the set of
positive nonloop arcs, meets every original threshold demand, and certifies
that every returned arc can be taken with probability one at coefficient two.

`MeasuredCertifiedAllPaidWire.draw` measures parsing, the certificate,
mask construction, flattening and serialization of the returned cut. The
accepted frame contains the original row-major mask and the entire unread
tape. `draw_paid` bounds the recorded sum of work counters by a polynomial
in the source bit length, including refusal and parse failure. The guard
uses a sufficient certificate. It can refuse sources for which the separate
exact sampler succeeds. Full addressed-machine bit time remains open.

The native fixture checks a dense five-label graph with positive loops,
a decoded graph with a positive unpaid residual, and malformed input.
