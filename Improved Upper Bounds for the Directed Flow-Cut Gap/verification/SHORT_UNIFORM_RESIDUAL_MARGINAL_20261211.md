# Certified original-demand residual horizon

`ShortUniformResidualMarginal` includes the payable arcs in every cut
and projects the exact marginal law onto constrained arcs on original demand
paths avoiding those paid arcs. The uniform length is at most one more than
the number of such coordinates, with every output an original demand cut.
The factor stays at twice the universal factor for the original total
weight. The residual coordinate set is empty exactly when the paid arcs
alone form an original demand cut.

`RationalCertifiedResidualUniform.residualBound` uses the lower factor
certificate to choose a payable subset. It computes original demands with
the original weights, then uses shared reachability after removing the
certified paid arcs. This walk corridor overapproximates the required
simple-path coordinates. An empty bound gives one certified paid cut, even
when an unpaid arc exists elsewhere in the graph. Otherwise the finite
rational search minimizes its original objective within the computed bound.
Its bound on slots never exceeds the earlier certificate's constrained-arc
count plus one.

The native fixture checks a single paid arc that cuts both reachable
original demands while excluding an irrelevant unpaid arc. It also checks
a surviving three-arc corridor with an optimum ratio of one. This checkpoint
allows exhaustive general family search. It supplies no uniform
vertex-near-linear bound over all dense graphs or complete machine bit time.
