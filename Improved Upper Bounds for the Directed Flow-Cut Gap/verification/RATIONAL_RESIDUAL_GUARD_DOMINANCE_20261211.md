# Positive residual arc bound for the original-factor family

Every positive modified arc left after removing the heavy arcs contributes
less than the reciprocal of the certified positive lower factor. Therefore
the residual mass times the lower factor is at most the number of such
arcs. When that count is at most the original mass times the lower factor,
the existing residual guard accepts. The resulting family obeys the
vertex-count horizon at the original factor.

A loopless positive residual support has at most n(n−1) arcs. Thus it
passes the residual guard whenever the large-budget guard accepts.
Large-budget acceptance after residual refusal certifies that a positive
diagonal arc survives the heavy-arc removal. Zero or already paid
diagonal arcs do not affect this implication.

Two native fixtures check the overlapping loopless case and a looped
case in which the residual guard refuses. A residual whose positive
support exceeds the count bound still needs a separate certificate.
