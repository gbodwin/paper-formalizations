# Widths of the reached priced-cut queries

The canonical numerator and denominator of each maintained
price are bounded using its fixed update factor and the number
of reached rounds. The query bound includes the penalty prices
on zero-weight coordinates. It is expressed in the number of
coordinates, the stored reweighted field width, the binary
parameter widths and the number of rounds.

The checked corridor fee theorem now allows the supplied
oracle's per-query cap to apply only to vectors within this
proved width bound. It assumes the displayed bound on the
reweighted fields. The theorem covers every reached proposal,
including a refused proposal. It retains the same resulting
cuts and fees as the earlier checked implementation.

Concrete bit time for weight construction, cut and price
validation, price updates and output still requires separate
bounds in the addressed-machine model.
