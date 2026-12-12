# Clipped corridor rounding with a supplied priced-cut oracle

The existing cut-list theorem can use any supplied rational
priced-cut oracle that satisfies the cut and price conditions
on the reweighted corridor. Under the clipped guard and the
certified upper factor bound, each returned cut hits the
original demands. The cut-list horizon and original-weight
marginal bounds hold for the supplied oracle's selections.

The fee-tracking variant retains the same list and pays the
fees reported by the supplied oracle. A uniform cap per
query bounds the total oracle fees by the cap times the
list length. The native paid-arc fixture exercises this
identity with an empty residual oracle and fee three.

The oracle contract and any uniform query cost bound are
hypotheses. The fee result covers the oracle calls. Full
bit costs of price maintenance, graph work and cut output,
and efficient construction of the oracle, remain separate.
