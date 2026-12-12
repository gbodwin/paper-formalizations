# Clipped corridor rounding at a supplied upper factor

Let the original graph have dimension n and total weight W, and
let a be the supplied integer factor. Lean proves the existing
clipped rounding guarantee on acceptance when efg(n, W) ≤ a ≤ n.
The existing exact-factor theorem follows by specializing a to
efg(n, W).

The clipped thinning lemma uses a to set its deletion shares.
The surviving graph uses the rounding guarantee at the original
budget W. The proof lifts the resulting price bound to 5a in
the corridor. The existing cut-list constructor restores the paid
arcs and retains the horizon bound at the supplied multiplier.
Every returned cut hits the original demands, and the marginal
is at most 40a times the original weight.

The literal theorem starts from the row-addressed guard accepting
the input. It derives the original-weight and scalar conditions
from the accepted frame and assumes the stated certified upper
bound. It proves the result of the same existing cut-list
constructor. The charged guard budget covers the decision.
Producing an upper bound or calculating the least factor and
synthesizing the list have separate efficiency obligations.
