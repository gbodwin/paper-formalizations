# Compute the quadratic test on a rational walk corridor

The checker removes the paid arcs using exact rational comparisons.
It computes the original threshold demand list and keeps a conservative
walk corridor in the residual. The corridor contains every arc of every
remaining simple path between the endpoints of an original demand.

On this corridor the checker computes the rational reweighting from
the original factor and positive horizon multiplier. It accepts when
the reweighted total already fits the original budget or satisfies the
quadratic test. Lean transfers the accepted comparison and path coverage
to the original-budget uniform family. For at least two vertices and
budget at least one, the soundness theorem assumes the supplied factor
is exact at the original budget. It retains the marginal bound 40*a*w
and the stated original-budget horizon.

The guard is executable. Efficient exact-factor generation, executable
cut-family construction along this route, and a complete bit-time
bound remain separate obligations.
