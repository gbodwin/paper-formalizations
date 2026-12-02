# Original-factor quotas after paying for heavy arcs

Pay for each actual original arc of weight at least 1/8. When the
remaining actual weight and mandatory count satisfy the normalized
surplus guard, apply the direct quota sampler to the residual graph.
Every original threshold path either uses a paid arc or remains a
threshold path after the deletion. Add the paid arcs to each of the
residual cuts.

The residual exact factor is bounded by the original factor by
monotonicity in the actual budget. The residual guard implies at least
four vertices and residual weight above one, so the original factor
is at least two. This pays for the deterministic heavy arcs within
the same original marginal bound of four times the factor times the
original weight. The family still has at most twice the vertex count
in cuts and keeps the literal bounded-rejection law and unread suffix
with sufficient tape.

The executable fixture starts with a graph of eleven vertices and 76
positive arcs, total weight 237/16, and an original threshold demand
from 0 to 10. It pays for 55 actual arcs, leaving budget 17/16. The
twenty returned cuts contain the paid arcs and hit the original
threshold demand. The draw uses five bits and preserves the supplied
four-bit suffix. The uniform near-linear bound for all dense graphs
at the original factor remains open.
