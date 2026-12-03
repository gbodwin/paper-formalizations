
The factor-tuned entry uses one exact threshold profile for the original and
transformed totals. It selects precision equal to the original factor times the
caller-supplied multiplier, then uses the larger of the two factors in the
rational recurrence. When the transformed factor is at most twice the original
factor, the proved horizon bound scales with the vertex count times the
multiplier and a logarithmic term. The uniform and finite fair-tape edge
marginals are bounded by sixteen times the original factor and original arc
weight. The empty cut suffices below unit original total, where the profile is
unused. With at least two vertices and positive multiplier, if the exact profile
declines to prepare a family for a decoded graph, its original total lies in a
threshold window of precision `2^(level-1) * multiplier`. The sampler can
prepare a family inside a window. Bounded draw rejection and tape exhaustion
are separate from family preparation.

The charged binary arithmetic certificate covers the exact transformed total.
The separate literal draw certificate establishes successful cut validity,
bounded rejection, and the exact unread suffix. The profile generator and
priced-cut oracle still use exhaustive general algorithms.

For arbitrary real edge weights, the same factor-dependent learning rate
gives a uniform family of length at most the ceiling of
`2 n m log(n² m (2W + n² m))` plus one, where `m` is the positive multiplier.
Every member is a cut of the original graph for the original distance-one
demands. Each original arc has marginal at most sixteen times its original
weight times `efg(n,W)`. This holds when the actual transformed factor is at
most twice the original factor, and therefore outside the narrower critical
windows. The exact width of a closed window of precision `k` is its upper
endpoint divided by `k+1`. Neither the width identity nor membership in a
window decides whether a particular instance can use the shorter horizon.
