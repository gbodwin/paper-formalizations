
The factor-tuned entry uses one exact threshold profile for the original and
transformed totals. It selects precision equal to the original factor times the
caller-supplied multiplier, then uses the larger of the two factors in the
rational recurrence. When the transformed factor is at most twice the original
factor, the proved horizon bound scales with the vertex count times the
multiplier and a logarithmic term. The uniform and finite fair-tape edge
marginals are bounded by sixteen times the original factor and original arc
weight. The empty cut suffices below unit original total, where the profile is
unused. With at least two vertices and positive multiplier, any refusal on a
decoded input lies in a threshold window of precision
`2^(level-1) * multiplier`.

The charged binary arithmetic certificate covers the exact transformed total.
The separate literal draw certificate establishes successful cut validity,
bounded rejection, and the exact unread suffix. The profile generator and
priced-cut oracle still use exhaustive general algorithms.
