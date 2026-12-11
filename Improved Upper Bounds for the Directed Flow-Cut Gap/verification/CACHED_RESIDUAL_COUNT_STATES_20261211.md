# Cached binary counts in residual inventory search

Each retained state stores its family and canonical binary marginal
counts. Extending it by one candidate updates those stored words.
Lean proves these words are exactly what a recount of the extended
family would produce. The retention order and rational optimizer
result are equal to the measured recounting entry on every input.
This includes the original-demand alignment and its factor-two marginals.

For `T` rounds, `k` coordinates, `m` candidates, `M = m*T^k` and
`B = Nat.size T`, the component key fee is at most

```
T * M * (M * (k * (16 * (B+1)) + 1) + 1 + k * (32 * (B+2) + 1))
```

The last term charges incremental word updates and branch visits once
per generated family extension and coordinate. The quadratic scan term covers reached
key comparisons. Membership computations, family enumeration, scoring,
alignment and full addressed-machine execution need separate bounds.

The native chain retains the same ordered original-demand cuts with
exact ratio `3/2` and records 1,829,037 key units, compared with
1,897,350 for recounting. The certified paid singleton stays at three.
