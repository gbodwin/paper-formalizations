# Binary marginal-count work in residual inventory search

The measured optimizer computes canonical binary count vectors for the
families in each reached round. A charged comparison scans the retained
rows to decide whether another family has those counts. Equal count
vectors at a fixed length have equal rational scores. Each candidate
still has a representative, every representative uses eligible local cuts,
and the original-demand alignment preserves the factor-two marginal bound
at the original factor and weights.

For a component with `k` coordinates, `m` candidate cuts and `T` rounds,
Lean bounds the retained states by `(T+1)^k`. Write `M = m*T^k` and
`B = Nat.size T`. The binary key ledger per component is bounded by

```
T * M * (M * (k * (16 * (B+1)) + 1) + 1 + k * T * (32 * (B+2) + 1))
```

The fee covers binary increments, comparisons and their branch visits
given the Boolean cut memberships. Candidate generation, membership
evaluation, state construction, scoring, alignment, allocation and
complete addressed-machine bit time require separate bounds. The algorithm
is still exponential in the component coordinate count in general.

The native check confirms the original-demand four-cut output at exact
ratio `3/2` with 1,897,350 binary key units, a certified paid singleton at
three units, and equality or inequality for actual canonical binary
keys. The prior exhaustive and unmetered count-state entries remain
available.
