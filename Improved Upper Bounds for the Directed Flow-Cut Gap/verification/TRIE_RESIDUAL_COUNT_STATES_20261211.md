# Binary trie for cached residual count states

Each round visits the candidate extensions in the same retention order.
It inserts the prefix-free encoding of their canonical binary keys in a
binary trie. Lean proves equality of the complete retained lists, including
their order. The typed rational constructor therefore returns the same
ordered original-demand cuts and preserves the original factor-two
marginal guarantee.

For `T` rounds, `k` coordinates, `m` valid cuts, `M = m*T^k` and
`B = Nat.size T`, the per-component recorded key-work bound becomes

```
T * M * (3 * k * (2 * B + 1) + 2 + k * (32 * (B + 2) + 1))
```

The ledger pays for the recorded wire visits, one bounded trie path
per extension and the incremental key updates, given Boolean
memberships. It does not cover inventory construction, membership
evaluation, scoring, alignment or whole addressed-machine execution.
The state space may still be exponential in the coordinate count.

For the chain, the trie emits the exact same four ordered cuts at ratio
`3/2` and changes recorded key work from 1,829,037 to 62,048 units.
The certified singleton also agrees, with six units in the trie model.
