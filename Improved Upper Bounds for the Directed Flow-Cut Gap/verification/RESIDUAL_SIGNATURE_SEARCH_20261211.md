# Residual marginal-count search

The dynamic program retains one ordered family per reachable vector of
marginal counts. Extending two families with the same counts by the same
cut preserves equality of their counts. Lean proves each stored state is
a valid family from the inventory and every eligible family has a state
with the same counts. Equal counts at a fixed length give equal original
rational objective values. The new `cutsByCounts` entry aligns the resulting
families componentwise, preserving the original demands and marginal bound.
The prior exhaustive `cuts` entry and its output order remain available.

For `k` local coordinates, after `T` rounds there are at most `(T+1)^k`
retained states. With `m` candidate cuts the total number of extensions
formed before deduplication is at most `T * m * T^k`. The bound counts
states and extensions. It does not charge every comparison or complete
addressed-machine bit time.

The native example finds 105 states in place of 2,401 ordered four-slot
families and keeps the exact ratio `3/2`. A zero-coordinate example
returns the certified paid cut as before.
