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
retained states. Each executable round computes its preceding state list
once before expanding it across the candidate cuts. With `m` candidate
cuts, Lean bounds the sum of the lengths of the round extension lists
before deduplication by `T * m * T^k`. The bound covers those list entries.
Comparison, list traversal, allocation and complete addressed-machine
bit time require separate accounting.

The native example finds 105 states in place of 2,401 ordered four-slot
families and keeps the exact ratio `3/2`. A zero-coordinate example
returns the certified paid cut as before.
