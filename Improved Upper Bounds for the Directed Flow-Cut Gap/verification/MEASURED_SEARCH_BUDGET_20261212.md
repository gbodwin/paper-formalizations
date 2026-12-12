# Dependence on the largest reached search

For the [search-charged sampler](MEASURED_SEARCH_DRAW_20261212.md) let
L be the input frame length. Take h = 0 for malformed inputs, fewer
than two vertices or total weight below one. Otherwise take h to be
one plus the largest number of allowed corridor arcs among trials
through the first successful parameter. A trial that uses the direct
path-length shortcut contributes zero arcs to that maximum.

`MeasuredSearchSourceBudget.draw_bound` supplies two fixed natural
polynomials P and Q. The recorded fee of the actual draw, on every
frame and every tape, is at most

    P(L) + 2^h Q(L).

This uses a single plan per searched trial, the full adaptive round
allowance, polynomially bounded stored widths, the separate measured
price preparation, and a per-node bound for the masked tree.
`LiteralEdgeCells.unpack_bound` proves n² < L by reading the cost table,
which has a row even for a missing arc. Thus the automatic multiplier
on the active branch is at most 2L. Since h ≤ L, `draw_source` gives
the unconditional recorded bound P(L) + 2^L Q(L).

On a class where every reached search has at most k floor(log₂(L+1))
candidate arcs for a fixed k, `MeasuredLogSearch.draw_log` gives the
polynomial P(L) + 2(L+1)^k Q(L). No bound on a later, unreached trial
is required. The quantity h and the bounds are mathematical
descriptions. Computing h separately can repeat the construction.

This is a conditional polynomial for the recorded operations. It gives
no logarithmic corridor bound on unrestricted graphs. Structural
control, host arithmetic interfaces and complete addressed-machine time
remain separate. The proof adds no new sampler or executable fixture.
