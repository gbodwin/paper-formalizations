# A bound from the input weights alone

Let S be the number of actual arcs whose original weights are strictly
between zero and 1/40. No test of the successful factor or the price
history enters this count. A graph can have all n² arcs and still
have S = 0.

For every parsed frame of length L and every tape,
`PrunedSourceBudget.draw_support` bounds the recorded fee of the
[pruned draw](POSITIVE_PRICE_PRUNING_20261212.md) by

    P(L) + 2^(S+1) Q(L)

for two fixed natural polynomials. At any positive trial parameter a,
an eligible arc survived deletion at 40 a w(e) ≥ 1 and is still
positive after clipping. Hence it was one of the S original arcs.
The proof pays for constructing the cutoff and zero mask and for
accessing the mask during candidate selection. The sharper bound
`draw_bound` uses the largest remaining candidate count through the
first successful trial, with an exponent of zero on inactive frames.
The unconditional bound `draw_source` uses exponent L.

If S ≤ k floor(log₂(L+1)) for fixed k, `draw_log` supplies the fixed
polynomial P(L) + 2(L+1)^k Q(L). No such restriction follows from
density or dimension alone. These bounds concern the recorded work,
with full structural and addressed bit time still separate. The
sampler and native fixtures are unchanged.
