# A light-tail criterion at the original edge factor

For a nonempty graph, write W for its original total edge weight and α for efg(n,W). Let k be at least n. For α positive, use the light cutoff d = 1/(4αk). Clamp weights to one and let Wc be their total. Let Δ be the sum over vertices of the heaviest outgoing light arc at each vertex. A simple path loses at most Δ when the light arcs are cleared.

`edge_uniform_of_light_budget_deficit_at_scale` takes the sufficient condition α(Wc − (1 − Δ)W) ≤ 1/4. If light arcs have sufficiently small total weight, the original rounding factor directly gives a cut avoiding them. Otherwise the removed mass covers the rescaling deficit. Rescaling stays within the original W and preserves every original threshold demand. Lean proves a uniform family of at most `smallMassHorizon n k W α` cuts, with each original arc's marginal at most 16α times its original weight. If α is zero, the empty cut suffices.

`edge_uniform_of_active_light_tails` derives that condition when the number of tails with a positive light arc, multiplied by Wc, is at most k. Taking k = n yields a vertex-near-linear family under that condition, including dense graphs that satisfy it. Both the general efficient exact-factor oracle and the unrestricted dense original-factor horizon remain open.
