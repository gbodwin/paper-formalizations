# Exact edge factors on four vertices

`ExactFlowCutGap.efg_four_le_two` proves the universal upper bound of two for every nonnegative real weight budget. `ExactFlowCutGap.efg_four_eq_two` combines it with the four-cycle lower bound at every budget strictly greater than one. The earlier boundary proofs give zero below one and one at one.

The upper bound selects every actual arc of weight at least one half and charges at most twice its fractional cost. Every remaining threshold-one demand path uses three light arcs and visits all four vertices. Along any such path, a light shortcut would give a walk of weight below one between the same endpoints. This forces the whole light path from its source. The four sources therefore contribute at most four residual path sets.

The proof groups the source constraints into two pairs. Within each pair, a minimum-cost integral hit of the nonempty path sets has cost at most the light fractional objective. The elementary proof splits that minimum cost into two nonnegative charges and bounds the charge at every shared or exclusive arc. Combining both hits with the heavy arcs gives the required cost bound and cuts all original threshold demands.

`RationalUniversalEdgeFactor.compute_compiler_eq` dispatches the four-vertex rational query to the closed formula. The fixture exercises both sides of one, equality at one, and a large budget. The general evaluator still uses exhaustive search outside the verified boundary cases.
