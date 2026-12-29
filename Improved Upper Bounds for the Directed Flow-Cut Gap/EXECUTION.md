# Directed flow–cut gap, arXiv 2604.03412v3

## What runs

The added entry points live in Directed.Weighted. Import Weighted.Runtime. The paper states the constructive guarantee at L116–118, the definition of W at L120–125, the LP application at L165–178 and the internal-vertex convention at L289–306. Line numbers refer to the numbered v3 text described by source-pin.txt.

Use a finite ordered vertex set with decidable adjacency, or directed labelled edges with source and target maps. Edge labels distinguish parallel arcs. For n ≥ 1, nonnegative costs c and weights w, W = Σ w, B = Σ c w and natural confidence exponent C, the following holds.

* vertex_main and edge_main certify one plan produced by vertex or edge. Every tape cuts every path of every pair at distance at least one. A vertex cut must hit an interior vertex. Membership of a demand endpoint alone never suffices.
* For r ≥ 1, r³ ≥ n, s ≥ 0 and s² ≥ W, the probability of cost greater than B · allowance(n) · min(r,s) is at most 1/n^C on the prescribed independent fair bits. The plan depends on neither r nor s. Any deterministic projection maps a valid, inexpensive outcome to a valid, inexpensive outcome. The failure set can only shrink on the same tape. There is no assumption of fresh independence at a projection.
* Theorem mild proves that for each natural k, eventually 1 ≤ allowance(n) and allowance(n)^k ≤ n. Here width = floor(log₂ n)+2, z = n(width+2), N = 2z(2z+1), A = ceil(2 max_{0≤i≤N} max(1,Source.factor(i))) and allowance = 384 A (width+2). These analysis quantities need never be evaluated. Real roots give n^(1/3) and W^(1/2) exactly. The executable rational specialization accepts rational upper roots in its specification. For W>0 choose dyadic upper roots within a factor two, absorbed into the same asymptotics. For W=0 use s=0. Equivalently, on the finite set of tapes one can take decreasing rational upper roots to the real roots. Every strict violation at the limit is a violation for all sufficiently accurate upper roots, with one common index since the set is finite.
* The zero-bill branch can take all positive-weight resources at zero cost. Total weight below one needs no deletions. In the empty graph no demands or resources exist and the empty cut suffices. The probability statement uses n ≥ 1 and never divides by zero. The product bound avoids a ratio with zero flow.

## Rounding from weights

1. For edges, group the clipped weights by tail and by the dyadic bucket of 1+2^width w. The auxiliary vertex at each live port gets level 4(2^bucket−1)/2^width. The level is at most 4w and at least 2w−2/2^width. The additive error is paid on a simple path with distinct tails. Its total is at most one. Pulling back selected ports charges every original edge at most once.
2. At vertex order m, let t = 2^(floor(floor(log₂ m)/3)+1). Then m ≤ t³ ≤ 8m. If the mass is at least t², select all weights at least 1/(4t), double the remaining weights and use the residual graph. The inherited heavy_correct argument handles heavy endpoints by passing to the subpath between the first and last light interior vertices when no heavy interior vertex was hit. Otherwise proceed directly. This chooses the bound without computing roots.
3. Clip weights to one. For the nontrivial branch write B and W for the clipped bill and mass. Permit shortcuts with interior costs above 2B, keeping both endpoints available. Use floor(min(c,2B) W/B)+1 parallel copies, with zero weight on the discarded set and doubled weights elsewhere. Keep an original light-price vertex only if all its copies are selected. No zero denominator is reached.
4. In the nontrivial series branch use the mean k of the new weights u and replace each vertex by floor(u/k)+1 vertices in series. Zero-weight chains remain nonempty. The projection uses the image of the cut. The uniform problem at order q ≥ 3 calls Ram.result at ceil(1/k) between 1 and q. Smaller orders are handled deterministically.

## The LP and Corollary 6

Use vertexRows or edgeRows, with prepare for the explicit table. Let i count resources, j count demands and z count LP graph nodes. For vertices i=z=n. For edges i=|E| and z=n+i. The LP splits each labelled edge through its own node even when two labels have identical endpoints. This is distinct from the bucket graph in rounding.

The compact LP has i+jz columns and 2i+j(1+2z+z²) indexed rows, including vacuous rows. Every row compares a term with the sum of two terms. A term is zero, one, a weight or a potential. Potential labels are boxed in [0,1], zero at the source and its direct successors, and one at the demand target. On an arc x→y require d(y) ≤ d(x)+w(x), taking zero for unpriced nodes. The constraints charge exactly the interior. prepare_faithful, vertex_exact and edge_exact give the exact projection to boxed path covers. trim shows why the box loses no optimum for nonnegative prices. best_iff gives a matching fractional packing. An empty support, for example a direct vertex demand, makes the problem infeasible. An unreachable demand imposes no path constraint.

vertexCut_spec and edgeCut_spec take Contract for the actual generated rows and objective. A solver must return none only for infeasibility or return an optimal feasible weight vector. The pointwise theorem contract_exists supplies no uniform algorithm. For every allowed optimum, the plan hits all demand paths on every tape. With the same risk bound its cost is at most allowance(n) · min(r,s) times the cost of every feasible integral solution simultaneously. W is the mass of the chosen minimum-cost fractional cut, as in L122. A secondary optimization over cost ties is unnecessary for this statement.

vertex_reference and edge_reference provide a separate executable rational implementation without a solver premise. It uses explicit supports and the predecessor's finite rational optimizer. It has no polynomial search-time guarantee. No equality of tie choices or of distributions across different optimizers is required.

## Execution and witness boundaries

Weighted.Runtime records the core budget of a plan. Outer.Final also bounds preparation and projection under the tabulated implementation. See [RUNTIME.md](RUNTIME.md) for the accounting, the external exact rational LP theorem and the distinction between counted operations and physical bit time. See [PATHS.md](PATHS.md) for the analytic witness repairs. Neither witness is an extra operation performed by the algorithm.
