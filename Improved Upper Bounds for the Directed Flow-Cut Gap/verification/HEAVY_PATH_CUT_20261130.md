# A single cut from the original marginal cap

For loss `L` and edge weights `w`, include every actual arc with `L * w(e) ≥ 1`. Suppose each simple path for an original threshold-one demand that avoids these arcs has at most `L` arcs. Its scaled weight is at least `L` by the threshold-demand condition, while each of its arcs has scaled weight strictly below one. Lean proves that these inequalities exclude any such path, so the selected heavy arcs form an integral cut.

At `L = 16 * efg(n,W)` with the original total weight `W`, the path bound holds if `n - 1 ≤ L`. A uniform family with this single cut satisfies the original marginal bounds for every arc. For unrestricted graphs the general uniform horizon remains governed by the positive-arc and retained-weight bounds.
