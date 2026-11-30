# Active coordinates and exact edge factors

The compiled rational evaluator searches only the lengths of present arcs and the potentials for selected demands. It expands a candidate by setting the unused coordinates to zero. Lean proves that expanded candidates satisfy the original constraints and that the restricted region still supplies a minimizing rational witness for every valid real weight and nonnegative real price assignment. Demand enumeration omits equal endpoints. The public specification still gives the exact universal factor for all real instances at each rational budget.

The executable checks cover a single-arc region with three active coordinates out of twelve, an empty region with zero active coordinates, and a contradictory self-demand. The general search still enumerates labelled graphs, demand subsets, and rational faces. Efficient exact computation for unrestricted inputs remains open.

A separate four-cycle proof gives `efg(4,W) ≥ 2` for every real `W > 1`. With `ε = min(W−1, 1/4)`, the arc of length `1−2ε` has price two and the other three arcs have length `ε` and price one. Three threshold paths force every cut to cost at least two, while the fractional comparator costs `2−ε`. Padding with isolated vertices preserves the exact original budget and transfers the lower bound to every `n ≥ 4`.
