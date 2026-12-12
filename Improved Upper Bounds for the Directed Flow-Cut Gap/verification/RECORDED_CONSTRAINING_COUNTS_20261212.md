# Recorded key work in the constraining-count search

The recorded search tries the same positive horizons and stops at its first feasible family. It merges vectors using the existing measured binary compression. At any supplied valid factor the selected family meets the original demands, uses at most one plus the constraining count, and satisfies the doubled marginal caps. The all-paid singleton has zero recorded compression fee.

For each reached horizon T, Lean bounds the fee for key counts and comparisons by T times the per-round budget at q T^c candidate extensions, with c constraining arcs and q minimal eligible original-demand cuts. The total fee is bounded by the sum over all positive candidate horizons, including horizons the search might skip after success. The fee covers modeled arithmetic for key counts and comparisons. It excludes the inventory, membership used to form count keys, the marginal feasibility test, the factor computation and host allocation.

The executable fixture verifies a valid three-cut outcome with positive fee on a six-arc path, the zero-fee all-paid singleton, and a positive fee when the unit graph is tested with an invalid zero factor and no family is returned.
