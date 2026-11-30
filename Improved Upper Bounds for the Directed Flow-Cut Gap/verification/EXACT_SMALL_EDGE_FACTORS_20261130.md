# Exact small edge factors

For three vertices, the universal edge factor is zero for `W < 1`, one for `1 ≤ W < 3/2`, and two for `W ≥ 3/2`. Lean combines the earlier short-path and three-cycle bounds with a universal upper bound of `n−1`. For `n ≥ 2`, selecting every arc of length at least `1/(n−1)` hits each threshold path and has cost at most `n−1` times its weighted comparator.

At every real total weight, capping the budget for the universal factor at `n(n−1)` preserves its value. Simple paths use only nonloop arcs. Capping those weights at one preserves each threshold demand, gives a weighted price at most the original, and leaves a total at most the directed nonloop arc count.

The compiler proof preserves the original exact rational evaluator. It uses the closed formulas through three vertices, then caps the weight parameter before the exhaustive search. Native checks cover both sides of the thresholds at one and `3/2`, and the budget cap at weight `2^96`. Efficient exact evaluation for general `n` remains open.
