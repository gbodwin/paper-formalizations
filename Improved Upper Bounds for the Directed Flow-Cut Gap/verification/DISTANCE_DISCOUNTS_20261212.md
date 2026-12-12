# Automatic distance potentials for the original weight test

AutomaticDistanceDiscount.choose takes a rational graph and its weights. It first tries the constant discount 1/n. On refusal it forms one complete auxiliary digraph. Every reversed original demand arc has cost zero. All other original arcs cost 1/(2n). The remaining pairs cost one.

With a root r, let h(i) be the auxiliary distance from r to i. The triangle inequality gives h(j) ≤ h(i) + 1/(2n) on every original arc i → j. A zero-cost arc from t back to s gives h(s) ≤ h(t) on each original threshold demand (s,t). The root height is zero. Every height lies in [0,1]. DiscountHeightMaximum.greatest proves pointwise maximality among all [0,1]-valued potentials with these constraints and this zero root, by telescoping along paths.

The root search shares one distance table across all n candidates. It tests only the adjusted total for each root. The algorithm returns the first successful root after a failed flat test. For n > 0, acceptance suffices for the [uniform family at the original factor](POTENTIAL_DISCOUNTS_20261212.md) with coefficient 8 and length at most ceil(2n log(n(2W+n))) + 1. Pointwise maximality does not imply optimal adjusted mass. The tested potentials may all fail. This procedure certifies existence and does not construct the cuts, compute the universal factor or establish complete machine time.

The native example recovers the twelve values h(i) = i/24 from the graph alone with root zero on the 77-arc graph with backward weights 1/5. It tests the direction of a reversed demand, unit completion, a flat success and complete refusal on the eleven-arc forward chain.
