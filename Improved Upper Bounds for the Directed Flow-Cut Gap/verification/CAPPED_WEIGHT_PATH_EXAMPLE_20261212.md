# A threshold path separating two quota tests

Lean builds a 19,900-arc directed path on 20,000 vertices. Its first
100 arcs weigh 101/20000 each and its remaining 19,800 weigh 1/40000 each.
The total original budget is exactly one, the endpoints are connected by
a threshold path, and the exact original-budget factor is one. No arc
is paid under the heavy-edge rule and the demand-path restriction
retains the whole graph.

At multiplier one, the reweighting zeros the light arcs and doubles
the others. The retained total is 101/100 and the positive reweighted
arc count is exactly 100. With rate 2 and cap 101/5000, the capped quota
test succeeds. At the same rate, budget excess and exact positive count,
the earlier generic count-based sufficient test fails.

The example concerns sufficient quota tests. It does not assert a lower
bound on uniform family size. The original-graph capped family theorem
assumes at least two vertices, budget at least one, a positive integer
multiplier, and original total at most the budget. The retained theorem
takes the original total as its budget and also handles the subunit case.
