# Exact feasibility of budget-preserving floored reweighting

The solver considers supports consisting of arcs that can reach the floor of 1/(2n) under the upper bound of twice their original weights. On each support it solves the rational projected constraints, keeping the original total budget and the original threshold-one demands. When the solver succeeds, Lean gives a uniform edge family with a vertex-count horizon and marginal at most 8αw, where α is the exact factor at the original total weight.

Conversely, any real reweighting meeting those conditions yields an eligible support and a feasible active-coordinate system. The rational solver therefore succeeds exactly when such a real reweighting exists. This condition can fail, and the finite support search remains exhaustive in the worst case.

One executable example retains a shared arc of original weight 1/10, which the earlier fixed rule discards. It preserves both threshold paths at total at most 19/10. The example with shared original weight 1/100 remains infeasible across all eligible supports.
