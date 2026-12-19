# Exact comparisons for the reduction network

The statements below use the least natural number that bounds the cost
ratio on every graph of the given size and total weight. The vertex and
edge factors are defined on labelled finite sets. The unit-cost factors
quantify over finite vertex types of a specified cardinality. Relabelling
preserves all path and cost data used to apply a factor.

| Paper | Lean declaration in DirectedFlowCutGap.ExactFlowCutGap | Conclusion |
| --- | --- | --- |
| 28 | [theorem28](../DirectedFlowCutGap/ExactUniformComparison.lean) | Some m ≤ 6n and B ≤ 2W satisfy vufg(n,W) ≤ 2 vuufg(m,B). |
| 29 | [theorem29](../DirectedFlowCutGap/ExactUnitCostComparison.lean) | Some m ≤ 4n² and B ≤ 3W satisfy vfg(n,W) ≤ 6 vufg(m,B). |
| 30 | [theorem30](../DirectedFlowCutGap/ExactEdgeVertexComparison.lean) | Some m ≤ 2n(⌊log₂ n⌋ + 4) and B ≤ 4W satisfy efg(n,W) ≤ 4 vfg(m,B). Here log₂ 0 is defined as 0. |
| 31 | [theorem31](../DirectedFlowCutGap/ExactEdgeVertexComparison.lean) | vfg(n,W) ≤ efg(2n,W). |
| 4 | [theorem4_comparison](../DirectedFlowCutGap/ExactUniformComparison.lean) | Some m ≤ 24n² and B ≤ 6W satisfy vfg(n,W) ≤ 12 vuufg(m,B). |
| 5 | [theorem5](../DirectedFlowCutGap/ExactEdgeVertexComparison.lean) | Both comparisons from Theorems 30 and 31 hold at every n,W. |

The right-hand arguments in each existential comparison are chosen
together. The proof by contradiction uses integrality. For example, if
every admissible vertex factor in Theorem 30 were strictly below one
quarter of the edge factor, the integer floor of (efg(n,W)−1)/4 would
bound every gadget. The existing finite rounding theorem would give a
smaller edge factor. This avoids assuming monotonicity of the vertex
factor in its mass parameter. Theorem 31 uses the proved edge padding
results for vertex count and total weight.

## Power bounds

All three implications use a fixed real c ≥ 0. Each bound with positive
slack means that for every ε > 0 there is a positive constant independent
of the graph, vertex count and total weight. At zero the ordinary real
power convention gives 0⁰ = 1.

* [Theorem 4](../DirectedFlowCutGap/ExactUniformComparison.lean) assumes
  vuufg(m,B) ≤ K m^δ B^c for each positive δ. It uses δ = ε/2 in the
  finite comparison above to give vfg(n,W) ≤ C n^ε W^c.
* [Theorem 3](../DirectedFlowCutGap/ExactPowerComparison.lean) starts with
  vfg(m,B) ≤ K m^δ B^c for each positive δ. For every n ≥ 1 it gives
  vfg(n,W) ≤ C n^(c/(1+c)+ε).
* [Theorem 32](../DirectedFlowCutGap/ExactPowerComparison.lean) assumes
  vfg(m,B) ≤ K B^(c+δ) for each positive δ and gives the same size
  bound. Here δ = ε(1+c) absorbs the slack after bounding residual mass
  by n^(1/(1+c)). This is a uniform positive-slack formulation.

The proofs use the corrected heavy-vertex coefficient in
[the correction notes](../CORRECTIONS.md). The residual bound costs a
factor of two, and the least integer factor requires rounding up. The
resulting explicit constant for Theorems 3 and 32 is 5 + 2K.

These implications concern gap bounds. They make no claim about the
time required to construct the witnesses or solve the transformed graphs.
The [named audit](ExactComparisonAudit.lean) lists the declarations.
