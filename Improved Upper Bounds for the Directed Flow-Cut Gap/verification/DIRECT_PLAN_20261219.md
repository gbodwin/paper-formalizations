# Comparing literal outputs using one prepared fractional plan

[The reference entry](../DirectedFlowCutGap/DirectPlanEntry.lean) reads
a graph from its source word. On success it computes the fractional plan
directly from the binary covering solver and passes that plan to both
rounding modes. Calling this entry on a second tape can recompute the
plan. Partial application to the source and confidence gives no guarantee
of reuse in compiled code.

For every source, confidence and finite tape, Lean proves equality of
the optional output bytes with the corresponding CompactBinarySolver
call. The theorems cover rejection, insufficient tape, the full cut or
infeasibility frame, and its exact unused suffix. They do not compare
execution charges. The [vertex](../DirectedFlowCutGap/DirectPlanVertex.lean)
and [edge](../DirectedFlowCutGap/DirectPlanEdge.lean) helpers require
the specified prepared plan in their agreement theorems. Supplying
arbitrary rows by hand would void that comparison.

The direct evaluator sets the incoming dispatch and readback counters
to zero and projects out internal work. It is a functional reference for
testing. Machine-time and source-accounting claims apply only where
separate theorems establish them. In particular the edge evaluator still
constructs a line input and prepares cost data.

## From tape agreement to a reference sampler

[DirectPlanSampler](../DirectedFlowCutGap/DirectPlanSampler.lean) discards
the work counters and returns a prefix and an optional frame. It first
checks the source. On success it passes the computed plan to a separate
function called `launch`. The probe closure created there takes the same
plan into every retry. In the earlier dc34c85 implementation the generated
code repeated the entry call and could recalculate the plan. The theorems
`vertex_run` and `edge_run` prove that passing a plan explicitly preserves
the old observation. The compiled call sites provide separate evidence
of sharing. The sampler has the same joint observation as
the checked prefix loop in every lawful monad, including a stateful source
that counts requests. The equality holds on exhaustion as well.

[DirectPlanGuarantee](../DirectedFlowCutGap/DirectPlanGuarantee.lean)
proves validity and first successful prefix under the independent fair
source. On a parsed graph with a feasible fractional cut, one outcome
meets the simultaneous price guarantee except with probability at most
max(1,n) raised to minus the numerical confidence. These conclusions
use the joint law. There is no time bound for this reference sampler.

## Positive-price cases

The directed chain 0 → 1 → 2 with demand (0,2) and all unit prices gives
a nine-row plan. The expected output cuts vertex 1. A two-vertex graph
with one arc 0 → 1, the corresponding demand and unit prices gives
a thirteen-row line plan. The expected output cuts the arc. These cases
return the expected frames even on an empty tape. A positive price
does not imply a request for randomness. The tests check exact bytes
and untouched suffixes. They do not run the much slower addressed solver
on these two examples. The comparison to it uses the Lean equalities.

## Reproduction

```sh
paper='Improved Upper Bounds for the Directed Flow-Cut Gap'
lake build +DirectedFlowCutGap.DirectPlanGuarantee +DirectedFlowCutGap.PhysicalPrefixGuarantee
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$paper/verification/DirectPlanEntryAudit.lean"
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$paper/verification/DirectPlanSamplerAudit.lean"
for name in DirectPlanSamplerSmoke DirectPlanVertexSmoke DirectPlanEdgeSmoke DirectPlanEntrySmoke PhysicalPrefixExamples; do
  lake env lean -j1 -DautoImplicit=false -DwarningAsError=true --run "$paper/verification/$name.lean"
done
```

PhysicalPrefixExamples is a separate mock test for the
[retry store](PHYSICAL_PREFIX_20261219.md). Each of its 90 rows appends
three fields to PrefixStateExamples. They give total modeled trie storage
work, final counter in little-endian order and final consumed prefix.
The mock loop recomputes the cost of every transfer and checks the
contents of both words. An empty counter represents zero. List storage
and trie storage use distinct cost models.
