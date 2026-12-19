# From binary confidence to one cut

The two-stage interface starts with a graph bit string s and a
low-bit-first confidence word k of numerical value κ. It permits
redundant high zeroes. The request is common to both capacity models.
The following statements distinguish what is calculated, what is
supplied and what is charged.

1. `CompactTapeRequest.request s k` returns a binary word and a work
   counter. Its value is the integer A(|s| + κ), where A is the explicit
   polynomial `CompactTapeBudget.allowance`. A binary counter traverses
   s and a fixed expression evaluates A using binary sums and products.
   The request word has linear width and the recorded work is quadratic
   in |s| + |k| + 1. Nothing in this stage parses the graph.
2. Supply a uniform tape t of the requested length to
   `CompactBinarySolver.vertex s k t` or `CompactBinarySolver.edge s k t`.
   Each copies the graph and tape, runs the compact solver and copies
   every output bit including the unconsumed suffix. The traversals
   have explicit `BitsCopyExec` derivations. The tape is supplied by the
   caller. The ledger reserves one unit per fair bit. It does not
   execute a random generator or implement a loop to obtain those bits.
   The length and charge definitions are specifications. The cost of
   evaluating the accounting formula itself is outside the model.
3. `CompactBinaryGuarantee.valid` covers any parsed graph on any tape
   at least that long. An infeasibility result certifies the absence of
   a feasible fractional cut. Reported endpoints are annotations. The
   result uses the exact input suffix after bounded consumption.
   `CompactCanonicalOutput.exact_bytes` proves bit-for-bit agreement with the reference encoding. The complete
   output length is at most 2n² + 6n + 13 + |t| on these inputs.
4. `CompactBinaryGuarantee.paired` covers parsed, feasible inputs. For
   every positive ε there is one positive C for both models. For either
   model separately, with failure probability at most max(1,n) raised
   to −κ, one draw delivers a valid integral cut whose cost is at most

       C min(n^ε √W, n^(1/3+ε)) · fractional cost

   simultaneously for all feasible comparators. Each contributes its
   own W and fractional cost. A missing or malformed output fails.
   In the edge case all selected arcs belong to the input graph.
   `CompactTapeLaw` proves that any longer uniform tape has the same
   distribution of decoded outcomes once the suffix is projected away.
   The added bits can change the suffix.
5. `CompactBinarySolver.polynomial` bounds the request, the per-bit
   allowance and the solver's recorded work together on a parsed input
   with exactly the requested number of bits. Its argument is
   |s| + |k| + κ. This dependence on the numerical confidence matters.
   The very conservative tape length can make actual sampling
   impractical. The claim does not cover physical allocation, the
   movement of arbitrary internal references or all solver operations
   at machine bit cost.

## Reproduce

From the repository root use the pinned dependencies and toolchain.

```bash
paper='Improved Upper Bounds for the Directed Flow-Cut Gap'
lake build +DirectedFlowCutGap.CompactBinaryGuarantee
for name in CompactTapeAudit CompactCopyAudit CompactBinaryAudit
do
  lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$paper/verification/$name.lean"
done
lake env leanchecker -v DirectedFlowCutGap.CompactTapeBudget DirectedFlowCutGap.CompactTapeLaw DirectedFlowCutGap.CompactUniformTape DirectedFlowCutGap.CompactCanonicalOutput DirectedFlowCutGap.CompactCopiedIO DirectedFlowCutGap.CompactTapeRequest DirectedFlowCutGap.CompactBinarySolver DirectedFlowCutGap.CompactBinaryGuarantee
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true --run "$paper/verification/CompactTapeSmoke.lean"
```

The interpreter tests compare length computations with their numerical
formula and check copying with mock payloads. They never allocate a
tape of that size and do not execute the optimization step.
