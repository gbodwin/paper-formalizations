# Original solver output on the addressed machine

## What is checked

The two output formats store a self-delimited binary dimension, two
unmarked tag bits, and a list of self-delimited words. The last part
can hold one vertex mask, all edge rows, two witness endpoints, or
nothing. The existing encoder definitions are unchanged.
`MeasuredPairedOutputCodec.vertex_fields` and `edge_fields` identify this
layout for every typed outcome and suffix. The empty edge mask has
zero rows. The empty vertex mask still has one empty word.

* `PairedFrameMachine.bit_run` starts with a represented list of words.
  Its 25-slot program allocates two marker flags and emits every output
  bit. Its successful instruction count is at most 7L + 7 for L output
  bits. The lower interpreter also charges the terminal attempt.
* `PairedFrameStream.terminal` links the existing family reader and the
  writer in a 57-slot program. Its initial logical heap is empty. The
  source is the marked word list followed by an arbitrary tape. All
  requests read that list, all emissions are the exact output prefix,
  and execution ends at slot 44 with the entire suffix. A source prefix
  of length N requires at most 14N + 9 successful instructions.
* `PairedFrameCodec.vertex_exact` and `edge_exact` connect the two
  typed formats to the reference interpreter. The marked input has
  at most 2n² + 6n + 13 bits. Both bounds include n = 0.
* `PairedFrameAddressed.both` executes the same program on the addressed
  cache and charges physical initialization, execution, and collecting
  the frame with its suffix. One polynomial in n bounds recorded
  operations for all outcomes and suffixes of either model.

* `PairedFrameWrite.both` pays for preparing the marked input with the
  measured list writer. From the raw words, the writer adds at most
  four times the input length in recorded work, plus a constant to
  invoke the addressed machine.

## Scope

The preparation proof starts with a list of fields. These results do
not measure all host operations that create those fields or convert
typed masks to list representations. They do not by themselves prove
a complete structural bit-time bound for either original graph solver.

## Checks

After building the project, run the following from the repository root.

```sh
paper='Improved Upper Bounds for the Directed Flow-Cut Gap'
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$paper/verification/PairedFrameAudit.lean"
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true --run "$paper/verification/PairedFrameSmoke.lean"
```

The fixture compares 156 reference executions with the existing codecs.
It covers every two-vertex edge mask and every four-vertex vertex mask,
including tests on four different suffixes. The separate
`PhysicalFrameSmoke.lean` exercises the physical cache and can be slow.

## Original solver integration and the halt check

The earlier low-level reader in local checkpoint 47b495f collected events
after any stopped instruction. That is insufficient for an untrusted
field list. An empty list has the one-bit representation `[false]`.
The first dimension read then fails at slot 34 after eight successful
steps. Collecting the request and no output bits could return the
arbitrary trailing tape as a successful result. The addressed reader
now accepts only slot 44. `PairedFrameEmpty.empty_rejected` covers the
empty list at every dimension and with any tape. The raw entry still
assumes properly encoded typed fields for the positive result.
It does not validate arbitrary field types or lengths.

`PairedFrameComposition.both` adds the cost to the incoming solver charge.
Rejection retains the previous work, and an accepted result passes through
the addressed formatter. `PairedFrameOriginal.paired` is the target for
both original input wires with one polynomial in graph source length plus
numerical confidence. The join concerns recorded operations and byte
equality. It leaves conversion of typed data and complete structural
bit time open.

The input reader uses the existing generic run-composition theorem in
`HeapPairEmit`. The shared family size definition now lives in
`WordFamilySize`, without changing its namespace or value. These imports
allow loading raw fields independently of the full residual graph solver.
The previous residual law is imported directly by `StreamFamilyProgram`.

## Extension from typed solver results

The preceding scope describes the original `PairedFrameWrite` API.
The separate [typed writer](../DirectedFlowCutGap/TypedFrameWrite.lean)
now starts from a solver result. [BinaryResultScan](../DirectedFlowCutGap/BinaryResultScan.lean)
counts down from an encoded dimension. Each iteration takes the binary
predecessor, computes a bounded index, visits that entry, and prepends its
conversion to the accumulator. The proof identifies the result in forward
order even for the empty vector. For an n-entry row, address width w and
per-entry conversion bound c, the recorded work is at most

```
16(w+1)² + n (12(w+1) + 128(w+2)² + c + 12) + 4(w+1) + 4.
```

[TypedFrameFields](../DirectedFlowCutGap/TypedFrameFields.lean) applies
the scan once for vertex masks and twice, once over rows and once per row,
for edge masks. The scan lemmas allow w equal to the binary length of n.
The common polynomial uses the coarser w = n. Infeasibility witnesses
encode both endpoints when present. Every branch pays for its tag, the
dimension, preparing the marked input and the guarded addressed formatter.

[TypedFrameOriginal.paired](../DirectedFlowCutGap/TypedFrameOriginal.lean)
covers every graph bit string, numerical confidence parameter and random
tape for both original solvers. The optional output bits agree with the
earlier serializer. Their combined recorded work is bounded by a single
polynomial in the graph bit length plus the numerical confidence parameter.
`decoded` recovers the typed results including unread tape. This is a
correctness statement for the decoder. Its execution cost is excluded.
The conversion uses abstract vector reads, list allocation and arithmetic
charges. Native layout, allocation and all earlier solver operations still
need a common bit-time justification for a whole-machine claim.

```sh
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$paper/verification/TypedFrameAudit.lean"
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true --run "$paper/verification/TypedFrameSmoke.lean"
```

The 156 cases check actual preparation, charge bounds, reference frame
execution, bit equality and suffix preservation. They omit physical cache
execution. The separate kernel theorem covers addressed formatting.

## Packed solver guarantees

[TypedFramePacked](../DirectedFlowCutGap/TypedFramePacked.lean) uses
`PaidIndexedPackedRom.run` for the fractional phase and the charged writer
above for the final output. The ROM contains 13,384 instructions. The
driver specification justifies the fee parameter 1,820,943. The two
optional output strings agree with the written-ROM version on every input
and tape, and one polynomial bounds the sum of both recorded charges.

[TypedFrameLaw](../DirectedFlowCutGap/TypedFrameLaw.lean) states the
following guarantees separately for the vertex and edge entries.

* For a successfully parsed graph and a tape at least as long as the
  proved budget, a frame is returned. It decodes to a valid solver outcome
  and the original tape with at most that budget of bits removed.
* On a fair tape of exactly the budgeted length, the decoded outcome has
  the ideal distribution. This statement projects away the unread suffix.
* For each ε > 0, a model-specific constant works uniformly over inputs,
  confidence κ and feasible fractional comparators. For each fixed
  comparator, the probability of exceeding its cost times that constant
  times min(n^ε √W, n^(1/3+ε)) is at most max(1,n)^(-κ), where W is the
  comparator's total weight. The probability bound applies separately
  to each comparator.

The scan shares one index computation between the position and its charge.
A pre-release implementation recomputed it in generated C. For Lean 4.34.0
the following check counts the call sites in the regenerated module.

```sh
lake build +DirectedFlowCutGap.TypedFrameLaw
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$paper/verification/TypedFrameLawAudit.lean"
test "$(grep -c ' = .*CachedBinaryIndex_compute(' .lake/build/ir/DirectedFlowCutGap/BinaryResultScan.c)" = 1
```

This last compiler inspection is separate from both kernel replay and
the structural bit-time problem.

## Reservation for the indexed instruction table

For fuel greater than the number of slots, the indexed dispatcher
tabulates the fetched instruction and recorded cost at every slot. The
original per-step ledger charges for reached fetches. The fixed 1,820,943
surcharge pays for generating the ROM source. It does not cover that
extra table preparation.

[ReservedFetchTable](../DirectedFlowCutGap/ReservedFetchTable.lean)
bounds the sum of a recorded fetch and four bookkeeping units for each
slot, plus four units for the branch. It reserves this amount on every
invocation, even when the short branch skips tabulation. Its driver
specification preserves the result of the entire original dispatch.

[FetchPaidFrame](../DirectedFlowCutGap/FetchPaidFrame.lean) applies the
new driver in both packed solvers. The optional output strings are
pointwise identical to those in the preceding section. This preserves
the exact unread suffix and all the decoded laws. One polynomial bounds
the combined recorded charges with the table reservation. This is still
an abstract cost for each vector operation. In particular it does not
bound every allocation and physical memory access of the compiled code.

```sh
lake build +DirectedFlowCutGap.FetchPaidFrame
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$paper/verification/FetchPaidAudit.lean"
```
