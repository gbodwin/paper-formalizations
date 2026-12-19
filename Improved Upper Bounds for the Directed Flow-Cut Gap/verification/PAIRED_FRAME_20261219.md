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
