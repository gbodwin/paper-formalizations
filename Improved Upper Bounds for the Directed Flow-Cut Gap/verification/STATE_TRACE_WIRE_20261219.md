# A reversible record of the fractional solver

[PlanStateWire.exact_plan](../DirectedFlowCutGap/PlanStateWire.lean) starts
with the serialization of a typed fractional input. Reading the recorded
trace gives the exact specified plan and leaves the supplied suffix
untouched. The number of bits added is at most a fixed polynomial in the
serialized input length. A reader can recover the last state and decode
the plan without executing the dispatcher again.

For arbitrary source bits, the bounded execution may stop at the fuel
limit. The theorem `any_source` recovers its entire state list and still
bounds the number of added bits. Only the typed serialization theorem
promises a correct plan. The reader does not check that arbitrary data
is a valid execution of the solver. In particular, it is not a proof
verifier for externally supplied traces.

## Encoding

* [Fields](../DirectedFlowCutGap/StateFieldWire.lean) include the heap
  cells, all four registers, cursor, stack frames and program counter.
  Self-delimiting words retain high zeroes. Labels outside the program
  are rejected. The sequence encoding uses one continuation bit per
  element and one final stop bit.
* [One state](../DirectedFlowCutGap/MachineStateWire.lean) uses at most
  three times the internal size in [the earlier accounting](INSTRUCTION_SNAPSHOTS_20261219.md)
  plus twice the remaining external source length. The state encoding
  includes the external bits even though the earlier internal measure
  excludes them. [Each step](../DirectedFlowCutGap/StateSourcePort.lean)
  preserves or shortens the remaining source.
* [A sequence](../DirectedFlowCutGap/StateTraceWire.lean) stores every
  recorded machine state including the initial one. The bound allows
  each state to record all the source bits again.
* [A cached state](../DirectedFlowCutGap/CachedStateWire.lean) has two
  additional arrays. Their entries are determined by the cell sequence.
  The decoder reconstructs them, and the inverse theorem recovers the
  whole original state, including both arrays.

These are length and equality theorems. Writing and checking the complete
trace, allocating the record and rebuilding prefix arrays are outside the
existing solver charge. A trace omits the driver's external accumulators
and the event log.

## Executable checks

The small test program requests a bit, makes a call, allocates a leaf
and a pair, returns, emits and halts. The test records three input lengths
at six fuel limits, including several strict prefixes. Each case decodes
two concatenated traces, checks the fields and both arrays, checks the
remaining padded suffix, and rejects a truncation at the last bit. A
separate case rejects the first invalid label. These are tests of the
encoding on a seven-instruction machine.

```sh
paper='Improved Upper Bounds for the Directed Flow-Cut Gap'
lake build +DirectedFlowCutGap.PlanStateWire
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$paper/verification/PlanStateWireAudit.lean"
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true --run "$paper/verification/StateTraceWireSmoke.lean"
```
