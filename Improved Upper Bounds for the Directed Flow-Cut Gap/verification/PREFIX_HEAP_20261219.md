# Retaining every completed retry heap

The [two-word transfer](PHYSICAL_PREFIX_20261219.md) builds a new
immutable heap for each probe. What if all of those heaps remain live?

* [One image](../DirectedFlowCutGap/PhysicalPrefixHeap.lean) includes
  every cell left after the second read, even those no longer reachable.
  The bound includes the full width of each binary reference. With
  combined payload width n, set h = 7(n+3)+9+3434+1+3. The heap contains
  at most h cells, with sum of cell sizes at most h(2h+3). One execution
  of the explicit heap copier costs at most 10(h+1)².
* [A history](../DirectedFlowCutGap/PhysicalPrefixHistory.lean) records
  actual writes, reads and probe outcomes. On every supported result
  the history has exactly one more heap than bits drawn. It stops on
  success or exhaustion. Its storage bill agrees with the loop and the
  sizes and traversal costs sum over all those heaps.
* [Both graph entries](../DirectedFlowCutGap/PhysicalPrefixEnvelope.lean)
  have a common polynomial upper bound for the sum of cell counts,
  encoded sizes and one traversal per completed heap. The variable is
  source width plus confidence width plus numerical confidence. Rejected
  inputs have no transfer and no draw.

The traversal cost is for a possible copy of the final state of each
transfer. The sampler does not invoke this extra copy. The bound excludes
intermediate states inside a transfer, other solver heaps, runtime
allocator metadata and host continuations. A complete execution-time
analysis still needs a bound on all those operations.

```sh
lake build +DirectedFlowCutGap.PhysicalPrefixEnvelope
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "Improved Upper Bounds for the Directed Flow-Cut Gap/verification/PhysicalPrefixHeapAudit.lean"
```
