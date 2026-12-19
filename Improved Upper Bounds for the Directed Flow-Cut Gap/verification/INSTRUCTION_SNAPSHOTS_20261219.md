# Space at instruction boundaries

How much data would remain live if no earlier state were discarded?
The following bounds sum logical sizes over the entire trace. Keeping just
the current state can use less space.

## What counts

[MachineSnapshots](../DirectedFlowCutGap/MachineSnapshots.lean) records
a state before each attempt, including the terminal attempt. If fuel
runs out it retains the reached state. A successful execution ends at
the last recorded state. The measure counts the complete immutable heap
including unreachable cells, register and cursor lengths with all padding,
the program counter, and the saved frames on the stack. The program
length bounds the space allowed for each instruction label. The input
port is external. This is a logical size convention. It does not specify
a decoder for a concatenation of states.

## Counter and prefix

[RetrySnapshots](../DirectedFlowCutGap/RetrySnapshots.lean) takes the
sum over the reserve-and-write program and the two read programs for
one transfer. [Recorded draws](../DirectedFlowCutGap/RetrySnapshotTape.lean)
suffice to reconstruct the exact totals for all the transfers. For a
parsed source the resulting list has one entry per actual bit drawn,
plus the initial attempt. A rejected source has an empty list.
[The two graph entries](../DirectedFlowCutGap/RetrySnapshotBudget.lean)
have a common polynomial bound on this sum for every supported result
and every distribution of the next bit. Its variable is the source
width plus confidence width plus numerical confidence. The list is
a diagnostic reconstruction and the sampler need not construct it.

The smoke test checks eleven transfers from five starting counters.
It compares the first and last states with the actual execution,
checks both words and recomputes the sums for each prefix. Each
reserve-and-write run on these examples records 156 states. The empty
word and a two-bit encoding of zero produce different space totals.

## Fractional plan

[CachedSnapshots](../DirectedFlowCutGap/CachedSnapshots.lean) uses the
binary cache step. Freezing all the recorded states produces exactly
the reference sequence. The last state agrees with the cached driver
on success. [PlanSnapshots](../DirectedFlowCutGap/PlanSnapshots.lean)
reads the plan from the last state of the 13,384-instruction fractional
dispatcher. On every serialized typed input this is the plan associated
with the specified fractional solver, including the infeasibility case.

[CacheCounterSpace](../DirectedFlowCutGap/CacheCounterSpace.lean) adds
the two cached arrays of prefix counters to every state. Each entry is
charged its binary width plus a delimiter, including index zero and the
terminal entry. [PlanCacheBudget.plan](../DirectedFlowCutGap/PlanCacheBudget.lean)
bounds the sum of all these state sizes plus the existing binary charges
for serialization, execution and readback by a polynomial in serialized
input length. Its trace bound concerns one fractional solve. The external
port, driver charge accumulators, transient arithmetic operands, event buffers, host allocation and
array capacity are outside the state size. This result does not bound
physical running time for the full rounding and sampling pipeline.

## Reproduction

```sh
paper='Improved Upper Bounds for the Directed Flow-Cut Gap'
lake build +DirectedFlowCutGap.RetrySnapshotBudget +DirectedFlowCutGap.PlanCacheBudget
for name in RetrySnapshotAudit PlanCacheAudit; do
  lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$paper/verification/$name.lean"
done
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true --run "$paper/verification/RetrySnapshotSmoke.lean"
```
