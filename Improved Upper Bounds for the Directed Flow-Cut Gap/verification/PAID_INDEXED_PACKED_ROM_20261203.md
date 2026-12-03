# Indexed instruction fees for the packed original solvers

The added dispatcher tabulates the immutable instruction and its exact
recorded fetch charge at every slot when the supplied fuel exceeds the
table size. It reuses the same checked dispatcher transitions and heap
cache. The proof compares full machine states, terminal reasons, events,
and the recorded charge against the existing cached dispatcher. At the
canonical compaction threshold, the below-threshold comparison gives
the same Boolean result and charge without constructing its inspected
bit suffix.

`PaidIndexedPackedRom.run_eq` proves equality with the packed driver
for every threshold, fuel value, and input. `vertex_eq` and `edge_eq`
give equality of both complete serialized original solver outputs,
including their charges. The earlier recorded-work polynomials follow
for these entries.

The original positive-price input's 60,000-instruction prefix reaches
the same stop reason, tick count, current instruction, remaining
machine input, heap extent and recorded charge of 1,490,304,232,015.
Separate completed native fixtures compare both final output frames,
including an original zero-price edge demand and the exact unread tape.
The full optimized positive-price input has a separate execution. Prefix
checks establish the recorded observations at the chosen fuel limit.

Complete structural addressed-machine bit time remains open.
