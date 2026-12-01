# Reusing copied instructions and heap charges

The program installs its copied instruction records once. The optimized
indexed lookup returns the same record and the same charge as the binary
countdown scan. The proof sums predecessor charges by tracking the number
of one bits. It covers padded addresses and misses as well as addresses
inside the bank.

Each instruction either retains its heap or appends one cell. The
optimized dispatcher carries the exact snapshot charge, increments it
when a cell is appended, and recomputes it after checked preparation
can change the heap. The terminal reader reuses a single heap charge
for the returned plan. Lean proves equality of the entire run and fee,
and equality of the complete optional plan and its fee.

Both original-input wrappers call the cached dispatcher and terminal
reader on the actual fractional program. Their output, event and tape
proofs use the same checked computation and the same recorded-work
polynomial. The recorded metric still charges the original scan and
snapshot work, so the cache implementation can preserve these exact
charges while avoiding repeated copies in execution.

The native checks cover padded indices, a long run at the last
instruction address, repeated collection, a growing heap, successful
and malformed terminal plans, and both original empty graphs.
Full addressed-machine bit time still requires the bounds for the
remaining representation changes and outer operations.

[Dispatcher fixture](CachedCopiedDispatchSmoke.lean) · [Terminal reader
fixture](CachedReadPlanSmoke.lean) · [Original empty inputs](CachedOriginalWireSmoke.lean)
