# Packed edge execution with a single dispatch reservation

`FuelReservedDispatch.run` runs the fixed instruction table with the checked
typed collector. For all fuel allowances it has the same stop reason, state,
ticks and event stream as the earlier reserved dispatch. For a positive
collection threshold one reservation, computed from the fuel allowance,
covers the earlier dispatch ledger. The reservation may exceed the amount
of work that execution reaches.

`ReservedPackedRom.runWithFuelReservation` loads the same packed instruction
stream. Its plan reader and `ReservedPackedEdge.edgeWithFuelReservation` keep
the earlier complete optional binary answer, including all unread tape bits,
on every original input. Their recorded-charge bounds are polynomial in the
stated encoded dimensions and numerical confidence. The earlier metered
entries are also available.

The executable checkpoint crosses the first checked collection of the
positive-price packed operand and compares the known state at ten million
ticks. Complete structural addressed-machine bit time remains open.
