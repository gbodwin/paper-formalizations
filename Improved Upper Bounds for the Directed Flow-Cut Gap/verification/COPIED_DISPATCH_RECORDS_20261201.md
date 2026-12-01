# Binary record copies in checked dispatch

The copied dispatcher installs the supplied instruction table with charged
binary copies of its finite labels. Its accesses copy the records they
traverse. The instruction implementation covers all nine opcodes, including
saved-frame transfers, heap allocation, invalid addresses, and literal
requests and emissions.

The collector copies the forwarding entries, owner entries, heap cells and
saved frames that it moves. The validator uses charged reads of the owner and
heap tables and charged copies of active registers and saved frames. Both
implementations preserve the exact old result on arbitrary inputs. The
combined preparation preserves the original state when the proposal is
missing or fails validation.

For a fixed table and positive collection threshold, Lean proves a polynomial
in fuel for the recorded work of the full dispatcher starting from empty
memory. The run agrees exactly with the original checked dispatcher,
including its final state, event trace and unread source. The extent and
word-width hypotheses used for the cost are established on the reached run.

The alternate vertex and edge inputs use this dispatcher inside the real
fractional program. Their optional output and unread random tape agree with
the existing checked original-input solvers for every literal source, tape and
confidence. The recorded bounds are polynomial in source bit length plus
numerical confidence. The inherited correctness and distribution guarantees
use the existing parse, feasible-comparator and fair-tape hypotheses.

The charge model includes the record copies in the fractional dispatcher and
retains the existing recorded charges for serialization, terminal plan
readback, outer rounding and pricing. It abstracts typed container conversions
and the administrative arithmetic that records the charges. Full
addressed-machine bit time and efficient general exact-factor computation
remain open.

[Dispatcher fixture](CopiedMemoryDispatchSmoke.lean) · [Original parser and
canonical installation fixture](CopiedOriginalWireSmoke.lean)
