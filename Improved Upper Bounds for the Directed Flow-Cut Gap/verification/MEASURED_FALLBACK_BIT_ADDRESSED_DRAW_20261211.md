# Binary-addressed fallback mass scans

The fallback mass reader packs rows into record banks. It decodes the
binary row and column addresses by traversing the corresponding banks
and returns the exact stored cell. The mass accumulation traverses
the weight bank only for present arcs, preserves the previous rational
encoding and arithmetic fee, and counts the record reads and address
encoding. The compiler verifies a common typed contract for this
implementation and the earlier checked vector reader.

The literal draw uses this contract for the original and residual mass
scans. A single original mass supplies both short-family decisions.
Lean proves equality of the full literal result, including the ordered
cuts and unread tape. The source-length bound includes the recorded
bank reads and the cost of the reached fallback decisions.
Malformed input reaches no mass scan.

The native fixture checks a valid cell and an out-of-range address, a
sparse exact mass, the same 31 ordered cuts as the checked vector
implementation, and zero charged work on malformed input. Bank
materialization, other host data operations and full addressed-machine
bit time remain open.
