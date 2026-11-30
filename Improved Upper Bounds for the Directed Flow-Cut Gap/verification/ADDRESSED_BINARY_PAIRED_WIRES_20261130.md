# Shared measured binary backend for the paired original solvers

`AddressedBinaryPairedWires.vertex` and `AddressedBinaryPairedWires.edge` parse the original literal formats and compute a single canonical plan using the measured binary recurrence. Both rounding modes reuse this plan. The second mode starts from the first mode’s unread tape. The solver compares both results at the original prices and returns the second unread suffix.

Replacing the compact preparation preserves the entire optional paired output on every source and tape. The exact charge equation changes only the cost of obtaining the shared prepared data. Both recorded work bounds are polynomial in the source bit length plus numerical confidence. Lean proves the same finite fair-tape laws as the prior paired solvers. The cut theorems require a valid parse, enough tape and a feasible fractional comparator. The edge output uses only original arcs.

The positive-price fixtures use the three-vertex directed path and the two-vertex single-arc graph. They exercise the single-mode binary backend and the shared paired solver on both original formats. The vertex mask contains the necessary internal vertex. The edge mask is exactly the original arc. The supplied tape remains unchanged in these deterministic cases. A separate malformed-input case checks that the paired solver returns the actual parser charge.

These small inputs fall outside the integer cutoff’s active hard branch. The fixed addressed positive fractional table and full addressed-machine bit time for the remaining typed operations are open.
