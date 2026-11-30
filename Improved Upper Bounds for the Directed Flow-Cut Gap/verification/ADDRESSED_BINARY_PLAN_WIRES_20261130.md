# Measured binary plan backend for both original formats

`AddressedBinaryPlan.run` uses the existing binary fractional recurrence and measured row decoder. The canonical plan is exactly the plan used by the fixed addressed cover. The charge includes the recurrence and the row decoder. Lean bounds it by a polynomial in the canonical source bit length.

`AddressedBinaryPlanWires` uses the measured original source parser, the binary plan backend, and the compact controlled rounding and projection from the original solver proof. Both original-input entries preserve the entire optional result and unread tape of the corresponding compact entries. The recorded work bound applies to every literal input and tape. A successful parse and sufficient tape give a valid result. A feasible fractional comparator gives a cut, with arcs from the original graph in the edge case.

The fixture checks positive cover decoding on a three-vertex path through the binary recurrence and both nonempty original zero-price cut cases. Those cases return the internal path vertex and the original edge respectively, with the exact unread tape. The fixed addressed positive fractional run and full addressed-machine bit time for the residual typed work remain open.
