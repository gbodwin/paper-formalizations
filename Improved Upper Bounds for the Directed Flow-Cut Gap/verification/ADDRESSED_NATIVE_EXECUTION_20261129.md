# Native addressed framing and solver execution

`AddressedExecutionReadback.execute_compiler_eq` proves that the cached interpreter used by the Lean compiler computes exactly the modeled trace result. It preserves the complete terminal state, ordered events, the meaning of the fuel limit, and the recorded operations, including the charge for the terminal attempt. The interpreter uses the existing proved cached representation for the same physical records.

`AddressedRawSourceFramingSmoke` executes the original three-table framer from an empty cache, reads its live roots, and checks the exact unused suffix. It also checks rejection of an empty truncated wire. `AddressedOriginalWiresSmoke` sends literal graph and random tape bits through both original solver entries. It compares the empty-graph cuts, completed work records, and unread tape with the preceding framed solvers. The native path completed the earlier timed-out framing case.

The compiler equality and native cases cover execution behavior. The modeled work agrees with the reference accounting. A deterministic structural bit-time bound for the full original solver and its addressed parser remains open.
