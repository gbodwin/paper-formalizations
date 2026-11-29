# Addressed packed rounding and cutoff

`AddressedPackedStateImport.load_spec` installs a stack-free packed entry using a fixed four-instruction table. It preserves the packed heap, including padded pair references, and restores the input registers, code location, next address, and tape. The proof bounds the allocated records, binary extent, and recorded work of that import.

`AddressedPackedDispatch.executeLoaded_spec` runs the fixed 26,704-slot hard-round table on the actual addressed heap. Its termination proof uses the established logical finite trace. The executable runs until a terminal on that heap, then checks its ordered request events against the literal tape by visiting only the requested prefix. Short tape is rejected and its recorded work is retained.

`AddressedPackedRounding.hard_value` joins the original graph and parameter packing, the addressed run, and the mask read from its actual terminal heap. It proves equality of the optional mask and exact unread tape to the established guarded rounding entry, including short-tape rejection. `AddressedPackedResources.hard_polynomial` bounds the combined recorded work by a natural polynomial in `n + T` for level `0 < L ≤ n`, with `T` the numerical trial count. The bound includes preparation, loaded storage, instruction and terminal work, the literal-tape check, and the mask read.

`AddressedIntegerCutoff.binary_value` transports the same mask and tape equality through the measured cutoff. `binary_paid` also charges the binary cutoff operations, with a separate contribution for the width of the encoded level. The main original-input solver continuations still call the earlier paid rounding entry. Pullbacks through the weighted and size reductions and a join through amplification remain separate obligations.

`AddressedPackedBoundarySmoke` runs a three-cell packed import, reads its nonempty mask, and checks an actual padded field and request after import. The fixture also verifies rejection on an empty literal tape. It exercises the boundary operations used by the full hard round.
