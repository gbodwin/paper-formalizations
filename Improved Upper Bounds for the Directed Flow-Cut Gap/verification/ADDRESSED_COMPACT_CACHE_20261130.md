# Compact addressed cache and fractional cover

Each logical index occupies three consecutive slots at a fixed address. The slots hold the cell and both cumulative counters. An append reads the current extent and tail counters from the running trie, reserves exactly three logical slots and executes three literal writes through the existing 244-slot interpreter. Older cell addresses and roots stay readable. The addressed heap extends the supplied prefix. The stack, source tape, literal cell digits and every lookup outside the new range are preserved.

`AddressedCompactCellRead.read_spec` covers an existing index and a stopped lookup outside the logical extent. `AddressedCompactController.tick_spec` proves equality to all reference instruction transitions from a represented dense cache. `AddressedCompactExecution.execute_spec` preserves a supplied terminating logical trace, ordered events, and the old physical heap prefix. The executable uses a tail-recursive driver and checks its final charged attempt.

`AddressedCompactFractional.run_value` starts from the encoded literal input, executes the fixed fractional-cover table and decodes the terminal plan by reading the reached compact heap. It gives the same plan as the Lean fractional solver on every canonical encoded input, the exact request sequence and the consumed source. Executable tests cover two same-heap appends with padded pointers, a fixed small controller program and a stopped lookup, and the complete fractional program and plan for the empty graph.

The append and read proofs include their local charges and resource bounds. A closed whole-controller resource bound and use of the compact controller in the original-input rounding wires are separate obligations.
