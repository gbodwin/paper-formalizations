# Measured port fields and weighted mask pullback

`ClosedPortInputLayout` reads the retained adjacency and removal flags of the paid vertex input. Its binary port decoder uses cached boundaries to recover the core, source or sink label. The measured construction writes the same three-block adjacency and removal mask as the existing endpoint-safe preparation. Lean proves equality for every cell, including the permanent source-to-sink arc for an individual vertex.

`MeasuredVertexPullbacks` uses checked binary index enumeration and charged mask and label reads. The positive-objective branch first checks whether every clone of each retained port was selected, then selects the corresponding original cores. The zero-objective branch uses the core projection directly. The proofs preserve both the original result and its reference fee. Separate bounds cover the additional measured work.

`AddressedClosedPortLayoutWires.vertex` and `AddressedClosedPortLayoutWires.edge` use this port input and weighted projection in the mass and size modes. Their optional results include the same original-domain masks and exact unread literal tape for every source and tape. The polynomial bounds cover recorded work in the literal source length plus numerical confidence. The feasible-cut guarantees require a valid parse, enough tape, and a feasible fractional comparator.

The fixtures exercise the complete six-port matrix of a two-vertex example, empty layout, full and partial clone fibers, positive-price literal vertex and edge inputs, and parser-only work on malformed input. The two positive-price fixtures use small graphs outside the active hard cutoff. Complete addressed-machine bit time for the remaining typed operations is open.

The integer hard cutoff first activates at graph dimension $2^{86}$, with level $2^{86}$ at that dimension. Lean proves that every smaller dimension takes a deterministic fallback that preserves the supplied tape. The boundary fixture computes the numerical gate with binary words. A dense input at the first active dimension would require $2^{172}$ adjacency cells.
