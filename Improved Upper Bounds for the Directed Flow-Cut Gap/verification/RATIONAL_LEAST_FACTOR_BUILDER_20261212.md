# Executable rational least-factor certificates

The upper witness builder enumerates supports of original-demand cuts only through the actual-arc bound plus one. On each support it solves the exact rational marginal constraints using an executable list of arc coordinates. It checks any resulting witness with the standalone certificate checker. Lean proves it returns a checked certificate of the promised support size for every valid integer proposal, and returns none for invalid proposals.

The entire constructor starts from the rational graph and weights, computes the exact least integer instance factor and builds its upper witness. For a positive factor it generates a rational price and a checked branching refutation of the predecessor. Lean proves the entry always returns a certificate, that the independent checker accepts it and that every accepted proposal is the exact least factor. For factor zero the upper witness suffices.

Forward proofs use the same original demands and weight budget throughout. The implementation uses exhaustive enumeration and rational elimination in general. The support bound concerns the returned upper witness, and the depth bound concerns each lower branch. Efficient general exact computation, complete bit time, and the unrestricted dense uniform horizon remain open.

The executable tests generate a two-cut law for a half-weight path and reject factor zero there. They construct and check the full least-factor certificate for a single unit-weight edge, and check the factor-zero result on an empty graph.
