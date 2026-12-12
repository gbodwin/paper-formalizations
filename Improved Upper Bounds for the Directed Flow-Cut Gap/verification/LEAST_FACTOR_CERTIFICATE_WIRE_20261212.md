# Literal least-factor certificate generation and verification

The original graph source and certificate source are binary. Each certificate supplies the claimed factor, fixed-width cut masks, stored fraction masses, a dense stored price row, and the prefix-coded predecessor tree. Parsing checks the certificate shape, reads the same original graph format with no explicit demands, and retains the exact unread certificate suffix.

Accepted results certify the least original rational instance factor. The existing exhaustive solver generates a complete binary certificate from every successfully decoded graph. Lean proves that this generated certificate verifies at that least factor with any appended suffix. A zero-factor generation emits a placeholder tree, which the parser reads and the verifier leaves unused.

Graph and certificate framing charges use the existing measured decoders. Lean bounds the separate verification fee in the decoded graph, scalar widths and certificate size, and bounds the parsed tree node count by the certificate input size. General factor and certificate synthesis remain exhaustive. Full addressed-machine bit time still requires the remaining representation, tree parsing, storage and execution costs.

The executable fixture checks a complete positive certificate, a false factor claim, a malformed graph, and a truncated certificate. It also runs certificate generation from the literal positive and zero-weight source graphs and verifies both generated wires with exact suffix readback.
