# Source-length polynomial for the recorded literal guard

Lean constructs a fixed polynomial in the sum of the graph-frame,
factor and multiplier bit lengths. Its value bounds the full
recorded fee of the row-addressed literal guard on every input,
including a malformed frame and every reached acceptance or
refusal branch.

The proof derives the size of the decoded graph from the literal
frame length and bounds the actual arc count by the square of
that size. It shares the existing distance-table budget. The
polynomial includes the parser, original mass computation,
binary controls, all reached corridor and support computations,
and the row-bank access model.

The result bounds the guard's recorded work at a supplied
factor and multiplier. Exact factor computation, cut-family
synthesis and the full concrete addressed-machine running time
remain separate obligations.
