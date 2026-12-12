# Cache zero and one charges for positive support

The compiled positive-support check materializes a table of
positive flags from the encoded reweighted numerators. Each
stored numerator is checked once. The integer relaxation reads
its zero or one arc cost from that table.

Lean proves equality of the cached and original costs on every
pair, then uses a compiler equality for the complete Boolean
check. The logical check specification and accepted literal
cut-list results stay the same. The native support fixture and
the optimized 41-arc unit-budget guard both pass with this
refinement. Complete addressed-machine runtime remains open.
