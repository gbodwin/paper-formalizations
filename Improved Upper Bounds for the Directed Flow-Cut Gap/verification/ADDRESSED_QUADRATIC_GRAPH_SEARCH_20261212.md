# Run the charged optimized guard from graph fields

The guard derives the vertex word from the graph dimension and sums
the exact fractions on actual arcs with the checked quota mass routine.
It checks the vertex, factor, multiplier, unit-budget and positive-span
conditions using binary primitives, then runs the charged corridor and
positive-support search when the conditions hold. The span calculation is
charged at the admissibility test and again inside the support search.

Lean proves equality to the rational optimized guard under the stored
width condition. The budget covers the reached tests, mass, preparation
and search in the recorded-work model. The mass term uses the actual
number of arcs. A native fixture exercises the zero-factor, below-unit,
zero-span and empty-corridor paths and compares their reached charges.

The guard uses a supplied factor and yields a Boolean result. Factor
evaluation, cut synthesis and concrete addressed-machine realization
remain separate.
