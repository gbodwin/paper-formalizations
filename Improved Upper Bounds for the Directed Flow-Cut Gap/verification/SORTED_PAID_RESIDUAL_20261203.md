# Sorted residual sampling after paying original arcs

For at least four vertices and an original total strictly above one,
the exact original edge factor is at least two. Each actual arc of
length at least 1/16 can therefore be included in every cut at the
target marginal coefficient of eight times the original factor.

The guard removes those arcs, derives the weak-component labels of
the residual graph, and checks the sorted block guard. Under that
check, `SortedHeavyResidual.cuts_spec` verifies a family of exactly
2n indexed cuts. Every supported cut separates the original threshold-one
demands. Its edge marginals are bounded by eight times the original factor
at the original total times each original arc length. The proof applies
to arbitrary nonnegative residual lengths represented by the typed
rational input.

`SortedHeavyResidual.literal` gives an exact unread suffix via
`tape.drop used` when the tape covers the prescribed number of trials.
`SortedHeavyResidual.valid` proves that a returned cut is valid.
`SortedHeavyResidual.original_fair` proves the bounded-rejection probability
and unconditional marginal on the prescribed finite fair tape for an
encoded original graph. The original frame requires an empty explicit
demand field.

The executable fixture has thirteen vertices, with a twelve-arc path of
total weight 9/8. The unmodified sorted guard refuses the graph and the
earlier 1/8 cutoff pays for zero arcs. The checked 1/16 residual branch
returns all twelve path arcs after consuming five bits and leaves 1010
unread.

The result is conditional on the residual guard. It does not supply a
vertex-near-linear original-factor uniform family for every dense graph,
an efficient general exact-factor procedure, or complete addressed-machine
bit time.
