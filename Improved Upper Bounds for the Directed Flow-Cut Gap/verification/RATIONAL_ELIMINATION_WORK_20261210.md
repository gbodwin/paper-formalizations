# Exact fallback elimination work

`solveCounted` in `RationalFourierMotzkin.lean` returns the same optional
rational vector as `solve`. It stores the sign partition and evaluated
endpoint coefficients of each projected system once. Its ledger counts
modeled rational operations and cell operations. The recurrence in
`solveBudget` allows up to `m + m²` rows after projecting a system with `m` rows.

`RationalEliminationScalarBounds.lean` bounds absolute numerators and
denominators of normalized rational results. `solveCounted_bounded` lifts
these bounds through the row projections and back-substitution to a returned
point. `supportedEliminationWitness_bounded` applies that result to a
counterprice at an individual feasible trial of the exact-factor solver.

`leastSupportedWithEliminationWork` returns the reference integer factor,
the same number of bisection trials, and the accumulated elimination fee.
Inclusion-minimal cut constraints can be recognized by checking the effect
of restoring one arc at a time. The optimized construction preserves the
complete ordered list of minimal cuts. The bound on the number of these
restoration checks is `n² · 2^(n²)`.

`RationalEliminationFamilyDispatch.cuts` preserves the ordered cut history
for the original and processed factor branches. The measured literal draw
attaches the elimination fee separately and preserves the previous frame
and work counters. Accepted short routes have a zero elimination fee.

The elimination fee starts with each prepared trial system. Constructing
the positive support, checking original threshold demands, preparing trial
rows, computing priced cuts, and building the complete family have separate
costs. The magnitude bounds apply to normalized rational values. A bound
on addressed-machine bit time for the full algorithm and a polynomial-time
algorithm for the general exact instance factor remain open.
