# Counting, bounded rejection and selection in a single addressed run

For every nonempty list of binary words and every finite tape,
`FusedFamilyDraw.draw_spec` proves exact agreement with the selected word
and unused tape of `MeasuredDefaultFamilySampler.draw`. Both fail on
exactly the same short tapes. The output interface drops the internal
default flag and consumed count. The graph wrapper checks for an empty
family before dispatch.

## The machine

The packed family is imported once. Starting at label 102, the 169-slot
program saves the root across a single length call. The binary count of
m rows, with b digits, provides both the numerical rejection bound and a
linked sequence of b trials. The 78-slot draw uses that sequence directly,
including the default to position zero. The 64-slot lookup receives the
drawn index and the original family. The run halts at label 168 with a
pointer to the chosen payload. The addressed reader follows that pointer
in the same store. A guarded execution checks for exhausted input, charging
the run even if the underlying raw trace used padding.

For the successful reference instructions, `FusedFamilyTrace.trace` gives

    21 m + 5 + (instructionBound b b + 2) + m (28 b + 41).

The driver uses the looser packed-size bound with both arguments replaced
by the initial heap size N. This fuel includes no advance knowledge of m,
the trial limit or the chosen index. `FusedFamilyPolynomial.polynomial`
bounds the separately recorded preparation, import, addressed execution,
terminal check and word read by a polynomial in m plus total payload
length, independently of tape length.

## From graphs to output

`FusedResidualLaw.unchanged` proves equality of optional bytes with
`BinaryResidualDraw.draw` for all source and tape pairs. A malformed
source gives no frame. For parsed rational graphs and sufficient tape
there is an integral edge cut on actual arcs and an exact unused suffix.
For a uniform tape of the prescribed length the inclusion probability is
at most 80 f w(e), with f = efg(n,W) at the original total. The bound
on recorded operations retains the exponential support term and is
polynomial for support at most k log₂(source length + 1) for fixed k.

The smoke test executes the guarded binary reference program on all 127
tapes through six bits for three distinct words, 30 further cases including
carries and repeated words, and all 16 four-bit prefixes with an extra
suffix for three paid cut frames. It checks the graph wrapper on malformed
input and the empty-family branch. The addressed execution on nonempty
families is justified by the Lean simulation and readback proofs.

Graph search, frame construction, initial packing and final suffix assembly
retain separate operation counts. A complete addressed-machine bit-time
bound for the solver, efficient general exact-factor computation and an
unrestricted near-linear uniform list at the original total remain open.
