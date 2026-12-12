# Addressed selection of a stored residual cut

## Which result is computed

StoredResidualWire.draw accepts exactly the source and tape used by
BinaryResidualDraw.draw. It uses ForwardFactorScan.solve without a supplied
factor or cut oracle. It builds every candidate's paid-union output frame
once without a suffix. The binary sampler then selects a stored word, and a
charged copy of its prefix restores the unread tape. Repeated words occupy
distinct positions. The previous lazy emission path remains available.

StoredResidualLaw.unchanged is bit-for-bit equality of the optional output
on every source and tape. This covers short tapes, bounded rejection with
default and malformed input. For a parsed rational graph and a tape of at
least ForwardFactorDraw.bitsNeeded bits, draw_enough gives an integral
threshold cut contained in the actual graph edges, with the exact remaining
suffix. On the fair tape of that length, fair_marginal bounds the inclusion
probability of each arc e by 80 f w(e), where f is efg at the original
total weight. The default is included.

## Lookup and charge

StoredFamilyProgram uses 64 slots. It calls the zero test and binary
predecessor on a possibly padded little-endian index. At each nonzero index
it advances one tail link, and at zero it returns the head reference.
StoredFamilyTrace.access proves at most (i+1)(28 b+41) instructions and
(i+1)(3 b+5) new logical cells for valid index i of physical width b.
StoredFamilyMachine.terminal also pays for the final halt attempt.
StoredFamilyAddressed.realize accounts for the guarded run and bounds the
physical records and address extent. Lookup itself requests no tape bits.

For m words with D digits in total and a key of b bits, StoredWordFamily
prepares exactly 2+2m+2D+2b logical cells. The machine has one additional
active control record. StoredFamilyQuery.query_spec proves a literal
import, guarded execution and addressed word read for every in-bounds
key, with no supplied heap invariant. StoredFamilyPolynomial.polynomial
bounds the recorded operations by one polynomial in m+D+b. Fuel limits
use the sizes of the supplied data. The theorem makes no claim about
out-of-bounds keys. The rejection sampler's default and accepted keys
are always in bounds.

StoredFamilyDraw.draw_polynomial covers the draw on a nonempty word list.
StoredResidualLength.bounds obtains a source-polynomial bound on row count
from the list charge of the comparison sampler at the same list. This
comparison is used only for length. StoredResidualCost.draw_bound keeps the
actual forward search term 2^exponent times perTree, with an additive
polynomial covering the new representation and query. The support and
logarithmic-support specializations are draw_support and draw_log.

## Evidence and scope

StoredFamilySeekSmoke checks nine positions at four padding widths on the
binary reference interpreter, including duplicate and empty words. Three
paid-union frames are checked against direct emission. Empty input families,
malformed graphs and exhaustion after rejection are checked separately.
The default draw on a singleton containing an empty payload runs the actual
addressed import, execution and readback. These are executable tests.
The arbitrary-input statements above are Lean theorems.

The lookup is an addressed subroutine. List preparation, binary counting,
bounded rejection, prefix copying and graph search use their own cost
models. This does not compile the entire solver to one machine, bound
elapsed host time, compute the exact general gap efficiently, or establish
a vertex-near-linear uniform original-budget list for all dense graphs.
