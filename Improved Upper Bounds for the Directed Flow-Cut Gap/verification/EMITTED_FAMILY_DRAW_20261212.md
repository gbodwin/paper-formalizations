# From a self-delimited family to the selected cut bytes

## What is verified

For a nonempty list of binary words, write a 1 before each row and a 0
after the list. In each row write a 1 before every data bit and a 0 at
the end. Empty words, repeated rows and padding are allowed. With m rows
and L payload bits, the prefix has exactly 2(m+L)+1 bits. The sampler
source is this prefix followed by the sampling tape. The graph wrapper
checks the empty-list branch before starting the machine.

`StreamFamilyAddressed.dispatch_spec` starts with empty logical memory
and the fixed physical cache setup. The only inputs are the source and
a size bound N at least the prefix length. `StreamFamilyDraw.draw`
constructs the prefix with the original tape as a shared tail. It uses
the measured construction count, exactly four times the prefix length,
for N. There is no supplied row count, trial count, index or heap pointer.

1. A recursive reader consumes every marker and data bit with actual
   request instructions. It constructs the ordered family in the heap.
   The entry call, reader and handoff take exactly 6L + 13m + 8 successful
   instructions and the reader allocates 3L + 4m + 2 logical cells.
2. The [count, rejection and lookup program](FUSED_FAMILY_DRAW_20261212.md)
   runs on this heap. The binary count also supplies the trial spine.
   Its displayed instruction estimate is an upper bound.
3. The old halt transfers the selected address to an output loop.
   A word of length k takes 4k + 2 more successful instructions including
   the transfer and final branch. Each bit produces a literal emit event.
   The combined program has 208 slots and halts at label 207.
4. The guard traverses the recorded events once. It checks that the
   source covered all requests, including the prefix. It constructs
   the output from emitted bits with the final physical suffix as tail.
   A short sampling tape returns no output, even if the raw machine
   continued with padded bits. All recorded work is charged in that case.

The intermediate 174-slot program proves the output loop first with a
packed family import. The final 208-slot program starts with no imported
family. `StreamFamilyTrace.terminal` proves its full event sequence and
halt. `StreamFamilyPolynomial.polynomial` bounds recorded work by a
polynomial in m+L, independently of the length of the sampling tape.

## Graph wrapper and limitations

`StreamResidualLaw.unchanged` gives exactly the optional bytes of
`BinaryResidualDraw.draw` for every graph source and tape. A malformed
graph source gives no output. Every sufficient tape on a parsed rational
graph gives an integral cut on actual arcs with the exact unused suffix.
For a uniform tape of the prescribed length, the probability of including
an arc e is at most 80 f w(e), with f = efg(n,W) at the original total.

Graph search, paid-mask construction and writing the family prefix are
separate from the 208-slot run. The graph bound on recorded operations
has an exponential support term and is polynomial at logarithmic support.
No behavior is claimed for arbitrary malformed family prefixes supplied
directly to the machine. The wrapper always builds well-formed prefixes.
A complete bit-time analysis on an addressed machine for the whole solver,
efficient general exact-factor computation and an unrestricted near-linear
uniform edge list at the original factor remain open.

The executable fixture records actual binary reference steps starting
from the empty heap. It checks exact requests and emissions, consumed
prefix and suffix, guarded bytes, restored stack and halt for 127 tapes
of up to six bits, 20 boundary cases and 16 paid-mask examples. It also
checks the two empty branches. Physical execution is certified by the
Lean simulation. This fixture does not benchmark the physical cache.
