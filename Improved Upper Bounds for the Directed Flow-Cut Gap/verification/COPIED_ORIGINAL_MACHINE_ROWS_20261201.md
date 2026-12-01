# Copied original inputs with machine row comparisons

The cached fractional entries feed the machine cover and sample row
operations for both original-input solvers. The accepted packet carries
the same parsed data and full fractional plan as the reference entry.
Both reached rounding modes and the final price comparison use the
same field width computed from the original source string. The edge
comparison uses the row-count cap `s² + 2s`, where `s` is the source
length in bits.

Lean proves equality of the complete optional result on every literal
input and tape. The exact charge equation substitutes the new entry
charge into the existing shared-control computation. The recorded-work
bound is polynomial in source length plus numerical confidence. The
existing valid-parse, feasible-comparator and fair-tape conditions
govern the inherited correctness and probability guarantees.

The combined computation still mixes addressed machine charges with
modeled representation operations. The full structural bit-time bound
remains open.

[Machine row original-input fixtures](CopiedMachineRowsSmoke.lean)
