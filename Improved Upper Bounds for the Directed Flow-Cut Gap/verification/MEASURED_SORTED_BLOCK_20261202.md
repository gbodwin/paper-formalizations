# Measured sorted quota preparation for a label block

`BinaryLargestQuota.stored` bounds the actual output numerator and
denominator lengths by the number of reached summands times the input
width plus the allowance for rational addition. `MeasuredSortedQuota.run_spec`
extends the binary list test to the original graph fields at a supplied
span bounded by the graph order. It checks the total and mandatory mask,
collects the nonmandatory fractions, computes the live quota, and compares
the binary sum with 3/4. Its result is equivalent to the rational sorted
surplus predicate. The recorded budget contains the actual arithmetic
fees plus a stated allowance for collection and layout.

`MeasuredSortedBlock.prepare_spec` composes that check with the existing
measured construction of the normalized quota list. Accepted blocks
produce the same list, of length at most twice the ambient graph order.
In the graph fixture the local span accepts at recorded charge 754,611,
the ambient span refuses at 759,001, and the reached block emits 44 cuts
containing the demanded arc at 1,433,183. The fixture uses padded binary
fields and original total weight 7/5.

`TightLabelSpan.path_span` separately shows that a compatible label
class contains every vertex of each nonempty restricted path, including
the final vertex. The arc bound is therefore the class cardinality
minus one. Zero-arc paths satisfy the bound by saturation. The measured
block entry above uses the earlier class-cardinality span. The
whole-sampler tape execution and a complete addressed-machine bit-time
bound are separate obligations.
