# Charged control for the adaptive edge sampler

MeasuredPrecisionGap computes the precision with two binary cross-products,
saturating subtraction, binary ceiling division and an increment. Lean
proves equality with the rational ceiling formula for all nonnegative raw
rational inputs, including equal or decreasing endpoints. With common input
field bound 2^b, the precision has at most 2b+2 bits and the recorded charge
is polynomial in b.

MeasuredAdaptivePrecision applies this arithmetic to a packed budget
profile. The selected result agrees with the ordinary precision function
for every supplied profile. For a canonical profile the proved intrinsic
cutoff widths supply the record-width hypothesis.

MeasuredAdaptiveBudgetArithmetic visits the original adjacency and length
fields, sums only actual arc weights using binary rational operations, and
returns the raw result and its charge. It scales that result by (1+1/k)
with charged binary operations. The width and work bounds depend on the
decoded dimension and the supplied field widths.

MeasuredAdaptiveEdgeWire composes the paid original-frame parser, weight
sum, precision selector, scaling and original and scaled factor queries.
The final comparison uses charged addition and a binary comparison. The
complete optional draw and unread tape agree with the adaptive reference
on every source and tape. After a successful decode, the source length
bounds the input fields and the intrinsic profile width is polynomial in
the decoded dimension. Together they bound the recorded control work.
The table can be supplied precomputed. Below unit weight the wire uses
the singleton empty family without acquiring it.

The four fixtures check finite, equal and decreasing cutoffs, packed
selection, the actual original weight sum, and a literal original frame
with one demanded arc. The last fixture checks the original cut, exact
unread suffix, skipped catalogue access and parser-only refusal. Catalogue
construction, cut-family construction and its numerical horizon, and
complete structural addressed-machine bit time remain separate.
