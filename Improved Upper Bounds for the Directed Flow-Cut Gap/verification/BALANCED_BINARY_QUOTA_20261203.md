# Balanced binary quota preparation

`BalancedQuotaSum.value_width` proves that balanced addition gives the
exact rational sum and bounds the stored numerator and denominator widths.
`BalancedQuotaSum.paid` bounds recorded work by
`16384 * (width + 3)^2 * max(1, count)^2`. The width estimate uses the
stored input bit lengths, including any padding.

`BinaryLargestQuota.balanced_spec` composes that addition bound with the
stable sorting bound. `MeasuredSortedQuota.run_spec_balanced` uses the
original arc count for both list stages and proves the same sorted predicate
under the existing input-width and span hypotheses. `MeasuredSortedBlock.prepare_spec_balanced`
returns the same optional ordered normalized cuts as the original preparation.
The automatic wire continues to use its existing preparation.

The native test compares the ordered outputs on the padded 22-vertex graph.
Both preparations produce 44 cuts. On the separate 64-fraction input, both
sums give 48/5. The balanced path records 625,274 units and the sequential
path records 1,029,546. The original-graph scan and complete addressed-machine
bit time are separate obligations.
