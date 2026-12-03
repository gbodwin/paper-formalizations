# Checked binary reads for sorted quota preparation

The typed sorted guard has a checked binary variant. Within that guard,
the original-total scan, mandatory-mask inspection and count, and retained
arc collection use `BinaryVectorAccess.readMatrix`. Its recorded charge
includes encoding, checking, and decoding both indices, which are already
typed `Fin` values. The optional block path calls this guard from the
existing block assembly, normalization, and quota construction. Those
outer operations use their existing work bounds.

- `CheckedQuotaArcReads.run_spec` proves the exact ordered retained arc
  fields and bounds the reads by an ambient (n^2) scan. Weight reads occur
  on actual retained arcs.
- `CheckedQuotaMass.run_spec` computes the original total and bounds the
  stored result. Balanced addition uses a work bound in the actual arc count.
- `MeasuredMandatoryMask.scan_checked_spec` and
  `PaidMaskCount.run_checked_spec` prove the mask and its binary cardinality
  with separately bounded read charges.
- `MeasuredSortedQuota.run_spec_checked_balanced` connects the measured
  implementation to the sorted surplus predicate for `span ≤ n`,
  positive field width, `n.size ≤ width`, and bounded stored weight fields.
- `MeasuredSortedBlock.prepare_spec_checked_balanced` gives the same
  optional ordered normalized family under the checked guard. The existing
  automatic wire uses its original variant.

The native padded 22-vertex case accepts the local span, refuses the ambient
span, and returns the same 44 ordered cuts as the prior balanced variant.
The measured local guard charge is 4,514,113, the refused ambient guard
charge is 4,517,051, and the local block preparation charge is 5,192,685.
A separate fixture preserves an actual zero-weight arc, ignores positive
stored fields at two absent positions, and computes exactly 1/5 as the
original mass.

The index checks use the retained vector model. The whole original-input
addressed-machine bit-time bound remains open.
