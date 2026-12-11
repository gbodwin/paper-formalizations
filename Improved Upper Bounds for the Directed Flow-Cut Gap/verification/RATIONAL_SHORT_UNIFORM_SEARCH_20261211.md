# Executable short uniform families for rational edge weights

The search computes the original threshold demands, enumerates the valid
cuts on positive nonloop arcs and tests the families of lengths one through
m + 1, where m is the number of eligible arcs. It minimizes the maximum
ratio of edge frequency to original weight. The exact uniform-family
theorem supplies a witness at most twice the original universal factor.
The program compares rational ratios and does not evaluate that factor.

The candidate-family count is at most (m + 1) times (2 raised to n squared)
raised to m + 1. This is an exhaustive construction. It supplies no
efficient general factor algorithm, and it retains the arc count in the
family-size bound.

The literal sampler uses the existing bounded rejection rule. Lean
verifies the original-demand cuts, the exact failure probability, the
factor-two marginal bound, and suffix preservation under sufficient
tape. The native fixture checks an optimum among 39 families, the empty
case, both accepted two-bit words, bounded rejection, and malformed input.
