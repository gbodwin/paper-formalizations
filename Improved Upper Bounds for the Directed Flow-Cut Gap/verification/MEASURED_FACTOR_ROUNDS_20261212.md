# Measured setup and round count

Each reached trial of the [row-prepared sampler](ROW_PREPARED_SEARCH_20261212.md)
uses binary products to obtain k = am, N = nk and b = 5a and derives
the stored field bound from the bit length of k. It computes the
shared cutoff 1/(n(k+1)) and scale (k+1)/k. Cells at or below the
cutoff become zero. Every retained product is normalized by the
binary Euclidean algorithm and encoded. The theorem
`MeasuredClippedWeights.run_eq` gives the exact stored weight matrix,
including the output representation.

The mass W' for pricing rounds sums the original weights of just the
arcs in the prepared corridor. The measured binary count is

    2 ceil(N/b) · bitlength(ceil(N(2W'+N))) + 1.

The executable uses the resulting number of iterations in the same
trial. `MeasuredRoundDraw.draw_charge` identifies the extra charge
with the sum of the reached preparations. The draw keeps the full
optional output for every source and tape and the same original cut,
suffix and fair marginal guarantees. The extra charge is polynomial
in source length, including for the full adaptive scan. The previous
exponential dependence on positive light support remains.

Native checks cover a nonintegral round quotient, zero arguments,
a padded exact-cutoff input, canonical zero and reduced products,
and the complete two-vertex shortcut output with its exact additional
fee. No nonempty integrated search tree is inferred from this test.

These are bounds for the recorded operations. They exclude remaining
host interfaces and structural operations such as the factor-to-bits
conversion for corridor preparation, heavy-arc extraction, set unions
and full addressed-machine time.
