# Charged search for a bounded positive-support path

For supplied original and reweighted corridor weights, the search
builds one stored distance table at the original weights and another
at the binary zero or one costs of the reweighted arcs. It uses exact
binary comparisons for the original threshold and the natural cap,
and rejects unreachable support entries. Lean proves that the
Boolean result agrees with the earlier positive-support search
for every encoded input.

The component charge bounds the numerator scans, both binary distance
tables, the cap encoding, the exact comparisons, and the tabulated
storage operations. The budget uses a stored width covering the
vertex indices and original weights and the scanned reweighted
numerators. The cost model still requires a concrete address-width
realization. Computing the supplied corridor weights and the exact
factor, and returning a full cut list, are outside this component
budget. The executable fixture exercises caps, reachability and
the component budget on finite supplied graph instances.
