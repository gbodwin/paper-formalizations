# Search with the computed binary positive-support cap

The guarded search passes the computed binary span directly to
the stored-distance comparison as a fraction with denominator one.
A common search accepts either this stored bound or the existing
natural bound. Lean proves equality with the rational optimized
positive-support search and derives its share of the clipped guard
using the exact total and the guard's original hypotheses.

The combined charge accounts for computing the binary cap and
searching the supplied corridor weights. Its width bound covers the
vertex indices, original weights, reweighted numerators and supplied
total, factor and multiplier. Upstream preparation of the corridor,
exact-factor generation and downstream cut-list construction are
separate. The native fixture checks acceptance at the exact path
boundary, rejection one below it, and unreachable-pair exclusion.
