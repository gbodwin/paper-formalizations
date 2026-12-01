# Near-unit edge sampling and shared solver width

## Original near-unit budgets

Let `W` be the sum of actual arc weights. At positive dimension the budget
condition is `1 ≤ W` and `n(W−1) ≤ 1/2`. Any arc of weight greater than
`W−1` belongs to every simple path for a reachable threshold-one demand.
Omitting it would leave less than one available along the path. A witness
path has at most `n` arcs, so the combined path weight from the remaining
arcs is at most `1/2`. The mandatory arcs on the witness therefore carry
at least half a unit of weight.

`RationalNearUnitEdgeFamily.cuts_spec` chooses the empty cut when it is
valid. Otherwise it repeats each mandatory singleton arc cut
`floor(4n·w(e))` times in the original pair order. The quotas sum to at
least `n` and at most `4n+2`. Uniform sampling has deletion marginals at
most `4w(e)`. For `n≥2` the exact original factor is at least one, so the
family also satisfies the bound `4 efg(n,W) w(e)`. This construction uses
the original total and needs only the empty-cut check and quotas. The
unrestricted dense case at the original factor remains open.

The original graph frame requires an empty explicit-demand field and
derives threshold-one demands. The budget guard checks the displayed
interval. The finite fair-tape law gives bounded-rejection failure
probability, the same marginal bound and exact unread bits when the tape
is long enough. Complete deterministic bit time is still open.
The native fixture exercises `W=9/8` at the exact four-vertex boundary,
with a reachable demand and two arcs exactly at the surplus cutoff.
It also checks the dense empty-cut branch and budget rejection.
[Near-unit fixture](RationalNearUnitEdgeWireSmoke.lean)

## Shared comparison width

After a successful original input preparation, the vertex and edge entry
points compute the source-based comparison shape once. The same field
width `source.length + 1` goes to the two reached solver modes and to the
final price comparison. The full optional result, literal unread tape and
recorded work agree for every source and tape with the earlier projected
entries. Malformed input retains the original parser charge.

The earlier cut-validity theorem applies with a valid parse, feasible
fractional comparator and sufficient tape. The fair-tape price bound
also uses positive exponent slack. The recorded-work polynomial
continues to use source length plus numerical confidence.
The executable test checks the exact ledger values recorded for the
corresponding earlier projected entries.
[Original-input fixture](AddressedSharedProjectionControlsSmoke.lean) · [Validity assumptions](ORIGINAL_PROJECTION_AND_RESIDUAL_BUDGET_20261201.md)
