# A tunable rational edge sampler on original input bits

The executable sampler uses the [exact rational budget profile](EXACT_RATIONAL_BUDGET_PROFILE_20261202.md)
at the original total weight `W` and at `((k+1)/k)W`. It requires positive
integer `k` and a valid decoded graph of positive dimension. Below unit weight
it returns a family containing one empty cut without consulting the profile.
At or above one, it accepts exactly when the scaled factor is at most twice
the original factor, provided the catalogue is the exact profile for that
dimension. For `n ≥ 2`, the [critical window theorem](CRITICAL_BUDGET_WINDOWS_20261202.md)
ensures this entry accepts every valid input outside the listed windows.

`RationalTunableEdgeFamily.family_spec` verifies the actual rational
construction. It drops weights at most `1/(n(k+1))`, scales each retained
weight by `(k+1)/k`, and runs the existing floored multiplicative-weights
recurrence with the exhaustive rational cut oracle. The positive floor is
`1/(nk)`. The number of cuts is at most `RationalWeakFamily.edgeRounds (n*k) W`,
computed using the bit length of `⌈nk(2W+nk)⌉`. The original total sums
weights on present arcs.

`RationalTunableEdgeWire.draw_valid` proves that every returned cut meets the
original threshold demands. `draw_used` binds the consumed prefix and unread
suffix. With the prescribed number of independent fair bits, `draw_law`
proves the bounded-rejection failure probability and bounds the unconditional
edge deletion marginal by `16 · efg(n,W) · w(e)`, using actual arc weights.

`MeasuredTunableEdgeWire.draw_value` preserves the entire optional result of
the rational wire on any source and tape when its supplied catalogue is packed.
The two packed queries use a combined recorded comparison fee bounded by
`2 · (1 + (n-1) · (8192 · (b+3)^2 + 3))` when both queried rational values
and every finite record have numerator and denominator at most `2^b`.
The fee is zero on malformed inputs, below-unit budgets, and zero precision.
The original-frame entries defer calling the catalogue function until after
validation, the precision check, and the below-unit shortcut. The fixtures
use trace-on-access catalogues to check that the call is skipped.

The profile still takes exhaustive preprocessing. The ledger here covers
factor queries. Constructing the family, executing the general cut oracle,
and the remaining addressed-machine work have separate complexity obligations.
The three fixtures exercise an actual one-arc graph, a below-unit original
weight whose scaled weight reaches one, and a literal draw with a nonempty
unread suffix. They use supplied profile records.
