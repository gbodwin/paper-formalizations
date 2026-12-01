# Guarded rational edge family on an original input frame

Let `W` be the total weight of the actual arcs and let `α = efg(n,W)`.
The normalized demand threshold is one. The graph frame stores rational
lengths and requires an empty explicit-demand list because the sampler derives
every demand from the original weighted distances.

`RationalLargeBudgetEdgeFamily.family_at_original_factor` constructs an
ordered family for positive `n` and `α` when
`Wμα ≥ n(n−1)` for a positive integer `μ`. Every member is an original
threshold cut with marginal at most `8μαw(e)`. It drops tiny lengths and
doubles the remaining ones, computes the least integer factor of the modified
instance, and uses the exact priced-cut oracle. The family uses the horizon
`2n·size(ceil(n(2W+n)))+1` at the original weight. The zero-factor case of
the underlying construction provides the singleton empty cut.

`RationalGuardedLargeBudgetEdgeFamily.useLargeBudget` tests a lower bound on
`α` using the input size, rational weight and existing two-, three- and
four-vertex gap examples. When the guard passes,
`family_when_selected` proves the vertex-count horizon with `μ=1`.
Otherwise the sampler uses the existing original-weight family. The fallback
can have an arc-count horizon. `family_spec` gives the same
`8αw(e)` bound and original demand validity across both cases.

`RationalGuardedLargeBudgetEdgeWire.draw_used` bounds the used bits by the
prescribed trial count times the bit width of a list index. If the literal
tape has that many bits, the result carries the exact suffix. The nested
option distinguishes parser rejection, tape exhaustion, and exhausted
rejection trials. `draw_valid` proves that every successful draw hits the
original threshold demands.
`draw_law` uses a valid parse, positive vertex count and the prescribed
finite fair tape to give the exact bounded-rejection failure probability
and the marginal bound. The exact instance factor and priced-cut
enumerations remain exhaustive in the general case. The paper's polynomial
family construction assumes a polynomial-time priced-cut oracle.

The executable fixture uses one actual arc on two vertices. The weight-two
frame takes the guarded branch and produces 17 cuts. The weight-one frame
takes the fallback and produces 21 cuts. Each draw returns the required arc
and leaves the same four unread bits. Zero trials retain the parsed frame
and the entire tape. Malformed frames and frames with explicit demands
are rejected. [Original-frame fixture](GuardedLargeBudgetEdgeWireSmoke.lean)
