# Rational families and literal tape sampling in stable bands

The existing rational family builder preprocesses the weights and
computes an exact supported-instance factor by exhaustive search. Lean
bounds this processed factor by `efg(n,2W)`, where `W` is the original
total. The stable-band comparison bounds it further by `2 · efg(n,W)`.

On such a band, the executable builder has a nonempty family within
the existing vertex-count horizon. Each member cuts every original
threshold demand, and each edge has relative frequency at most
`16 · efg(n,W) · w(e)`. With the prescribed number of uniform input bits,
the literal tape sampler has the exact bounded-rejection probability
and the same upper bound on its unconditional edge marginal. The
existing tape theorem tracks the unread suffix and consumed-bit count.

The [executable fixture](RationalLargeBudgetEdgeFamilyDyadicSmoke.lean)
checks all 17 cuts and a single literal draw on a two-vertex graph with
one unit-length arc. It checks the consumed prefix and all four unread
bits.

The exact factor and weighted cut searches use exhaustive algorithms.
The dense exceptional bands and general efficient factor computation
remain open.
