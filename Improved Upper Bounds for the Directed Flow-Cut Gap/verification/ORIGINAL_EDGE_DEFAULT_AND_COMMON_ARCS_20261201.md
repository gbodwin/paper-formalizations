# Bounded original edge draws and common-arc quotas

`DefaultFamilySampler` draws from a nonempty ordered list. With `M` entries
it uses `width M` trials of `width M` bits each. When every trial rejects,
it returns the first entry and records that choice in its default flag. On
enough tape it always returns a member of the list and the exact unread
suffix. A missing input bit can still prevent the draw from completing.

Under a fair tape of the declared length, any event with zero uniform
probability still has probability zero. Any other event has uniform probability
at least `1 / M`. The bounded-rejection error is at most `1 / M`, so the actual
probability is at most twice the uniform probability. This proof applies to
the original-frame draw in `RationalOriginalEdgeDefaultDraw`. On any decoded
graph with sufficient tape it returns a valid original cut, with deletion
marginals at most `16 * w(e) * efg(n, W)` under the fair-tape law. Here `W` is
the original total. The earlier entry samples uniformly conditional on a
successful bounded draw and accounts for the work reached on its tape.

`RationalMandatoryQuotaFamily` checks positive arcs individually against each
original threshold demand. If the arcs that pass carry at least half a unit
in total, normalizing their weights gives a unit-budget instance whose
threshold demands include the original ones. The quota construction then
gives at most `2 * n` cuts with deletion marginals at most `4 * w(e)`. For
`2 ≤ n` and `1 ≤ W` this is at most `4 * w(e) * efg(n, W)` at the original
total. The executable selector checks both conditions before testing the
common-arc mass. The example at `W = 17 / 10` uses three common arcs and
yields twelve ordered quota cuts. A single half-weight arc fails the
original-factor guard.

The default draw counts literal random bits once the family is available.
Complete addressed-machine bit time, general efficient factor evaluation,
and vertex-near-linear families for unrestricted dense graphs remain open.
