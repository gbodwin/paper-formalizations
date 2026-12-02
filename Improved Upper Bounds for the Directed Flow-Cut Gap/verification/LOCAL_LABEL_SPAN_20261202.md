# Local path-length bounds for labeled surplus families

A simple path in a restricted label block has distinct arc tails, and each
tail has that block's label. Its edge count is therefore at most the number
of vertices with that label. `SurplusExcess.cuts_spec_within` uses this count
in the existing surplus inequality. The constructed local list and the
factor comparison still use the original ambient dimension.

The executable keeps the earlier below-unit and surplus checks. It also
tries original arc weights as candidate ceilings for the local path bound.
For accepted labelings, the shared builder gives a `2n`-slot uniform family
that meets all original threshold demands and has arc marginals at most
`8 * efg(n,W) * w(e)` at the original total `W`.

The fixture uses a five-vertex label class at ambient `n=22` and total weight
`7/5`. The ambient path bound refuses every tested candidate ceiling. The
five-vertex count makes a ceiling of `3/20` pass exactly at `3/4`. The indexed
draw returns the original demanded cut and retains suffix `1010`.
The result requires supplied labels and an accepted guard. Its candidate
ceiling scan and broader addressed-machine bit time remain separate.
