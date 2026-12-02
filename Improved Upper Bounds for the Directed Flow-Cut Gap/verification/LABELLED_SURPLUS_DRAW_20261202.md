# Checked labeled surplus sampler

For a positive vertex count and a typed rational graph, supply a finite label
for each vertex. `LabelledSurplusDraw.check` checks that the endpoints of each
actual arc have the same label. It also checks that each label block has actual
weight below one or satisfies the refined surplus-family guard. The adjacency
check certifies that every simple threshold path stays in one block and that
each positive arc belongs to at most one block.

`RefinedSurplusBlocks.build` constructs the actual indexed family from the
singleton empty family on each below-unit block and the normalized quota list
on each accepted surplus block. It repeats and truncates the local lists to a
shared length of `2n` and unions the cuts at each index. The existing existential
surplus-block theorem uses this same constructor.

`LabelledSurplusDraw.draw_valid` proves that any returned cut contains only
original arcs and meets all original threshold-one demands.
`LabelledSurplusDraw.draw_used` bounds literal consumption by the number of
trials times the bit width of `2n` when the supplied tape is long enough, and
identifies the exact unread suffix. `LabelledSurplusDraw.draw_law` proves the
exact bounded-rejection probability on a fair tape and bounds the
unconditional inclusion probability of an arc by `8 * efg(n,W) * w(e)`,
where `W` is the original actual weight. Invalid label certificates, literal
exhaustion, and bounded rejection give distinct outcomes.

The executable samples an index first and constructs only the selected union.
The local index is the selected slot modulo the local list length. Lean proves
that this lookup exactly matches the earlier repeat-and-truncate list, and
that the index sampler agrees with drawing from the fully enumerated family.
The result, sampler fee and tape suffix agree for every literal tape.

The executable fixture exercises two dense components at original weight
`12/5`, a selected cut, both refusal modes, exhaustion, and the empty family. The theorem assumes
an accepted labeling and sufficient fair bits for its probability conclusion.
Complete addressed-machine bit time and a vertex-near-linear family at the
original factor for unrestricted dense inputs remain open.
