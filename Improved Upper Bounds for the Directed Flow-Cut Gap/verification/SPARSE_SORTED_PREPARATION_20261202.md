# Skip absent pairs and empty blocks in sorted preparation

`ZeroQuotaWeights.largest_filter` shows that discarding zero weights
preserves every top-quota sum. The binary guard still checks the
original total and mandatory mask. It sends only actual nonmandatory
arc fractions to the sorter, and Lean bounds that list by the size
of the original arc set. The exact guard predicate is unchanged.

`UsedArcBlocks.reached_iff` identifies label blocks with an actual arc
tail. Blocks with no arcs contribute the empty cut at every slot.
Preparing only the reached blocks preserves guard acceptance and the
selected union. The same original-input result, program-level sampler
fee and unread tape are verified. The outer recorded charge reflects
the new preparation and its explicit scan and collection allowance.

In the original padded 22-vertex fixture at weight 7/5, the guard
accepts the local span at recorded charge 604,838 and refuses the ambient
span at 607,833. It builds the same 44 cuts in the accepted block at
1,283,410. The original-bitstring sampler now records 1,359,406,939.
It retains six consumed bits, suffix 1010 and the cut hitting demand 0→4.
Separate malformed-source and exhausted-tape cases retain their outcomes.
The original-factor fair-tape theorem still applies on accepted labels.
