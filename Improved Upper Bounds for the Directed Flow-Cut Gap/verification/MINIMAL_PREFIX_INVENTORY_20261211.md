# Exact pruning from feasible prefixes

A selected prefix that already hits all original demands can have at most one minimal completion. Its strict supersets still contain a feasible proper subset. The traversal checks restoration only on the prefix itself. A rejected full completion still prunes the opposite end of the search. At the final edge the known prefix and completion outcomes determine both choices. This avoids repeating a corridor check of either mask.

`MinimalInventoryPruning.visit_value` gives the ordered reference equality. `MachinePrunedMaskFeasibility.buildMinimal_value` proves the packed mask construction has the same exact ordered output. `buildMinimal_paid` bounds the recorded checks, checked positions, mask patches, output concatenation and supplied restoration costs. The graph routes still construct exactly the prior minimal inventory, factor and ordered cuts. The ledger permits exponential worst-case work.

In the checked native fixtures, the forced-arc graph improves from 561,294,552 to 417,804,320 recorded units and the directed path improves from 143,930,022 to 107,780,762 units. The padded triangle still selects factor 2 with exactly two unchanged trials, and its recorded setup drops from 302,579,600 to 264,435,571. One processed specimen and a single-candidate specimen record slightly more work. The typed fallback still produces the same 43 ordinary and 31 processed cuts. The literal example checks the short route with 63 unread bits and zero fallback work.

Efficient general exact-factor computation, complete addressed-machine bit time, and the unrestricted dense vertex-near-linear uniform horizon at the original factor remain open.
