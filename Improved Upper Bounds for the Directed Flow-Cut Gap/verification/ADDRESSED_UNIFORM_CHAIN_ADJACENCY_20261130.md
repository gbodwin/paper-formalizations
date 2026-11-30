# Addressed uniform-chain adjacency

The uniform-chain builder packs the input adjacency in an addressed trie and supplies the reached cells to the existing chain construction. Lean proves equality of the complete chain, including clone coordinates, weights, unit prices, cutoff level and reference work. The count and clone-label readers still use the retained typed representations.

`PaidVertexRounding.runnerUsingMeasuredPreparation_builder_refines` transfers the optional cut observation across chain builders that return the same chain. The dimension bound on the reached clone arrays bounds the additional work even if the cutoff rejects its tape. The original vertex and edge formats retain their entire optional outputs and unread suffixes, and the recorded-work polynomial includes the actual addressed adjacency cost.

The focused chain tests cover a self-loop's successor and wraparound arcs, multibit counts, and a dropped parent with zero copies. Separate fixtures check both positive-price original inputs and parser-only rejection. The positive native cases use the deterministic cutoff fallback at their dimensions.
