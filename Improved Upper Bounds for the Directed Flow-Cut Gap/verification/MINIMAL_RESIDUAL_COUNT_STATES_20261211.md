# Remove dominated cuts from each residual component inventory

A component's inventory keeps only inclusion-minimal admissible cuts.
Lean proves that every original candidate contains a retained one.
Replacing each cut by one of those subsets preserves length and lowers
each arc's count weakly. It also preserves original component demand
validity through membership in the original candidate inventory.

For a fixed component length, the measured trie route now minimizes
the same original rational score against the entire original inventory.
Its retained-family output can use a different representative at an
equal score. Aligned cuts still meet every original demand and the
factor-two marginal bound at the original factor and weights.

The trie work formula uses the number of retained candidate cuts. Its
ledger applies after the subset filter. Generating the original inventory,
testing proper subsets, scoring, alignment and complete physical bit time
have separate costs. A large component can still have exponentially many
inclusion-minimal cuts.

The native chain keeps three of seven candidate cuts, emits four original
cuts with optimum ratio 3/2, and records 3,534 key units after pruning
compared with 62,048 for the full inventory trie. The certified singleton
still costs six key units.
