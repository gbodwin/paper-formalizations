# Shared-heap payload copy

`PayloadTrieCopyProgram.copy_bit` runs a fixed 103-slot instruction table on a dense addressed heap. The heap already contains the trie, the normalized source and destination key lists, and the binary logical allocation extent. The program looks up the source under a saved frame. A missing source stops before the allocation check. With a present source, the binary comparison rejects a destination at or above the logical extent. The successful update reuses the existing payload pointer and returns an updated trie root.

The raw heap remains a literal prefix of the final heap, so the input trie is still readable. The interpreter preserves the literal input tape and the decoded underlying stack, and emits no events. At source width (S), destination width (D) and extent width (L), it uses at most (7S+33D+16L+41) instructions and appends at most (5D+L+6) cells. The binary cost includes the addressed operations and terminal attempt at `completeBound 103 H B t` for the initial heap and width bounds and the reached instruction count.

`matches_typed` relates the terminal status and returned root to the typed block move with count one. `matches_reference` transports the same observation to the legacy shadowing store through the proved store relation. The executable cases read old and new keys in one physical heap and check two successive calls that share it. They cover a padded overwrite, a present empty word, missing-source precedence, and rejection at the first free address.

The theorem starts with a represented store and two represented keys. The full block loop still needs to advance the addresses on the addressed machine. Construction of the first heap from legacy input and integration with the solver are separate remaining obligations.
