# Addressed shortcut row snapshots

`AddressedShortcutRows` reads one complete word per predecessor row and reconstructs every cell exactly. Each pivot uses the immutable snapshot of its predecessor, so the closed adjacency equals the existing shortcut matrix for all inputs. The extra recorded work has a polynomial bound in the port count.

`AddressedRowClosurePairedWires` installs the row reader in both original-input solvers. It proves the same full optional cut and unread tape and bounds the recorded work in the source length plus numerical confidence. `AddressedRowFramedPairedWires` combines the row reader with compact literal framing and the addressed final mask projections. Its output equality carries the existing fair-tape law and price guarantee under the same hypotheses.

The direct executable fixture compares all 144 cells of a 12-port closure, a two-pivot chain, and the empty matrix. The original-input fixture checks the positive-price edge and vertex cuts, their exact unread tapes, and the parser-only work on malformed input. The compact-framed fixture checks both empty graphs and truncated sources. The whole-solver structural bit-time proof remains open.
