# Addressed width clamp in the original paired solvers

The existing charged vertex plan and projected edge plan can run with
the fixed addressed width clamp. The clamp leaves the numerical setup
controls exact and contributes its measured fee. At the edge plan
boundary the refinement preserves the observed cut and suffix.

`AddressedSampleFramePairedWires.vertexWithClampedMachineSetup_refines`
and `edgeWithClampedMachineSetup_refines` preserve the full optional
frame and unread tape of the paired machine-arithmetic entries for
every literal source and tape. The fee bound adds at most two
source-length allowances for the reached paired modes.

The polynomial theorems cover the resulting recorded work in source
length plus numerical confidence. The fair-tape theorems give the
existing ideal distributions under their original input parsing
hypotheses and prescribed tape budgets. The direct reference theorems
give equality with the original addressed paired observations. On
accepted inputs with sufficient tape, the completeness results return a
valid output and the suffix after the bounded prefix. A full addressed-machine
bit-time theorem for the remaining solver operations is separate.

The executable fixture checks malformed source charges, a vertex cut, a
vertex infeasibility witness and a projected edge cut. Each successful
original observation checks the exact unread tape.
