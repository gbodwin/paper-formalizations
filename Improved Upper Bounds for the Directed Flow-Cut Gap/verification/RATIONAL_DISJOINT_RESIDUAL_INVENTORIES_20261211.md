# Independent residual component inventories

The algorithm derives the weak-component labels after certified paid
arcs are removed. Within each component it enumerates subsets of that
component's residual coordinates and checks original demands entering
the component on the residual graph. Each component independently
minimizes the original rational objective at the common length `c+1`,
where `c` is the largest component coordinate count.

The Lean comparison family projects to a valid local family without
increasing any residual marginal. Slotwise union aligns the chosen
families, adding the same certified paid cut in every slot. A surviving
original demand path stays in its own component, and each residual arc
has only one owner. The result has length `c+1` and satisfies the original
factor-two marginal bound.

The sum of the ordered inventory counts is at most `n * (2^c)^(c+1)`.
The executable counts the families using powers of the verified
candidate counts. The native example measures 31 candidates per active
component on two disjoint chains and checks the resulting additive count.
Separate native cases execute the aligned optimizer on a single chain
at ratio `3/2` and verify the certified singleton when no coordinate is left.

The count concerns the ordered family inventories. It permits exhaustive
local search and does not include complete addressed-machine bit time.
A dense connected residual graph can still have quadratic `c`.
