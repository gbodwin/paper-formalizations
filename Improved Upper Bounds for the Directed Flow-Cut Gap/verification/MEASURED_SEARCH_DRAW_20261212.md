# Reached search costs in the graph-only sampler

The [parameter-charged sampler](MEASURED_AUTOMATIC_PARAMETERS_20261212.md)
used a fee of one for each invocation of the exact priced-cut solver.
This variant uses the stored binary corridor tree in the actual draw.

When 5a covers n−1, the path-length shortcut still inspects n² coordinates.
Otherwise `MeasuredAutomaticSearchTrial.searched` prepares the demands,
mandatory mask, candidate order and suffix masks once in the trial. The
validator and tree share that demand list. Each reached adaptive query
tabulates a binary price row, searches the masked tree and scans the
winning mask in row-major order. The search counts visits, closure and
price checks and the three recorded operation totals for masks, closures
and prices. It uses the masked tree even on zero prices.

`MeasuredAutomaticSearch.propose_eq` identifies the entire ordered list
with the exact reference, including tie order. This preserves each
validation decision and the price updates. The search plan replaces
the separate demand preparation fee. Its exact accounting identity
is `searched_accounting`. The cost bound can overestimate this work.
The allowance for one tree with r allowed corridor arcs uses at most
2^(r+1)−1 visits. `MeasuredSearchScan.scan_paid` charges the reached
prefix through the first successful trial, and all attempts if no
success is returned. Its bound uses full round caps within that prefix.

`MeasuredSearchDraw.draw_eq` identifies the entire optional output for
every frame and tape. A parsed graph and sufficient tape give a valid
original-demand cut and its exact unread suffix. On the exact budget
of fair bits the deletion marginal is at most 80 efg(n,W) w(e)
including the default. `draw_paid` adds a graph-dependent trial bound
to the earlier polynomial. This is an upper bound for recorded charges.
The exponential search, host rational interfaces, structural control and
remaining preparation costs preclude a general polynomial bit-time claim.
Evaluating the bound or asking separately for the tape budget can
repeat construction and is outside the draw itself.

The executable fixture checks opposite strict prices and a zero-price tie
on two arcs, including nonzero work for every search category. The
seven-vertex unit path exercises the search branch, restores all six
paid arcs and leaves the tape after exactly five bits. A two-vertex
input exercises the threshold shortcut and its default draw. Short
tapes and malformed frames are tested separately.
