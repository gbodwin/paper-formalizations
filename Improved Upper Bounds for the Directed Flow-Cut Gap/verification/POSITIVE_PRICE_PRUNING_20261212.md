# Searching only positive residual arcs

The exact solver pays for each search on a residual graph with clipped
weights q. At factor b it assigns a price strictly above the validation
budget to every zero of q. Any affordable cut avoids all such arcs.

`CheckedPricePruning.prune_overpriced` applies to an arbitrary forbidden
set priced above this budget. If a valid affordable cut exists, the
original first minimum passes and remains the first minimum after
filtering. Otherwise the proposals can differ, but both fail validation.
`CheckedPrunedHistory.history_eq` uses only this agreement on the
accepted cut or refusal, including early termination. The zero test
uses the stored field bound B and a binary cutoff 1/(4 · 2^B).
A positive stored fraction cannot be that small.

`MeasuredPrunedDraw.draw_eq` gives identical optional results on every
frame and tape. Every sufficiently long tape on a parsed input returns
an actual integral cut for the original threshold demands with the
unused suffix intact. On fair bits the marginal at e stays at most
80 · efg(n,W) · w(e), including the default outcome. The active scan
binds one call to the tail-recursive `MeasuredPrunedScan.measure`.
It supplies both the field bound and a charge of one counted step per
input bit. It also pays for preparing the zero mask. This accounting
does not bound physical counter increments or total machine time. For r remaining candidate arcs, the tree visits fewer than
2^(r+1) nodes. The bound can still be exponential. It accounts for
the recorded operations and leaves full machine bit time open.

`PrunedSearchSmoke.lean` checks two ordered minima and a tie on a path
with weights 1/2, 0, 1/2, including a successful test at factor five.
The generic checker at factor zero rejects two different suggestions.
Factor zero is a test of the general decision lemma outside the active
scan, whose price factors are positive multiples of five. On a two-node
path a direct call to the search branch returns eleven slots for an
empty residual graph. The literal draw on that graph takes the threshold
shortcut. The fixture also tests the measured length, a short tape and
malformed input. No physical speedup follows from fewer candidates.
