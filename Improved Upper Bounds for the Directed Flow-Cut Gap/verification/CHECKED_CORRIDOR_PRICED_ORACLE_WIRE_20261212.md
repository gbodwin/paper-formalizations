# Checked priced-cut oracle on the literal corridor

The literal entry runs the row-addressed guard on the binary
graph, factor and multiplier. On acceptance it decodes the
graph again and calls the supplied priced-cut constructor on
the reweighted corridor. Every reached proposal is checked
for actual arcs, threshold demands of the reweighted corridor
and its rational price bound. An invalid proposal ends the construction and
retains the reached oracle fee.

Under the certified bound efg(n, W) ≤ a ≤ n for the supplied
factor a, original budget W and vertex count n, each returned
family has the verified horizon, hits all original graph demands
and has marginal at most 40 times the supplied factor times
the original weight. This guarantee holds for every returned
family regardless of the supplied oracle's behavior.

The recorded budget covers the guard, the reached parse and
the reported oracle fees. It allows one capped fee for each
planned round, including a reached refusal. Complete bit
costs for proposal validation, price maintenance, family
output and oracle construction remain separate obligations.
The typed regression exercises successful and refused
proposals. The literal regression exercises malformed and
refused frames that end before pricing.
