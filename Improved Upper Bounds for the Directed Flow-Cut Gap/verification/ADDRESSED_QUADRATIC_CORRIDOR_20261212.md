# Build the quadratic corridor from the original graph fields

The preparation from an encoded adjacency and original weight matrix
builds the binary light graph, the original distance-one demand
mask and the light reachability mask. The original threshold
includes unreachable pairs. The light reachability excludes them
and includes reflexive entries. Two Boolean products select the
same actual light arcs as the existing rational corridor.

Lean proves exact equality to the existing corridor and a bound
on the modeled cost of preparation followed by the optimized
positive-support search. The charge assumes a common stored
width and a supplied original total, dimension, factor and
multiplier. Under the exact supplied values and the original
guard hypotheses, success implies acceptance by the clipped guard.
Native checks exercise nonempty and empty corridors and a search
refusal. Factor evaluation, full cut-list synthesis and concrete
address-width realization remain separate.
