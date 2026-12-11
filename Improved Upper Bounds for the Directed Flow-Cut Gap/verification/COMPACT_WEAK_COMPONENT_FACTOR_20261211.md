# Exact factors in compact weak components

`ExactFlowCutGap.edge_factor_embedding_iff` preserves an edge rounding
factor when the ambient adjacency consists exactly of the arcs of an
injected graph. The complement consists of isolated vertices. Cut prices
and fractional costs agree for arbitrary nonnegative price assignments.
Simple paths and their weights transport through the injection.

`CompactWeakComponentFactor.evaluate_factor` identifies the result of the
rational evaluator with the exact least integer factor. The evaluator
retains the graph's weak labels. Each represented component has its own
vertex table and uses the original arc weights, including zero-weight
connectors. The empty graph has no represented components and returns
zero.

This entry calls the existing exact solver on each compact component.
Its exhaustive work depends on the reached local problem. A general
polynomial-time exact solver and a complete addressed-machine cost
bound remain open.

The executable fixture checks isolated vertices, the empty graph and a
threshold demand whose path contains a zero-weight connector.
