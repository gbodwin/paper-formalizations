# Original-factor edge families after zero-distance contraction

Lean groups vertices connected in both directions by zero-length walks. Each nonloop representative arc receives the least original length in its bundle. The graph uses the original vertex labels, with unused labels isolated. Lifting and shortening walks proves equality of all original distances under the representative map, including unreachable pairs. The total weight can only decrease. Pullback selects all actual original arcs in each chosen bundle.

`ExactFlowCutGap.edge_uniform_at_original_zero_class_count` gives at most `smallMassHorizon n k W α` cuts where W is the original total, α is efg(n,W), and k is the number of positive representative arcs with a minimum of one. Every family member cuts the original threshold demands. Each original arc has marginal at most 8α times its own length. When the class count squared is at most n, `edge_uniform_of_few_zero_classes` obtains the vertex-count horizon.

The rational executable uses one all-pairs zero-arc closure to compute the representatives. A binary comparison finds the minimum stored length in each bundle. The existing rational instance oracle builds the projected cut family. The lifted literal draw has the corresponding finite fair-tape marginal bound and returns the exact unread suffix with the stated tape allowance. Bounded rejection retains its failure law. The instance oracle remains exhaustive.

The fixtures check padded zeros, a one-way zero arc, an empty graph and a graph where four original arcs become one positive bundle. The lifted draw on this graph returns all four original arcs with the exact unread tape. The unrestricted dense original-factor horizon and efficient general exact-factor oracle remain open.
