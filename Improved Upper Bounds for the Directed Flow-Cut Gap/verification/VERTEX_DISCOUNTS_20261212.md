# Vertex discounts for a uniform family at the original factor

Let n be positive and W the total original weight on actual arcs. Choose nonnegative outgoing allowances u and incoming allowances v with total sum at most one. Set d(i,j) = u(i) + v(j), and require d ≥ 1/(2n) on every pair.

On each arc with 2w ≤ d, set q to zero. Otherwise set q to the larger of 1/(2n) and 2w − d, capped at one. A simple path visits each tail and each head at most once. Before the unit cap, each path loses at most one from twice its original length, so a path of length at least one still has length at least one. Capping at one preserves this implication. Every positive adjusted weight reaches the required floor and q ≤ 2w.

If the new total is at most W, VertexDiscountFamily.vertex_family obtains a uniform family separating every original demand with edge marginals at most 8 efg(n,W) w(e). The length is positive and at most

    ceil(2n log(n(2W+n))) + 1.

The original factor can be used because the adjusted weights fit the original budget. The bound uses the paper’s weight-dependent logarithm.

## A checkable special case

Choose u(i) = 1/n and v(i) = 0. This deletes exactly the same tiny coordinates as ordinary capped doubling and never increases its output weight. VertexDiscountBalance.family_of_band gives an alternative sufficient condition. For d ≥ 0, count arcs with weights in [1/(2n)+d, 1/n−d]. Each saves at least d. It suffices that this count times d covers the sum over actual arcs of max(0, w(e)−1/n).

RationalVertexDiscount.accept checks the adjusted total using only the encoded graph and rational weights. Its correctness and the family implication are proved in Lean. The test does not compute the universal factor or construct the list of cuts.

The native example has twelve vertices, eleven forward chain arcs of weight 1/11, and all 66 backward arcs of weight 1/16. The original total is 41/8. Ordinary capped doubling gives 41/4. The discounted total is 23/6. The demand from vertex zero to eleven is reachable and remains a threshold pair. Removing all backward arcs increases the adjusted total relative to the original from 1 to 13/12, so this test refuses the chain alone. Refusal gives no impossibility result. The unrestricted dense guarantee remains open.
