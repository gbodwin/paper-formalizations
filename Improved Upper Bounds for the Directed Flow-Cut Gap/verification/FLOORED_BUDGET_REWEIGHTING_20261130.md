# Floor-constrained reweighting at the original budget

A sufficient condition for the vertex-near-linear uniform edge family is a new weight vector on the original graph that preserves every threshold-one demand, stays within the original total weight, and has all positive arc weights at least 1/(2n). When each new weight is at most twice its original value, the family uses the exact original factor and its marginal bound is 8 times that factor times the original edge weight.

The rational solver fixes arcs originally below the floor to zero and tests independent interval bounds on the retained arcs. The remaining constraints keep the original budget and provide potentials for every reachable original demand. Unreachable pairs are already separated by the topology. The solver's success theorem gives the stated family. Its completeness concerns this projected system and fixed retention rule.

In a four-vertex graph with two routes, the solver redistributes the exact total of two while the proportional rescaling test fails. A four-vertex example with a shared tiny arc fails this particular floor-and-budget feasibility test. The unrestricted dense-family and polynomial-time exact-factor obligations remain open.
