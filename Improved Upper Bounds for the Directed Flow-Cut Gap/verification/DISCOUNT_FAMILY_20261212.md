# Constructing the cut list from the automatic discount test

For positive n, AutomaticDiscountFamily.run takes just the rational graph and weights. It succeeds exactly when the flat discount or one of the n distance potentials passes the original-budget test. The returned list is nonempty. Every cut separates the original threshold demands, and for a uniformly chosen list entry the marginal of each actual arc e is at most

    8 efg(n,W) w(e).

Here W is the total of the original weights on actual arcs. The length is at most

    4 n bitLength(ceil(2 n (2 W + 2 n))) + 1.

This computable horizon uses a binary size bound. It differs from the smaller real-logarithm existence bound. The program returns a list. Its marginal theorem concerns the uniform distribution on the positions in that list.

## Why the factor is absent from the program

DiscountPreparation.prepare shares one auxiliary distance table between the root search and output matrix. Its proof verifies demand preservation, the total bound, the pointwise bound q ≤ 2w, and the lower bound 1/(2n) for positive adjusted weights.

SupportPriceOracle.oracle forbids zero-weight arcs. At each price vector, it gives exactly the cut from the penalized oracle for every valid factor. FactorFreeRecurrence.rescale multiplies the learning rate and its denominator by the same positive factor. The price updates agree at every round, so one computed history works for every positive integral rounding bound. The empty-cut branch also covers factor zero. FactorFreeFloorFamily.family_spec establishes the factor-four bound on q. Transport to the original total and weights gives the factor eight above.

## Executable checks and scope

On three vertices, put weight 1/2 on both forward chain arcs, 2/5 on all three reverse arcs, and 1/6 on loops at vertices zero and one. The flat test fails. Root zero succeeds and the program constructs 85 singleton cuts, counting 43 and 42 uses of the two forward arcs. Other checks cover refusal on the bare chain, a single empty cut at zero budget, and 73 cuts on the flat example with three loops and no reverse arcs.

The priced minimizer is a finite search which may take exponential work. This construction needs no external priced oracle, exact factor, or supplied certificate. It does not guarantee that the discount search succeeds on unrestricted inputs, and does not give an addressed-machine running-time bound.
