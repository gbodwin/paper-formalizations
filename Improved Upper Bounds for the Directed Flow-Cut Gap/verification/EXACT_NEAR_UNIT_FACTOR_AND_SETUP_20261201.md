# Exact near-unit factor and binary solver setup

## Exact universal edge factor

Let `n ≥ 4` and `1 < W` with `(n−1)(W−1) ≤ 1/2`. Then
`ExactFlowCutGap.efg n W = 2` for arbitrary real nonnegative weights and
prices at total weight `W`.

Every reachable threshold-one simple path contains each actual arc
heavier than `W−1`. A witness path has at most `n−1` arcs, so its other
arcs account for at most half a unit of its weight. The mandatory arcs
therefore carry at least half a unit. The cheapest such arc separates all
threshold pairs and costs at most twice the fractional weighted price.
When no threshold pair is reachable, the empty cut suffices. The existing
four-cycle lower bound gives the exact equality.

The compiled `RationalUniversalEdgeFactor.compute` uses this formula
before graph enumeration. The `compute_compiler_eq` proof covers all
rational budgets and retains the existing closed formulas and streamed
fallback. General exact-factor search still has exponential steps.

The binary entry accepts padded little-endian words for the vertex count
and a nonnegative rational with positive denominator. It compares the
numerator `N` and denominator `D`, then compares
`2(n−1)N` with `(2(n−1)+1)D`. It returns the exact integer factor
on the stated interval and an empty result outside it. The recorded
work is quadratic in the maximum stored width. This entry does not
charge a fallback evaluation.

The executable fixture uses the exact upper endpoint at `n=2^90`, with
94-bit padded operands. It rejects the input one numerator unit above
that endpoint and checks the default rational evaluator on the
large endpoint and representative existing boundary cases.
[Factor fixture](BinaryNearUnitEdgeFactorSmoke.lean)

## Reached solver setup

The actual machine arithmetic for both original projected solvers
computes the setup widths, the padded line dimension for the edge mode,
the amplification exponent, sample count, and the conservative random
draw width of a round. Its recorded fee is polynomial in
`n.size + κ.size`, the total binary width of dimension and confidence.
This covers the setup operations. Traversing the resulting number of
samples and the complete source-to-cut addressed bit cost are separate
obligations.

The fixture uses dimension zero and both modes at dimension three and
`κ = 2^24 + 3`. The latter setup computes a sample count of 33,554,439
without running that many rounds. [Setup fixture](BinarySolverSetupWorkSmoke.lean)
