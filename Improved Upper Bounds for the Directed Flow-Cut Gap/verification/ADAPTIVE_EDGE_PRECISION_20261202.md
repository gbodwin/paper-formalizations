# Choosing precision at the original edge budget

A finite cutover against an integer factor has a boundary witness for the
closed price inequality, even when its strict endpoint is open. At that
boundary, the same demand and price witness rules out every smaller integer
factor. For positive vertex count, Lean uses this to find a right
neighborhood of every budget on which the exact universal edge factor grows
by at most one.

UniversalEdgeBudgetProfile.choosePrecision reads an exact precomputed
profile. Below unit weight or when the factor can never exceed twice its
value at the original budget, it chooses one. Otherwise, for the next
cutover B above twice the original factor, it chooses the natural ceiling of
W/(B−W) plus one. Lean proves B > W in this branch and the scaled budget
(1+1/k)W stays strictly below B. The proof applies at rational W, including
exact threshold endpoints.

RationalAdaptiveEdgeWire uses the chosen precision in the existing tunable
family on the original graph bits. It prepares a nonempty family for every
successfully decoded frame of positive dimension with the exact
precomputed profile. For weights below one it prepares a singleton empty
cut without calling the catalogue. Every supported cut hits the original
threshold demands. On the prescribed finite fair tape the draw has the
exact bounded-rejection probability and each actual arc has unconditional
deletion marginal at most 16 times the original exact factor times its
weight. The unread suffix is exact, including after bounded rejection.

The family length bound is the existing edge horizon at n times the chosen
precision. That precision depends on the original budget's gap to the
relevant cutover. General preprocessing still enumerates candidates, and
the uniform vertex-near-linear bound at the original factor for
unrestricted dense graphs remains open.

UniversalPrecisionSmoke checks a supplied profile and a finite positive
gap. RationalAdaptiveEdgeWireSmoke checks a one-arc original frame, exact
suffix preservation for accepted and rejected draws, the below-unit
shortcut, and malformed input. The test rejects any catalogue access on
the shortcut or malformed input.
