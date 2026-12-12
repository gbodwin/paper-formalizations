# Reducing the arcs that need protection

For a rational input on n > 0 vertices let W be its original actual edge
weight, f = efg(n,W) and k the level returned by ShortFamilySearch at
T = 2n. The joint list is unchanged. Every cut separates the original
threshold demands, and its length as a list is bounded by rounds(2n).

For a natural a, call an actual arc forbidden if a w(e) < 1/T.
ForbiddenReduction.reduce starts with these arcs. In order over all
vertex pairs, erase a retained arc if its endpoints remain connected
by a directed walk after erasure. A loop needs only the empty walk.
The test uses ClosedShortcutMatrix. The resulting set R preserves every
forbidden route and no further arc can be removed. Minimality here is
by inclusion. No claim about minimum cardinality or weight is needed.

## What the smaller set buys

Protect only R in the price argument. If a cut avoids R, deleting all
forbidden arcs from the cut preserves separation. Otherwise a surviving
walk could be expanded into one surviving the original cut, by using
the replacement walks in R. Consequently for every a < k we have

    a / (1 + a sum_{e in R} w(e)) < f.

Here R is recomputed at that a. At a = max(k−1,0) let H equal one plus
the ceiling of the scaled sum in the denominator. ReducedPriceCertificate
keeps the previous list, level and lower bound, never increases the
reported multiplier, and accepts every previously accepted case. The
uniform deletion probability is at most 4 H f w(e). Acceptance, automatic
for H ≤ 2, certifies 8 f w(e) and a default-inclusive finite fair-tape
bound of 16 f w(e) for the existing binary draw on a parsed frame.

## A sufficient structural condition

In R, let c count strongly connected components including isolated
vertices and let h count surviving arcs between components. Inside each
component an outward forest and an inward forest suffice. Inclusion
minimality proves

    |R| + 2c ≤ 2n + h.

Thus h ≤ 2c gives |R| ≤ 2n, scaled sum ≤ 1 and acceptance. In particular
h = 0 if every forbidden arc has a return walk of forbidden arcs.
BidirectedPriceGuarantee.symmetric and symmetric_fair apply at arbitrary
density when every actual arc has a reverse of equal weight. A refusal
requires h > 2c. This is a necessary condition only.

ForbiddenReachSmoke checks, among other cases, a complete six-vertex graph
and a one-way five-by-five graph. At the fixed probe a = 1, T = 20 and
weights 1/21 the latter keeps all 25 arcs. That probe need not be k−1.
It illustrates the limit of the counting argument and gives no lower
bound on the quality of the joint list. General dense acceptance, efficient
exact factor computation and a complete machine runtime remain open.
