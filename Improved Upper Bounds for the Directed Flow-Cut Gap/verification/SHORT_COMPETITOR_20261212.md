# Comparing against every short uniform family

ShortFamilySearch.run takes an adjacency matrix, rational weights, and a target length T. Assume T ≥ n and T > 0. It returns an integer k, a nonempty list of valid original-demand cuts, and the number of coefficient trials used. No oracle, factor, or comparator list is supplied.

* The number of trials is at most bitLength(n). There are at most 2T bitLength(T(2T²+T)) + 1 entries in the output list.
* The proportion of entries containing any actual arc e is at most 4 k w(e).
* For every nonempty list of at most T valid cuts with frequencies at most a w(e), where a is a natural number, k ≤ a. This compares to all such lists simultaneously. The result does not claim that the exact best coefficient at length T is k.

## The reason a failed test is informative

ShortListTrial.run takes a vector x of nonnegative rational frequency targets. No edge with x(e) < 1/T can occur even once in a qualifying list. At each nonnegative price vector the minimum-price allowed cut is at most as expensive as the average of any such list. For this comparison each price is weighted by max(1/T, min(1, x(e))). The lower floor permits a multiplicative-weights run whose round count depends only on T. The excluded edges have frequency zero. The other frequencies are at most four times their targets.

The program checks validity and frequencies of the computed list. Success only certifies those relaxed bounds. Refusal rules out every qualifying list at the original targets and length cap. OneSidedBisection.spec uses that implication, without assuming that trial success is monotone. The cut containing all actual arcs with n w(e) ≥ 1 gives a verified starting output. Each feasible integer coefficient is an upper bound on the final lower endpoint.

## Original budget

Put f = efg(n,W) at the original total. Let c count actual positive nonloop arcs for which 2 f w(e) < 1. Earlier compression gives an existence witness of length at most c + 1 and coefficient 2 f. ShortFamilyOriginalFactor.at_constraint_count therefore obtains coefficient 8 f whenever T covers n and c + 1. The same program with T = n² + 1 works on all graphs. With T on the order of n, the guarantee at the original factor is still conditional on a short witness or another sufficient bound. The lower bound reported by the program concerns integer coefficients of short lists. It is not an evaluation of the universal flow-cut gap.

This replaces enumeration of lists with minimum-price cut queries. The finite cut search can still be exponential. The trial count does not bound all bit operations on an addressed machine.

## Executable checks

A three-vertex chain with two arcs of weight 1/2 is refused by all flat and rooted distance discounts. At T = 3, the comparator program uses two probes and returns k = 1 and 37 valid cuts split 18 and 19 between the forward arcs. A separate trial refuses the target 1/4 on each arc at length three. The empty graph reaches level zero. Zero vertices return the initial singleton with zero trials.
