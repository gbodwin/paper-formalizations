# One short list for two guarantees

Let n > 0, let W be the original total and let f = efg(n,W). Let B be the total on actual arcs after dropping weights at most 1/(2n), doubling the remaining weights, and capping at one. In particular B ≤ 2W. All separations concern the original graph and original threshold demands.

JointShortList.run takes a rational graph and weights. It returns a nonempty list of valid cuts with at most

    4 n bitLength(ceil(2n(2(2n)² + 2n))) + 1

entries. The algorithm needs no supplied factor or cut routine. For a uniform position in this one list, the probability of deleting any actual arc e is at most 8 efg(n,B) w(e). It also meets the bound 4 a w(e) for every integer a admitting a nonempty list of at most 2n valid cuts with marginal bound a w(e).

## When the same list works at W

JointShortCertificate.guarantee proves an upper bound of 8 f w(e) whenever at least one of the following holds.

* The automatic flat or rooted distance test accepts the original budget.
* The observed worst ratio of frequency to weight is at most eight times the executable certified lower bound on f.
* Fewer than 2n actual positive nonloop arcs have 2 f w(e) < 1.

The first two conditions are tests on the input and the computed list. The third is mathematical and can require knowledge of f. Failure of the score check at a chosen b excludes all comparator lists with at most 2n entries and bound 2 b w(e). If b is only a lower bound on f, this refusal does not exclude the target at f.

## Construction

Keep an accepted discount matrix or use the flat fallback. Its total never exceeds the clipped preprocessing total. The factor-free price recurrence on this matrix and the one-sided comparison at T = 2n each give a candidate. Compare the two exact rational worst ratios and return the better list. The promises already proved for the input lists ensure that an arc of zero weight has zero frequency. This justifies the score computation even though division by zero is total in Lean.

On the three-vertex chain with forward weights 1/3 and 2/3 the discount test refuses the original budget. Exact selection improves the worst ratio from 3/2 to 114/109, and the score certifies the original bound.

## Finite bits

JointShortDraw.draw reads the existing graph frame with the explicit-demand field empty. Malformed input is rejected. For a list of length s, let b be its bit length. With at least b² bits the output decodes to a valid mask and the exact unread suffix. For a fair tape of b² bits, the bound is 16 efg(n,B) w(e), or 16 f w(e) under the conditions above. This includes the default after repeated rejection. A zero-vertex frame uses the singleton empty cut.

The native tests exercise both list comparisons, exact rational scores, first-word acceptance, 49-bit rejection fallback, suffix preservation, and short and malformed inputs. Each priced search can still take exponential work. No complete addressed-machine bit-time bound or unrestricted original-budget short guarantee follows.
