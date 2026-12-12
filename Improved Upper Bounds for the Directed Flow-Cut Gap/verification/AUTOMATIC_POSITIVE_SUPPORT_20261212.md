# Choose the positive-support span from the original budget

For original total weight W greater than zero, the largest
permitted span is the exact rational floor of 2*(a-1)*(a*m)/W.
The program uses natural subtraction in a-1 and the scalar
budget inequality remains exact at a equal to zero.

A check at the largest span succeeds whenever any admissible
supplied span succeeds. The computed bound satisfies the scalar
inequality. A successful supplied check makes that bound positive,
and its same short-path witness meets the larger bound.

The automatic literal route computes the exact factor and
chooses the span after decoding the original input. Every
successful manual-span result is also returned by this route.
Every success agrees with the existing clipped cut list.
The exact factor evaluator and cut constructor are unchanged
and can still use their exhaustive branches.
