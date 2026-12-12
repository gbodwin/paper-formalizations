# Compute the optimized support span on binary words

The scalar support allowance is the natural floor of
(2*a-1)^2*m/(2*W). The binary calculation consumes the stored
numerator and denominator of W and the binary factor and multiplier
words. It doubles with a low zero bit, uses saturating predecessor,
and combines three exact products with binary long division.

Lean proves that the output has the same value as the rational floor
for every encoded input, with zero total using the existing total
division convention. It verifies a linear output width and a
quadratic modeled bit charge for this scalar component. The native
fixture covers exact and fractional boundaries, zero inputs, and
redundant high zero bits in all stored numeric inputs. This component
assumes a supplied factor and total and does not price their computation.
