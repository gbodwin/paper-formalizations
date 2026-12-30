# Approved correction to Lemma 13 at the prime 2

[Construction in §3.1.1](https://arxiv.org/pdf/2212.11944v4#page=16), lines 939 and 955–964 of the v4 extraction. The construction allows an arbitrary prime, arbitrary ordering of ties by derivative, and an equitable contiguous partition of the circle into three paths. [Lemma 13](https://arxiv.org/pdf/2212.11944v4#page=17), lines 1095–1111, asserts “S is 2-bridge-free.”

**Approved insertion at L964.** “When q = 2, start at the beginning of the derivative-zero block and take consecutive parts of sizes 2, 1, 1.”

This is a choice among permitted partitions. It suffices for the original existential lower bound without changing any theorem statement. The unrestricted reading before this correction is false. No additional restriction applies to odd primes or tie orders.

## Counterexample

Work with formal polynomials over F₂. Write f = 0 and g = X² + X. Both vanish at 0 and 1, and their formal derivatives are 0 and 1. Use the following cuts, with each column a path.

| Point | First part | Second part | Third part |
|---|---|---|---|
| (0,0) | X² | f → g | X |
| (1,0) | X² + 1 | f → g | X + 1 |

Each circle has four distinct elements with slopes 0, 0, 1, 1. The two middle rows already give the same forward pair twice, so a 2-bridge is present with zero subsystem moves. Whichever row comes later can be the river. The remaining points can use any legal cuts. [PolySmall](Proofs/PolySmall.lean) checks both lists, their values and slopes, and the bridge on the two selected rows. Lemma 12 still holds.

## Sufficiency and impact

At q = 2 the approved size-two part lies entirely within one slope class. Two distinct polynomials sharing two evaluation points must have different slopes there by Lemma 12. At an odd prime, two forward occurrences in different circles would have complementary positive slope gaps r and q−r by the secant identity. The larger gap is at least (q+1)/2. Between its endpoints the corresponding part must contain at least (q−1)/2 whole intervening slope classes of size q, plus the two endpoints. This requires at least q(q−1)/2 + 2 positions, more than ⌈q²/3⌉ for q≥3. This argument allows arbitrary ties and any equitable cut at odd primes.

The Lean construction chooses the start of block zero and deterministic thirds at every prime, ordering ties by leading coefficient. Its q = 2 sizes are 2, 1, 1. [PolyStart](Proofs/PolyStart.lean) and [FiniteUpper](Proofs/FiniteUpper.lean) prove the existential lower construction and Theorems 7 and 11 under Bertrand's postulate, in both approved modes. The bounds, budgets, construction family, and all other decisions are unaffected. [CircularCuts](Proofs/CircularCuts.lean) also checks the local obstruction for arbitrary admissible choices. [Source notes](SOURCE.md) explain the conversion.
