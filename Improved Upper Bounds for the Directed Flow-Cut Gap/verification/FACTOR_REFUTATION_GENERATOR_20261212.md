# Executable lower-factor certificate generation

Given rational prices, the generator tries a required-cost leaf and an original-demand infeasibility leaf before splitting at the first undecided arc in a fixed finite order. Lean proves every generated tree passes the independent checker. If all original valid cuts exceed the proposed price budget at nonnegative supplied prices, the generator returns a tree using the actual arc count as its fuel.

The complete lower-factor entry calls the existing exhaustive rational counterprice solver and uses its price to generate the tree. Lean proves it returns a checked price and tree whenever the proposed integer factor fails. It returns none exactly when the factor is valid. The construction can still take exponential time and the returned proof can have exponentially many nodes. Efficient general synthesis and a complete machine bit-time account remain open.

The executable tests generate and check a half-weight triangle refutation from unit prices, refuse to refute the valid factor two from those prices, and exercise the full price-solving entry on a single unit-weight arc. The latter refutes zero and returns none at factor one.
