# Direct records for the exact edge budget profile

The table for dimension n stores a cutoff against each integer factor from
zero through n−2. Each cutoff includes an equality flag. Lean proves these
records directly.

- At every dimension n≥2, exceeding factor zero starts at budget one,
  including equality.
- At dimension three, exceeding factor one starts at budget 3/2,
  including equality.
- At every dimension n≥4, exceeding factor one starts immediately above
  budget one. The four-vertex bound and monotonicity in dimension give
  this open cutoff.
- At dimension four the factor never exceeds two.

BudgetProfileShortcuts builds the exact canonical table in dimensions at
most four entirely from these records. It also uses the first two
formulas in all higher dimensions. Higher records in dimensions at least
five use the existing exhaustive construction. The proof of whole-table
equality preserves each cutoff and its open or closed status.

The measured original-input entry supplies its own generated profile.
Its complete optional output agrees with the previously verified adaptive
draw using the canonical profile. The recorded control work has the same
bound after a successful original-frame decode. The native fixture checks
the exact computed records at rational endpoints in dimensions two,
three and four, and draws a genuine one-arc cut from an original encoded
graph with its own generated profile.

General profile construction, cut-family construction and its numerical
horizon, and the complete addressed-machine bit-time bound remain open.
