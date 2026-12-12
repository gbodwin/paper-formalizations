# Derive tunable positive support from original binary weights

The search reads the supplied corridor and original weights. It
computes precision a*m on binary words and compares each original
weight with 1/(n*(a*m+1)) to construct an encoded zero/one mask.
For positive factor and multiplier and the correct vertex word,
Lean proves that the mask has exactly the tunable reweighting's
positive support, including exclusion at equality.

Lean proves the same search decision as the full reweighted input,
bounds cutoff setup, table preparation and search in the component
charge model, and proves a successful exact-corridor search admits
the clipped guard under its original scalar hypotheses. Corridor
construction, exact total and factor computation, cut synthesis
and concrete address-width realization are separate. A native
fixture checks cutoff equality, the path boundary and reachability.
