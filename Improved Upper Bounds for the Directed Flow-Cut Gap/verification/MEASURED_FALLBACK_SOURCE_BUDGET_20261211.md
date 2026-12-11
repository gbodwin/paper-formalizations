# Source-length bound for the original edge sampler

`MeasuredFallbackSourceBudget.drawSource_total_paid` bounds the sum of the recorded
literal draw fees and the additional fallback construction fees by a function
of source length alone. This holds for every literal source and tape, including
malformed sources and partial tapes. The existing `drawSource_value` theorem
preserves the full result and unread tape.

Both fallback horizons are bounded by the existing source polynomial.
The literal bounds the vertex count, and its square bounds the number of
demand pairs, priced corridor arcs and positive support coordinates.
The envelope allows at most the corresponding exponential count of
candidate cuts and of corridor tree visits per round. The factor search
uses the endpoint cap to bound the number of trial calls. Binary elimination
is bounded by its monotone recursive work estimate.

The source-length envelope covers the existing recorded fees. It allows the
exhaustive general exact-factor search, and it does not establish complete
addressed-machine bit time or a vertex-near-linear uniform family on
unrestricted dense graphs.
