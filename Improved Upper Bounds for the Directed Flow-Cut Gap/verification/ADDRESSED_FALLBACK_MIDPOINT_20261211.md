# Addressed midpoint shifts in exact factor search

`MachineNaturalHalf.compute_bit` runs a fixed addressed instruction table
on a self-delimited little-endian word. The table selects the stored tail,
emits its exact padding and leaves the unread suffix. The verified numerical
result is the original natural number divided by two.

`MeasuredFactorBisectionControl.searchAddressedHalf_value` preserves the
factor, the number of trials and their recorded oracle work. Only the
reached midpoint's right shift uses the addressed program. The binary
comparison, subtraction, addition, decoding, successor, fuel and recursion
use the existing control code. The addressed control has a recorded bound
in the input word width.

`MeasuredFallbackFactorSearch.runWithAddressedHalf_factor_exact` builds
checked support and returns the exact rational instance factor. The
lower-level flags entry reuses a coherent packet produced by the existing
support builder. Its flag proof does not establish coherence for an
arbitrary supplied support record. The setup allowance compares with the
indexed baseline and covers the full reached addressed-halving control.

`MeasuredFallbackAddressedHalfConstruction.drawSource_value` preserves
the complete literal result and unread tape of the existing indexed
fallback dispatcher on both original and processed weights. A source-length
envelope bounds its recorded fallback work and retains exhaustive search
terms. Full addressed-machine bit time remains open.

The native checks cover a padded right shift, a four-step oracle fixture,
the true two-trial factor search on an odd cycle, and all 31 ordered cuts
of a processed instance. The literal cases compare the short accepted frame
and malformed-source rejection. Both report zero fallback work. The
refinement theorems cover inputs that reach the literal fallback.
