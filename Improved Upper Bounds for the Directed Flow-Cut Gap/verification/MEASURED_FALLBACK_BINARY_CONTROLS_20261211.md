# Binary controls for the original-weight fallback

The original-weight branch now has a literal entry whose cutoff, rate
and step use the existing binary arithmetic. The checked exclusion scan
accounts for the original adjacency and weight index checks, the stored
comparisons and the shared exclusion-mask construction. The priced
corridor reuses the resulting arc order. Lean proves equality of the
ordered cuts and of the complete literal result, including the writer
fee and unread tape.

`MeasuredFallbackBinarySourceBudget.drawSource_total_paid` bounds the
sum of the recorded fees from source length alone. The bound includes
the new control and mask fees for the reached original-weight fallback.
The processed route keeps the previous measured construction.

The native fixture checks positive and zero controls, including the
inverse-of-zero convention. The typed original-weight route keeps all
21 ordered cuts. Admitted and malformed literal inputs exercise the
unchanged frame and rejection behavior.

The bounds allow exhaustive exact-factor and priced-corridor searches.
Host set operations, structural memory costs and complete addressed
bit time remain open. The general vertex-near-linear horizon in
unrestricted dense graphs also remains open.
