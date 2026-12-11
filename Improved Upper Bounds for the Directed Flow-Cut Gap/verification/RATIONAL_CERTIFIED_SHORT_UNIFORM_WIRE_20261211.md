# Literal sampler for the certified constrained horizon

The all-paid branch returns the full eligible original cut directly.
It uses zero random bits, including when the tape is empty or the trial
count is zero. Its failure probability is zero. Parsing and the paid
condition still perform deterministic work.

The remaining branch uses the certified constrained-arc horizon and the
ordered bounded rejection sampler. With the stated tape budget, Lean
proves the exact suffix and number of consumed bits. Every returned cut
meets all original demands. The finite fair-tape law gives the exact
failure probability and the factor-two marginal bound at the original
total weight.

The native fixture checks both empty and nonempty unread tapes on the
20-demand dense graph, an accepted word and rejected word on the
constrained chain, and malformed input. The general fallback remains
exhaustive. This does not supply full addressed-machine bit time.
