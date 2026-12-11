# Literal sampler for the off-diagonal residual certificate

The sampler keeps the earlier unit, near-unit and singleton choices.
When the off-diagonal residual satisfies the original budget it can
draw from the vertex-count family proved for that condition.
If the new condition declines it uses the existing family. Lean also
proves equality of the ordered cuts under either earlier budget guard.

The literal entry checks the original graph frame and samples from the
selected family. With sufficient tape it returns the exact unread
suffix. Lean gives original-demand validity, a bound on sampling work,
and the fair-tape failure law and original-factor edge marginals.
Certificate and family construction still use the exact fallback
operations, with their separate runtime obligations.

The native fixture checks the newly admitted 31 cuts, equality on the
earlier unit route, and an accepted original literal run using five bits
with the exact unread suffix. Malformed input is refused.
