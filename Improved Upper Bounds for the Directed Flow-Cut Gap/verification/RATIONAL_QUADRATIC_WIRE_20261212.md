# Draw from the quadratic corridor on a literal graph frame

The graph-only wire decodes the original weights and computes the
exact universal factor at their original budget using the existing
evaluator. It checks the vertex count, unit-budget lower bound and
positive multiplier. The guard shares the prepared original distance
rows and computes one conservative residual corridor. Acceptance
certifies the processed corridor for the existing exhaustive pricing
oracle at five times the original factor.

Lean proves the returned list is nonempty and satisfies the stated
size bound, all original demand cuts and the 40*a*w marginal bound.
A literal bounded draw selects from that list. With enough tape it
preserves the exact unread suffix, and on fair tapes its probability
of failure is the bounded-rejection probability. The unconditional
edge marginals obey the same stated bound.

The literal native fixture checks a paid-arc case with an empty residual,
including exact factor, returned list, selected cut and unread suffix.
A second fixture uses a 42-vertex path. It retains all 41 arcs and checks
the actual quadratic comparison with positive original-budget excess
for both acceptance and refusal. That fixture stops at the guard.

The cut constructor and universal factor evaluator retain their
exhaustive branches. The full addressed-machine runtime and a
general original-factor near-linear guarantee remain open.
