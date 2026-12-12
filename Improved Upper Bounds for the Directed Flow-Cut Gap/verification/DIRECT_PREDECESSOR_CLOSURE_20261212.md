# Direct flag reads in predecessor impossibility leaves

A reached predecessor impossibility leaf uses the original addressed graph flags and the current allowed-mask flags to build its residual. It uses the same addressed closure and ordered demand checks as the earlier leaf. The graph cache also supplies distance arc tests and upper incidence and residual reads. Branch masks remain persistent across updates.

Lean proves that reached impossibility leaves return the old result, and lifts that refinement through all split and expensive branches to the literal least-factor verifier. The factor, result and unread suffix remain exact. The source-size polynomial bounds recorded calls, using parsed node count for the additional leaf allowance. Complete addressed-machine runtime remains separate.

The executable requires a reached impossibility leaf in an accepted factor-two predecessor tree and checks rejection with an invalid impossibility-only tree. It also covers normalization, open demand paths, isolated foreign-arc rejection at positive marginal cap, malformed and zero-factor bypasses, and a nonempty unread suffix.
