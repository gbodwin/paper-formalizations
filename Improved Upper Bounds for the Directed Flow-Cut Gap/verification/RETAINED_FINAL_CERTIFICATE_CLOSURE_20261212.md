# Retained final closure reads in the certificate verifier

For each reached packed closure, prepare a retained addressed matrix for
the ordered demand checks. The demand loop reuses that state throughout
its reads. The same replacement applies when the residual is built from
retained graph and cut flags.

Lean proves compiler simplification equalities for the complete pair of
Boolean decision and recorded fee, using the existing equivalence of
packed and retained addressed reads. An executable tests acceptance,
early failure after a successful check, and ordinary reachability
rejection, with the full recorded fees for both entry points.

This certifies a local runtime refinement. Complete addressed-machine
time and the cost of host control and layout remain separate.
