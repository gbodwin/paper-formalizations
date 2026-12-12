# Checking the least rational-instance factor

A supplied lower-factor witness consists of nonnegative rational prices and a finite decision tree. Each split chooses a previously undecided actual arc. A cost leaf proves that the required arcs already exceed the proposed budget. An infeasibility leaf proves that even cutting every still-allowed arc leaves an original demand connected. These two tests exclude all cuts represented by their respective branches. Lean proves soundness, existence for every failing integer factor, and a depth bound by the number of actual arcs.

The least-factor checker validates a rational upper certificate at the proposed factor and, when the factor is positive, a lower certificate for its predecessor. Lean proves an accepted proposal equals the original rational-instance least integer factor. Every rational instance has such an accepted certificate, with at most one more cut than the actual arc count on the upper side. The depth bound permits exponentially many nodes on the lower side. The theorem gives existence and a checker for supplied witnesses. Efficient general synthesis, an efficient worst-case exact solver, and addressed-machine bit-time bounds remain open.

The executable fixture checks least factor two for the half-weight directed triangle, and rejects a refutation of a valid factor, negative prices and an invalid branch.
