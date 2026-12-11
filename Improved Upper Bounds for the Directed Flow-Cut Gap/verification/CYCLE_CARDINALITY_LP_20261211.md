# Exact factor on rational directed cycles

The literal factor service accepts an ordered directed cycle with arbitrary nonnegative rational arc weights. It computes the least integer instance factor certified by `RationalInstanceEdgeFactor.least`. The common paired sampler continues to use its verified cycle and general routes.

The linear feasibility system has one class for each cut cardinality from zero to the number of arcs. A class stores its probability and the joint mass of its class and each arc. Its interval conditions cover each cyclic simple path whose original weight reaches one. Per-arc caps bound the sum across the classes.

- `CycleRealMassTable.of_rounding` projects an exact rounding law onto the cardinality classes.
- `CycleRationalMassTable.RationalTable.edge_rounding` clears the common denominator and rounds shifted cumulative masses in each class. Every output hits the original demands. Averaging over shifts reproduces the table marginals.
- `CycleCardinalityLP.admits_iff` proves equivalence between the rational LP decision and the proposed rounding factor. The system has `(n+1)n+(n+1)` variables and `2+(n+1)(3+2n+n²)+n` rows.
- `RationalFeasibilityPruned.feasible_eq` proves that positive rescaling, duplicate removal, tautology removal and early contradictory constant checks preserve the exact elimination decision.
- `CycleCardinalityLP.evaluateSource_exact` connects the parsed literal cycle to the exact integer factor.

The executable fixture compares a literal 2-cycle with lengths 1 and 0 to the exhaustive exact service, with factor 1. It also checks refusal of a directed path and malformed source. Fourier–Motzkin elimination can have superpolynomial runtime even with the smaller input LP and pruning. Efficient general exact-factor computation, complete addressed-machine bit time, and the unrestricted dense original-factor vertex-near-linear horizon remain open.
