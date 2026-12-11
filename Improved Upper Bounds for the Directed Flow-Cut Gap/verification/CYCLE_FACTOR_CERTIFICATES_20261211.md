# Check supplied exact cycle factor certificates

The service verifies a proposed integer factor on a recognized ordered rational directed cycle by checking feasibility of its short LP. A positive proposal also supplies a certificate rejecting the preceding integer. Factor zero needs only a primal witness.

A primal table satisfies each affine inequality. A predecessor certificate gives nonnegative multipliers for its inequalities. Their weighted sum has zero coefficients and a strictly negative constant. Lean proves that a feasible assignment cannot satisfy this combination. The two checks certify the proposed integer as the exact least instance factor. The service refuses a graph outside the ordered-cycle class.

The checker evaluates rational affine sums and performs no elimination. It needs the candidate table and predecessor multipliers as inputs. The checked computation currently has scoped native evidence for a weighted two-cycle, including rejection of an incorrect primal, an incorrect predecessor witness and a directed path. Producing certificates efficiently and extending efficient exact-factor computation to arbitrary directed graphs remain open.
