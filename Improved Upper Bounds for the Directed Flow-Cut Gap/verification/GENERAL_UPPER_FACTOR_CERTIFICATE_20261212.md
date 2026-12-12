# Compact rational certificates for upper factors

For any directed rational graph on `n` vertices and any integer rounding factor `k` valid for that instance, there is a certificate using at most `n²+1` original-demand cuts. The rational masses are nonnegative and add to one. Each edge marginal is at most `k w(e)`.

The mathematical proof starts with the exact real cut law. Affine support compression preserves every marginal. The remaining linear feasibility system has the support masses as its only variables and can use a rational solution because the cap data are rational.

`RationalUpperFactorCertificate.check` verifies the supplied cuts by the original-demand closure checker. It checks mass normalization and the rational caps. Lean proves that any accepted certificate gives the proposed rounding bound against every nonnegative price vector. Conversely, every valid integer rounding bound has an accepted certificate.

The native fixture uses two cuts on a weighted directed path. It rejects a zero factor cap for the supplied law, an inadmissible mass assignment, and an invalid cut. The witness uses nonuniform rational masses in general. It certifies the upper direction, with leastness and efficient general certificate construction remaining separate obligations. Complete addressed-machine bit time and the unrestricted dense vertex-near-linear uniform horizon remain open.
