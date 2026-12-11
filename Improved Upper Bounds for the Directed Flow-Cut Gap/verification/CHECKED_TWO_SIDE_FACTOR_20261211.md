# Checked two-side factor certificates

`RationalCheckedTwoSideOracle.prepareChecked` takes a side assignment on the
original arcs. It computes the original demand list once and checks the
rational endpoints and midpoints representing the level cuts. Passing means
every represented cut separates all original threshold demands. The finite
representative theorem transfers that check to the real level selected by
the existing all-cost argument. This yields rounding factor one for the
original weights, without a powerset search or rational factor-feasibility trials. On a passing assignment, the original empty-cut check
distinguishes exact factors zero and one. A failing assignment returns `none`.

`checkedFactor_paid` bounds the recorded original-demand construction and
reached closure checks, including the final empty-cut query when reached.
There are at most twice the number of actual arcs plus four closure checks.
Generating and sorting the rational breakpoints, constructing the cut list,
and realizing every host operation on a bit machine have separate costs.
The query assumes the caller supplies the side assignment. It gives no
complete recognition procedure for all factor-one instances.

The executable fixture checks eleven levels on a directed four-cycle with
half-weight arcs. The eleven entries include repeats. The alternating labels pass, the positive endpoint cap is
four, and the existing exact solver agrees on factor one. Uniform labels
refuse. The zero-weight cycle passes with factor zero.
