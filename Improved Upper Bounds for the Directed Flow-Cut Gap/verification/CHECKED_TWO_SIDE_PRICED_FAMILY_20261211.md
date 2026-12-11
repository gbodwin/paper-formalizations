# Original-weight pricing from checked two-side levels

`CheckedTwoSidePricedFamily.select` minimizes the current rational price over
the retained level cuts that avoid the designated light arcs. The level
inventory comes from an accepted `prepareChecked` certificate, so each cut
separates the original demands. The all-cost factor-one proof chooses a real
level whose cut is represented in that inventory. The small-light-mass
penalty argument therefore supplies an affordable cut in the filtered list
for every nonnegative price array, including the zero-price case.

`select_spec` proves the raised-weight price bound for the original-weight
family construction with `α = 1`. `law_spec` verifies the resulting uniform
law and its original marginal upper bounds. The positive scale and light-mass
condition remain explicit. The checker takes supplied side labels, and the
pricing rule searches its finite level inventory. The proof leaves efficient
general oracle construction, whole-machine bit time, and unrestricted dense
vertex-near-linear support at the original factor open.

The executable fixture uses an alternating half-weight cycle and a separate
positive arc below the light cutoff. It checks a zero-price query, a query
with one expensive cycle arc, and all 121 cuts of the resulting history.
Every selected cut separates all original demands and avoids the light arc.

`MeasuredCheckedLevelPrices.history` keeps the eligible list across price
queries. Scoring reads each eligible entry once in a sequential pass,
caches its exact binary score for comparison, and retains the earlier cut
on a tie. The replay
identifies the ordered history with the rational implementation. The recorded
bound adds a per-query polynomial in retained entries, vertex count, and
reached price width to the existing update budget. It covers sequential
visits, score sums, comparisons, and coordinate counts for the selected cut.
Initial level construction, eligibility filtering, host list length for
the counters, and other host representation costs remain outside this bound. The small stored fixture checks nine cuts,
45 reached price checks, first-on-tie selection, and zero per-round closures.
