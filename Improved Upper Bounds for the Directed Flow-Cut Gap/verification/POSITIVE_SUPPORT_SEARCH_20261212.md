# Detect a threshold path with bounded positive support

Give an arc with positive reweighted weight integer cost one, and
give any other arc cost zero. An exact min-plus distance in these
costs is the least number of positive arcs on a simple path. The
checker scans threshold pairs in the computed corridor at the
original weights and requires a finite distance at most the chosen
bound. One
integer table per reached target is reused across its sources.

The literal input route checks the scalar budget inequality and
the positive-support condition. Lean proves that every successful
result equals the existing clipped construction on the same input
and multiplier. The exact original factor is still obtained from
the existing evaluator, and the accepted cut list is still obtained
from the existing constructor.

The executable example checks that zero-charge arcs contribute no
positive support, an all-positive chain charges each arc, and an
unreachable threshold pair cannot serve as a witness. This step
adds no addressed-machine bit-time bound.
