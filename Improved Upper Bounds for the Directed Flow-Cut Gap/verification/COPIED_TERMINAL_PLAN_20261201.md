# Binary record reads in the terminal plan

The terminal reader follows the returned heap when it reads a plan tag,
port word, zero mask, fractional field, row or cover list. Each access
copies the concrete heap records and scans a binary address. Missing
records and malformed tags retain the charge incurred before failure.

The reader returns the same complete optional plan as the original
terminal reader for every heap and address. A quantitative bound uses
the heap extent and the widths of all stored pair addresses. The
full checked run from empty memory, at the positive collection threshold,
discharges those hypotheses for the reached terminal heap and root.
Their bounds are polynomial in the supplied allowance. The canonical
wire reads the actual returned plan with this reader, preserving its
output and the recorded source-length polynomial.

The two copied-record original inputs now include this terminal
readback in their recorded charge. Typed row and mask construction,
outer rounding and pricing have their existing modeled costs. Complete
addressed-machine bit time still requires a bound for the remaining
representation changes and outer solver operations.

[Terminal plan fixture](CopiedReadPlanSmoke.lean)
