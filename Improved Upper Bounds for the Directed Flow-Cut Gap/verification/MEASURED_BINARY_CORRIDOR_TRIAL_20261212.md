# Retained binary prices in a checked trial

`MeasuredBinaryCorridorTrial.run` performs a checked trial at a supplied
positive parameter a and multiplier m. It stores one rational price per
ordered vertex pair. The update factors are computed once and then shared
across reached rounds. A binary sum of products computes the penalty on
zero-weight coordinates for each proposal. On validation failure the
implementation retains the proposal and validation fees and the query
charges. It performs no update or subsequent query.

`trial_value` identifies both the complete optional cut list and the
previously recorded fees with the checked reference trial. The scalar
price functions in that reference are used for the proof. The new
implementation updates retained raw numerator and denominator words
using binary multiplication. The stored prices need no reduction to
lowest terms. If fields and parameters fit a common exponent B, each
updated raw price gains at most 4B+1 in its exponent per round.

For n > 0, m > 0 and 0 < a ≤ n, `run_sound` shows any returned list
is nonempty, respects the previous horizon, meets original demands and
has each marginal bounded by 40 a times the corresponding original
edge weight. The theorem does not require a universal factor comparison.
The routine can refuse suggestions.

`run_paid` combines the prior measured fees and the new binary arithmetic
charges, including the final query on failure. The setup, row scans,
binary sum, zero comparisons and products are included in these charges.
Membership, array access, layout and the interface between raw words and
host rationals retain the stated host costs. Full addressed-machine
execution, the actual proposal implementation and structural conversions
remain separate. This checkpoint concerns an individual trial.

A direct loop test reaches 1, 5/4 and 25/16 on the updated arc, verifies
the zero-weight penalty, and refuses at the third quote. Extending the
planned horizon after refusal leaves both ledgers unchanged. A separate
test compares successful and refused whole trials against the preceding
implementation and checks the combined allowances.
