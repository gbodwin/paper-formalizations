# Shared checked mass for short fallback decisions

One scan with checked adjacency and weight indices supplies the mass for
the unit and near-unit decisions. The unit decision comes first.
The near-unit decision reuses the same mass after a unit refusal.
Only an accepted short-family construction runs. When both decisions
decline, the previous checked downstream fallback is reached.

Lean proves equality of the ordered cut lists, complete literal frame
and unread tape. The combined source-length bound includes the recorded
cost of checking the shared mass, classifying it and running the reached
construction. Malformed source pays no short-family fee.

The native fixtures preserve four unit cuts, nine near-unit cuts and the
complete result and downstream fee after short refusal. The bound covers
recorded work. Fully addressed-machine runtime, efficient general exact
factor computation and the unrestricted dense original-factor family
remain open.
