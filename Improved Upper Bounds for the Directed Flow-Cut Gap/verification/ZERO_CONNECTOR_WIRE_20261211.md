# Literal zero-connector graph sampler

`RationalZeroConnectorWire` uses the original threshold graph parser. The
explicit demand field is empty and the checked solver derives demands from
the encoded lengths. Preparation checks the zero-or-half-weight guard and
the original endpoints of all conflicts linked by zero-weight arcs. It
returns a reusable two-slot family on acceptance.

On an accepted frame, drawing from any nonempty tape uses its first bit,
separates all original threshold demands and returns the full unread suffix.
One fair bit realizes the exact prepared law, with marginal on each original
arc at most its weight times the universal factor at the original total.
Malformed graph frames, a failed guard and an empty tape yield no cut.

The executable fixture covers successful literal parsing and checks the
precise suffix. It also covers refusal on a zero-weight shortcut, malformed
frame and empty tape. The proof applies to the checked subclass. The general
exact-factor and complete addressed bit-time obligations are separate.
