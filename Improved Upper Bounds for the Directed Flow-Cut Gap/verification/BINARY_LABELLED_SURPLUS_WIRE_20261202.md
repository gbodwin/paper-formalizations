# Original graph and binary-label sampler

The entry accepts the existing original rational graph bitstring with an
empty explicit-demand list. The caller also supplies an alphabet size `k`
and a separate list of binary label words. `BinaryLabelRows` reads each
reached word with a binary range comparison against `k` and exact binary
decoding, including padded zeros. The label list must contain one word per
original vertex.

`LabelledSurplusWire.draw_spec` preserves the complete typed optional output,
sampler fee, prefix consumption and unread suffix on every literal tape. Its
recorded-work bound includes the reached original graph parser, binary label
reads, label layout and metered draw. It uses the source length, number of
label words, maximum of word width and alphabet width, and numerical trial
count. `draw_encode` proves the combined graph and label encoder roundtrip.

The typed label and per-block budget checks still apply. The literal fixture
returns a demanded arc and preserves `1010` after four bits. It exercises
malformed graph bytes, label count, out-of-range values, inconsistent labels,
tape exhaustion and a completed zero-trial rejection. Complete structural
bit time and the unrestricted dense original-factor guarantee remain open.
