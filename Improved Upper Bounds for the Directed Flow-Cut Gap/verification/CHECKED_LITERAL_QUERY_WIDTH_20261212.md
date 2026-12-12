# Derive the priced oracle's query width from the literal frame

Lean derives a bound for every original rational field from
successful parsing of the graph frame. Scaling and clipping
give the bound on its reweighted fields. The numeric precision
comes from the supplied factor and multiplier.

The literal checked constructor's recorded budget now needs
the oracle fee bound only for the proved query widths on the
decoded reweighted corridor. The result covers all reached
calls, including the call that fails validation. Its width
formula includes the actual planned number of rounds.

The budget covers the original guard, the reached parse and
the reported oracle fees. Full bit costs of the reweighting,
validation, price maintenance and output and an efficient
general cut implementation remain separate obligations.
