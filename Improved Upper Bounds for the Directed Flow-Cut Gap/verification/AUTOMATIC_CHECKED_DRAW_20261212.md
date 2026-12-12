# A finite fair tape and a literal cut from any parsed graph

`AutomaticCheckedDraw.draw` takes the original frame and a bit tape.
It constructs the [automatic checked family](AUTOMATIC_CHECKED_FAMILY_20261212.md)
and samples one of its cuts. No external multiplier, oracle, factor,
graph classification or acceptance certificate is required.

For each parsed graph, let s be its actual list length and b the number
of binary digits in s. The budget `bitsNeeded` is b². On a tape of at
least this length, `draw_enough` proves the output decodes to a cut of
actual arcs separating every original demand, with precisely the unused
suffix. At most b² bits are consumed. Malformed graph frames are refused.

For a fair tape of exactly that budget, `fair_marginal` bounds the
unconditional probability that each edge e occurs in the decoded mask
by 80 efg(n,W) w(e). This includes the event that all b trials reject
and the sampler defaults to the first slot. The ideal uniform family
has the sharper coefficient 40. The default costs at most a factor
of two in this argument.

`slots_bound` and `bits_bound` give explicit envelopes from the source
length. `draw_paid` proves one fixed polynomial bound for recorded
charges in graph frame length, including sampling and output writing.
This leaves the same uncharged internal operations as the family builder.
In particular each reached exhaustive proposal reports one unit despite
potentially exponential execution. The proof supplies neither complete
addressed bit time nor a general vertex-near-linear list bound.

The literal test on one unit arc checks a first-try draw that consumes
four bits, rejection of all sixteen bits followed by the valid default,
the exact suffix in both cases, short-tape refusal and malformed input.
All eleven cuts on this instance have the same mask. The two draws
are distinguished by their consumption and suffixes.
