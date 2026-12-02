# Literal output frames for the original solvers

MeasuredPairedOutputCodec writes the vertex count, the outcome tag and the
payload as bits, followed by the original unread random suffix. The vertex
payload is a cut mask or an infeasibility witness. The edge payload is a
cut matrix or a possibly absent infeasibility witness. The invalid outcome
has its own tag. The round-trip theorems recover the exact typed result and
the entire suffix for every frame produced by the writer. The recorded
writing fee is polynomial in the returned vertex count.

SerializedOriginalOutput adds the writer to both original-input entries
with charged canonical instruction serialization. Decoding the optional
output gives exactly the earlier result on every original source and tape.
The proof extracts the returned dimension from the actual original parser.
A successful output has a vertex count bounded by the source bit length.
This gives a polynomial bound for the combined recorded cost in the source
bit length plus the numerical confidence parameter. Complete structural
addressed-machine bit time remains open.

MeasuredPairedOutputCodecSmoke checks both mask shapes, all outcome tags,
truncated frames, and preservation of the unread tape.
SerializedOriginalOutputSmoke begins with original encoded inputs. It
checks an empty vertex cut, a genuine zero-price demanded edge cut, the
full four-bit suffix in both, and refusal of a malformed source.
