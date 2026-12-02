# Paid canonical instruction serialization

MeasuredInstructionWriter writes all nine opcodes and charges the opcode,
register, recipe and bounded binary address fields. The measured result has
the same bits as the existing instruction encoder with the supplied suffix.
The address cost uses the bit width of the instruction table's slot count.

MeasuredInstructionRomWriter extends the encoder to a typed vector of
instructions. The round trip returns the whole vector and the entire unread
suffix. The proof bounds the combined recorded writing and reading charge.

MeasuredCanonicalRomWriter serializes the 13,384 typed checked instructions,
feeds the resulting bits to the existing loader, and runs the checked
dispatcher. The result agrees with the supplied-ROM dispatcher and adds
exactly the recorded writing charge to that result's charge. The compiler's
production of the typed checked table is a separate input to this proof.

ValidatedOriginalWires supplies vertex and edge entries that use this writer
for the fractional plan. The pointwise refinements preserve the complete
optional output for every source and tape, including the unread random bits.
The combined recorded charge has a polynomial bound in source bit length
plus the confidence parameter. Complete addressed-machine bit time for the
surrounding composition remains open.

MeasuredInstructionWriterSmoke checks every opcode, the unread suffix, and
a run of the full canonical table with zero fuel. OriginalWrittenRomSmoke
runs both entries on original empty graph encodings and checks that each
returns an empty cut with the complete supplied tape.
