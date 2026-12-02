# Literal frame bounds and streamed canonical instructions

RationalHorizonSourceBudget bounds the shorter-horizon wire's returned
list length by a polynomial in the literal source length. The proof uses
the recorded width of the decoded input, the number of actual positive
arcs, the universal bound on the edge factor, and the width of the
rounded horizon magnitude. It applies to decoded positive-dimensional
original threshold frames. The polynomial has no numerical precision
parameter. The construction still uses exhaustive priced-cut searches,
and higher budget records still use exhaustive profile preprocessing.

MeasuredIndexedInstructionRom traverses compiler slots in a
tail-recursive loop and writes each instruction directly before the
arbitrary unread suffix. Decoding its output recovers the exact table
and suffix. The recorded bound covers the loop's address and writing
charges. StreamedCanonicalInstructionRom applies the loop to the
13,384-slot compiler, producing the identical instruction bitstring
before the existing checked loader and dispatcher. The run preserves
the full checked result with a separately bounded writing fee.
The proof charges the writer, loader and dispatch accounting.
Host computation of a compiler slot and the remaining structural
operations still require a separate bit-time bound.

The fixture verifies all nine opcodes, compares the entire canonical
stream, and runs the real dispatcher at zero fuel with a preserved
suffix. The original input/output solvers currently use the existing
paid vector writer.
