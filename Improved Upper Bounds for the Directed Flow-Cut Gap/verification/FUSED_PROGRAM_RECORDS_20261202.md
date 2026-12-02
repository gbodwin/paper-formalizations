# Fused instruction and record copies

Lean proves that traversing an array directly gives the same copied
records and charge as making the intermediate list. The proof applies
to copies that transform the record values as well as identity copies.
Compiler equalities also cover binary indexed lookup, append, and
replacement on the copied sequence.

The cached dispatcher imports the compiler equalities for its
instruction-table installation. Its checked run satisfies exact
result equality and the recorded-work bound. The fixture exercises all
nine opcodes, the last address of a wide instruction table, repeated
collection, and 50,000 heap appends. [Dispatcher fixture](CachedCopiedDispatchSmoke.lean)

The recorded instruction and sequence costs still use the reference
accounting. A complete addressed-machine bit-time theorem for the
original inputs remains open.
