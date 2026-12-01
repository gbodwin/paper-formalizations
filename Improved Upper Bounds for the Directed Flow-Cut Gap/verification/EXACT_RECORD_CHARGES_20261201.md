# Closed-form binary copy and comparison charges

Encoding and decoding a binary word have exact width-based charge
formulas. The comparison charges for the overlap and for the suffix
checked after one of the two words is exhausted.

Lean proves that the compiler replacements preserve the complete
value and fee of each operation, including the smaller or empty word
cases. The copied dispatcher and checked preparation use the
replacements for scalar, cell, register, label and frame copies and
natural-number comparisons. The logical execution retains its earlier
full-run equality and polynomial recorded-work bound.

The existing dispatcher fixture exercises the compiled path on all
nine opcodes, repeated collection, a wide instruction table and a
growing heap. These are finite executable checks. The complete
addressed-machine bit-time bound remains open.

[Compiled dispatcher fixture](CachedCopiedDispatchSmoke.lean)
