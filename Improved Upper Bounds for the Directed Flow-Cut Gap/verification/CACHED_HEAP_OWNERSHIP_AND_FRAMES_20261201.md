# Heap ownership and framed original inputs

The copied dispatcher recovers the allocation address before appending.
Lean classifies each advanced instruction by its heap effect. Allocation
and request append one cell. The other advanced instructions preserve
the heap. The dispatcher transfers the exact snapshot charge using
this classification and the new heap. Checked preparation refreshes the
charge from the returned heap through an array fold.

The dispatcher preserves the entire run and its earlier charge on all
input tapes and fuel values, including reached failures and collection.
Generated C passes ownership through the allocating branch when the
input state is exclusive. Shared states retain the array copy fallback.

The two framed literal-input entries use this fractional dispatcher
and the cached plan reader. Both rounding modes run through addressed
shortcut rows and row frames before final price selection. Lean proves
equality of the complete optional output, including the unread tape,
with the checked original entries. The recorded-work bounds are
polynomial in the source length plus numerical confidence. The same
valid-parse, comparator and fair-tape conditions govern the correctness
and probability guarantees inherited by these entries.

The work models still include typed representation conversions and
outer operations with specified charges. Complete addressed-machine
bit time remains open.

[Cached dispatcher fixture](CachedCopiedDispatchSmoke.lean) ·
[Framed original inputs](CopiedFramedWiresSmoke.lean)
