# Cache continuation and live-heap lookups

`ReusableAddressedHeap.run` preserves the exact dense cursor and bounds each reference width by the actual current heap length across a run of the closed addressed interpreter. `seed_spec` makes that physical heap available to the existing charged packers. The bound includes saved registers as well as current arguments.

`AddressedArrayContinuation.run` reuses the actual prior result root and logical extent pointers. Preparation appends only new command records and a binary reservation count. The actual 244-slot interpreter appends its result and preserves the heap prefix, tape and decoded caller stack. The proof charges this preparation, each reached interpreter step and the halt attempt.

`AddressedCachedHeapContinuation.twice` starts from a supplied cache and initialized legacy data, executes two consecutive cache appends and uses the first set of written arrays as the second source. The final heap retains the original and intermediate roots. Both cache layouts match the reference and the total logical extent advances by six times the original cell count plus twenty-five. The typed cache supplies the counter operands for each append, and the continuation takes the logical extent in literal binary form.

`AddressedPayloadObservation.read` performs a paid lookup on a supplied live heap and represented trie. It appends just the normalized query key, runs the 19-slot interpreter, and returns the exact emission and terminal label. The query run preserves its input heap, cursor and tape.

The executable cases chain two genuine addressed appends, check padded pointers and both counter arrays, and read empty and absent entries through padded query keys. Feeding addressed counter reads directly into the append and integrating it across the original solver remain open.
