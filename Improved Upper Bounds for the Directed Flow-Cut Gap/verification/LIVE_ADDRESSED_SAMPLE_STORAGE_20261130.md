# Live addressed sample storage

`AddressedLiveSampleStore.start_spec` reserves the sample indices once. Each successful write runs the fixed 103-slot program, extends the heap, and updates the root of the sample trie. `AddressedLiveSampleLoad.load_spec` runs the fixed 19-slot emitter on that heap and restores the output variant and its three fee fields. The arena tracks the sum of encoded payload lengths, which bounds every stored word and determines sufficient read fuel.

`PaidVertexAmplification.runWithLiveSampleStorage_refines_of_paid` assembles these operations around the scored amplification. It saves each reached sample before the next call and restores the saved fields in reverse order. The proof preserves the selected result, ties, fees, and unread tape, including runs that exhaust their tape during a sample.

`AddressedSampleFramePairedWires.vertexWithLiveSampleStorage_refines` and `edgeWithLiveSampleStorage_refines` give equality of the complete optional result with the corresponding scored original-input entries. Each recorded-work bound is polynomial in source length plus numerical confidence. The companion fair-tape lemmas carry over the law for the same exact parse, feasible comparator, and supplied tape conditions. The programs here account for the sample storage stage. The complete addressed-machine bit-time obligation also covers surrounding round and score control.

The native checks exercise extended heap prefixes, exact wide fee fields, padded addresses, missing payloads, and out-of-range writes. Separate executions check successful amplification and first- and second-sample exhaustion. The original-input fixture checks a single-arc edge cut, the internal cut of a three-vertex path, the exact unread tape, and parser-only rejection.
