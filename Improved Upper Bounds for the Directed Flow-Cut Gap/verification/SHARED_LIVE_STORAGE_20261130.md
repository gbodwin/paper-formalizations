# Shared addressed storage for rows and samples

The amplifier initializes one addressed heap. The first reserved keys hold completed sample frames. A disjoint interval holds row frames and can be reused on each reached sample. The row specification preserves every existing heap cell, the logical extent, and every logical lookup outside that interval. Each successful sample is saved before the next sample starts. Both loops read their saved frames in reverse order and leave the old physical cells as a prefix of the returned heap.

`runWithSharedLiveStorage_refines` preserves both the reference result and its fees and bounds the added recorded storage work. `runWithSharedLiveStorage_refines_of_paid` derives the required field widths from the existing round and amplifier accounting, including when the tape is exhausted.

`AddressedSampleFramePairedWires.vertexWithSharedLiveStorage` and `edgeWithSharedLiveStorage` keep the paired solvers' full optional results and literal tape suffixes. Lean bounds recorded work by a polynomial in the original source length plus numerical confidence. The fair-tape statements use the corresponding parser and tape-budget conditions. The complete addressed-machine bit-time statement still requires modeling the surrounding callback and selection control.

The executable checks use two rows in the same heap as an existing sample, two complete samples, first- and second-sample exhaustion, and both positive original wire encodings with exact unread tape. The original-input fixture also checks parser-only work on malformed input.
