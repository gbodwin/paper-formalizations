# Binary list access for the graph samplers

BinaryFamilyDraw counts a nonempty list using binary increments and trims. Counting the resulting word produces the binary trial limit. Rejection returns either no sample, an accepted word, or the default key for entry zero. The sampler walks the stored list with a binary zero test and predecessor. It uses no array conversion or host index to select the entry.

RejectionIndexWidth.index_length bounds the stored key length by the bit length of the list size, even for accepted words padded with high zeroes. BinaryFamilyDraw.draw_value proves exact agreement on every tape, including incomplete draws, the default flag, the reported offset and the remaining suffix.

For s entries and b = bitLength(s), the two counts and lookup add at most

    (s+1) (68 (b+1) + 12) + 6

recorded steps over the rejection loop. BinaryResidualDraw.draw uses this sampler with the measured forward factor scan. BinaryListSolver proves the same decoded mask and suffix guarantees and the same fair-tape bound of 80 efg(n,W) w(e) for the original total W. The source-length and support-sensitive recorded-work bounds gain a factor of at most five. The exponential search term can still dominate.

BinaryJointDraw.draw uses the short-list construction with a blank paid mask. It agrees on all inputs with JointShortDraw.draw. For the clipped preprocessing total B the bound is 16 efg(n,B) w(e). The bound with W in place of B requires the same certificate as before.

The count and seek charges include the list spine and explicit bit routines. The charges are instrumentation. A complete proof for physical storage, the remaining graph operations, and a full addressed-machine execution is still open.
