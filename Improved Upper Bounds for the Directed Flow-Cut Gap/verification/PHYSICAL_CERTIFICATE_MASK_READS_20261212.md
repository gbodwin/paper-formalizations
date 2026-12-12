# Physical addressed reads of one decoded certificate mask

The subroutine packs one decoded upper mask as one-bit words in the addressed trie, computes each checked row-major position, and gathers the requested words from the actual addressed state. Lean proves that the words match the stored flags in query order, that the state's unread input equals the supplied input, and that the modeled operations are bounded by a polynomial in the vertex dimension and query count.

The executable fixture covers repeated and nonconsecutive queries, the empty mask, and unread-tape preservation. The full certificate wire still uses the checked vector-read route. Connecting the trie reader and accounting for all other operations of the complete checker remain separate obligations.
