# Reusable addressed mask storage

Preparation installs a decoded cut mask once in the addressed trie. Every subsequent lookup batch reuses that heap, pays for its checked row-major addresses and addressed reads, and returns the queried flags in order with the prepared state's unread input. Lean proves separate modeled bounds for installation and a batch and proves that lookup succeeds for every batch on the prepared heap.

The executable fixture sends two batches to the same prepared heap, distinguishes the two off-diagonal cells, and preserves the supplied input in both results. This is a subroutine for decoded masks. The full certificate wire's reuse and remaining addressed-machine obligations are separate.
