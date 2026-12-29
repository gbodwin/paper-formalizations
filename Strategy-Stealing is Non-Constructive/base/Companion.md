# Strategy-Stealing is Non-Constructive [Lean formalization]

Private companion candidate for author review · [arXiv 1911.06907v1](https://arxiv.org/pdf/1911.06907v1) · 15 November 2019

## What the reductions tell us

A proof that the first player wins can leave the opening move as hard to find as deciding who wins a different game. The two constructions in this paper do this in distinct ways. Each uses only one call to a move-finding oracle, and every optimal answer reveals the source answer.

**Symmetric Maker-Maker.** Start with a partially colored Hex board and Red to play. Use two copies of its uncolored cells, plus tokens r and b. Either player wins by taking both tokens, by holding r and completing Red's path on either copy, or by holding b and completing Blue's paths on both copies. The same circuit is used for both players. All partitions cover a winner. If Blue has the winning strategy on the source board, b is the unique winning opening. If Red has the winning strategy, b loses. A solver can therefore decide the source game by checking if the returned move differs from b. An additional Lean result, Hex.uniqueToken, shows that r is the unique optimal answer in the Red case. After an opening cell x, Second takes r. Taking b then gives the same position as b, r, x, and ignoring b makes both tokens available to Second in succession.

**Minimum posets.** Put a fresh minimum m below every old element. Choosing m alone gives the opponent exactly the old game. Choosing an old element deletes m and gives the opponent the same residual game that choosing that element would have given in the old game. Hence a winning move differs from m exactly when the original game is a first-player win.

The Lean proofs check both constructions and the upper bounds in the machine models described in [the statement map](Statement-map.md). They use Reisch's and Grier's source hardness results as explicit hypotheses. The crossing theorem on fully colored Hex boards and the strategy-stealing argument for empty Hex are proved in this revision.

## A distinction in the symmetry definition

In v1, the condition in Definition 1.3 asks for a permutation sending the first winning family to the second. The next paragraph infers that the second player cannot win. The following six-cell game separates the two statements.

Read 245 as the set of cells 2, 4 and 5. A player wins as soon as their hand includes one of the following sets.

| First | Second |
|---|---|
| 01 | 03 |
| 23 | 12 |
| 245 | 145 |
| 124 | 134 |
| 125 | 135 |
| 145 | 345 |
| 035 | 025 |
| 034 | 024 |

The cycle 1 → 3 → 2 → 1 fixes 0, 4 and 5. It sends each left-hand set to the corresponding right-hand set. The game is draw-free, but Second wins. For example, if First opens at 0, Second takes 1. First must take 2 or lose immediately. Second takes 3 and can then finish 134 or 135.

The following table covers all first moves. If First fails to block Second's indicated pair, Second wins on that pair. After a block, Second makes the listed next move. The remaining two squares can be taken in either order. First cannot win on either, and Second wins with the other.

| First opens | Second replies | First must block at | Second takes | Remaining | Second can finish |
|---|---|---|---|---|---|
| 0 | 1 | 2 | 3 | 4, 5 | 134 or 135 |
| 1 | 0 | 3 | 2 | 4, 5 | 024 or 025 |
| 2 | 3 | 0 | 1 | 4, 5 | 134 or 135 |
| 3 | 2 | 1 | 0 | 4, 5 | 024 or 025 |
| 4 | 0 | 3 | 2 | 1, 5 | 12 or 025 |
| 5 | 0 | 3 | 2 | 1, 4 | 12 or 024 |

**A sufficient repair** is to require one permutation that sends each player's winning family to the other's. An involution mapping the first family onto the second suffices. The proof also permits other permutations that exchange both objectives. No such exchange exists for this example. This observation leaves the paper's hardness construction intact because the two circuits are identical. It also leaves the usual transposition argument for Hex intact.

One can keep Definition 1.3 and qualify just the inference after it. Write R(A) and B(A) for the two win predicates on hands, including all supersets. The definition gives R(A) iff B(πA). Add B(A) iff R(πA) for the same π. Equivalently, R(A) iff R(π²A). In the example, B(03) holds but R(02) fails, and π sends 03 to 02. This repair does not require matching redundant supersets in the reverse direction.

**Six is the smallest possible size.** Suppose Second can force a win. Second cannot have a winning singleton because First could open on its preimage. Second cannot have two winning pairs meeting at a point. Otherwise First opens on the preimage of their common point. Second can block at most one of the two available winning pairs. Thus Second’s winning pairs form a matching. After Second’s first move, First blocks the only possible completion if it is still available. If there is no such completion, First takes any remaining cell. Second now needs at least three moves to win, hence at least six cells. Lean proves this even without assuming every partition has a winner. See `Steal.Six.sharp`.

The formal witness is `Steal.Six.witness`. Its strategy is checked by the kernel. The corrected strategy-stealing statement is `Steal.corrected13`. The stronger draw-free conclusion is `Steal.repairedDrawFree`.

## Chomp

A single poisoned square forces the first player to lose. For every rectangle of positive side lengths, First wins exactly when at least two squares are present. `Steal.Chomp.literal12` proves this directly for the game with poison. The proof also establishes that the poset model obtained by removing the poisoned square preserves the outcome.

## Verification

The source package includes a clean verification script, recursive axiom audit, independent executable checks and the exact text-extraction fingerprint. See [the scope register](Scope.md) before attributing a result to the formalization. These observations concern the pinned version and make no claim about subsequent editions.
