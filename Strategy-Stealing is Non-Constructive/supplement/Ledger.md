# Strategy-Stealing is Non-Constructive [Lean formalization]

Private author supplement to the reviewed single-tape checkpoint. The reference is [Bodwin and Grossman, arXiv 1911.06907v1](https://arxiv.org/pdf/1911.06907v1), 15 November 2019. Locations refer to the labelled 422-line extraction. Its SHA-256 is `a655e21141d74a70fa9423de0d3777db93fa5e7f5a3e299500e50a83b058787c`. The binary PDF remains unverified. The extraction, which is excluded, was checked against the eight ranges in the sealed source record.

## New correction for the authors

**Page 2, lines 72–84, including footnote 1.** The argument for arbitrary games assumes that failure to force a win implies that the opponent has a winning strategy. The convention on page 1 allows draws. The missing condition matters even with finite, alternating play, complete information and winning leaves for both players.

Consider an opening choice between a draw and passing control to P2, who then chooses which player wins. P1 can secure the draw. P2 can defeat any attempt by P1 to win, but cannot prevent the immediate draw. In the paper's role-choice game neither role wins. The opponent cannot force a win there either.

A minimal revision is to replace “for any combinatorial game X” in this argument by “for any such game X in which one of the two players has a winning strategy.” Having no drawn leaves is sufficient and stronger than necessary. Keep the first-mover convention of X independent of the chosen role.

RoleChoice.lean uses any finite tree of nonempty finite move lists and terminal outcomes P1, P2 or draw. It names P1 by true. At a turn of the player whose strategy is being tested, a winning continuation must exist. At an opponent turn every move must lead to one. Choosing P1 inserts a unique forced reply by the opponent so original P1 moves next. Choosing P2 exchanges the winner labels, leaving original P1 to move as physical Second.

* Role.exact_answer equates each winning opening to the corresponding role having a strategy against every opponent response.
* Role.sharp is the necessary and sufficient condition for a First win. Role.no_second is unconditional. Role.decode holds for every role when the source is decisive, and Role.repair specializes it to trees without drawn leaves.
* Role.obstruction formalizes the example above. Role.nodes_choice counts exactly 2s + 2 nodes for a source tree with s nodes. This explicit tree bound makes no generic hardness assertion for succinct encodings. A hardness transfer for an arbitrary representation requires an efficient wrapper for that representation. Neither numbered hardness theorem uses this informal reduction.

## Additional checked claims

**Lines 203–219, rejected one-copy construction.** OneCopy.objective is exactly the two role tokens and a single set of cells. OneCopy.dual covers complementary hands. OneCopy.tokenHex proves, for every positive square partial board and either color, that the corresponding token wins exactly when that color can win moving next. The matched-token subgame is transported in both directions. A reply on a free cell allows the other token and an immediate win (OneCopy.bypass). Thus “must claim b” describes the only block of the token pair when play continues. It does not force that reply to be the unique optimal move in an already lost game. A token can itself end play on an already decided board. OneCopy.both proves that both tokens are optimal under the stated next-mover hypothesis. OneCopy.ambiguity checks b on two 1 × 1 boards with opposite DecisionHex answers, one blank and the other already Blue. This rules out decoding the winner from that token alone. Lines 220–289 use two copies and are intact.

**Lines 142–143, short certificates.** The informal assertion of nonmembership in NP would need more than the hardness theorem. Search and decision also require different formulations. ShortWitness.lean proves a precise conditional obstruction. Suppose a total deterministic polynomial-time predicate is sound for verifying replies to valid queries and that a polynomial in query length bounds the joint length of some valid answer and certificate on every valid solvable query. Then for each deterministic PSPACE language, the same query machine followed by that checker verifies either label with polynomially bounded witnesses, accepting a label exactly when correct. In particular both yes and no instances have short certificates for their respective labels.

Short.output_length bounds any k-step output by 2k bits from the head-position range and initially blank output. Short.pack_length accounts for three unary lengths and their three data fields. Short.consequence bounds the guessed lengths, packed input and verifier clock by substitution, using the universal reply quantifier for soundness. Short.maker and Short.order retain Reisch22 and Grier27 respectively. Short.obstruction states the contrapositive given a language lacking this two-stage property. The proof does not assume such a language exists. Identifying these two-stage verifiers with ordinary NP verifiers uses standard polynomial-time composition. No unconditional complexity separation is proved.

**Lines 355–368, Figure 4.** Take X to mean that the player to move wins after removing the bottom-left square alone. Order.branches identifies the minimum opening with ¬X and the existence of a winning nonminimum opening with X. Every nonminimum deletion already includes the minimum. Chomp.figure4 connects these exact alternatives to the poisoned game for all positive rectangles with at least two cells. The game value is X ∨ ¬X. This is a statement about outcomes, without a claim of literal tree identity. The poison-only exception remains.

## Remaining ledger

| Lines | Assessment |
|---|---|
| 5–10, 15–40, 68–71 | Abstract terminology is resolved by hardness and promised-domain search upper bounds separately. The TFNP discussion and motivation supply no additional reduction. |
| 41–51 | CompleteHex proves exclusivity and existence of a crossing on every full positive square and the empty-board strategy. The move simulation accounts for already-held cells. |
| 54–67, 113–118 | Steal.Chomp.literal12 in Poison.lean corrects the 1 × 1 exception. Order.minimumWins quantifies over every finite order with a minimum. |
| 87–96, 144–150, 348–354 | The printed one-way isomorphism permits a Second win. The original six-cell witness and minimality stand. The same permutation exchanging both hand objectives suffices for the no-Second-win inference. Draw-freeness alone does not fix one-way symmetry. The identical-family subclass in Theorem 1.5 is unaffected. No formal efficiency claim for bounded players follows. |
| 97–105, 108–136 | Live queries and containment of an accepted subset, including nonmonotone circuits. Optimal means win before draw before loss. The promised identical draw-free subclass and the relabelled problem both have the proved hardness transfer. MPMove asks for any winning move, including singleton targets. |
| 137–141, 151–188 | Survey and cited results. The examples use identical families or true exchange. A wording nuance at line 159 is that on a 1 × 1 Hex board the two hand objectives coincide. This observation is separate from the verified empty-board theorem. No blanket assertion for every small value of a survey parameter is used. |
| 189–202, 290–297 | External decision-hardness premises only. Reisch22 requires positive square partial Hex with Red next. Grier27 requires explicit finite poset winner determination. Both use deterministic polynomial-time table output with a bounded dimension. Neither source completeness theorem was reproved. |
| 220–289 | Figure 3, Lemmas 2.3–2.5 and Theorem 1.5. The proof permits a spare move if a simulated reply is unavailable or a copy is exhausted. On terminal sources a token may immediately win. Every optimal output is b exactly on a negative DecisionHex input. The extra uniqueness of r on positive inputs remains an additional result. |
| 298–330 | Order.allMoves preserves the winning status of each original move and characterizes the new minimum. Every permitted reply is covered, including ties and the empty source. |
| Both reductions | Single.theorem15 and Single.theorem18 each fix one deterministic machine and polynomial per language before the input is chosen. Every generated query is valid and has a reply. Every accepted reply has the correct first bit. The bound T + 1 + C(T)(4C(T) + 10) ends at query generation. Upper bounds concern separate typed space solvers. |
| 331–347, 369–387 | Illustrations, discussion, open questions and proposed directions. The bounded-player and specific-game discussions yield no further numbered hardness theorem. A statement about a unary decision language does not by itself transfer to multivalued move search. No new research question or cited result is claimed here. |
| 388–421 | References. |

## Verification and use

The sealed base is included byte-for-byte with SHA-256 `a57503204f09a01c90e1d072e4f2fdc1d7b20f1fcde426955ced70265ba7db36`. The package preserves the base's 58 modules and 3,223-declaration audit separately. Four additional modules have their own audit. The transcript records a strict build against the already compiled base, a recursive axiom and unsafe declaration audit, per-module replay for all additions and standalone fresh replay of RoleChoice and its Init dependencies. The earlier base audit and replay are in the included ZIP. No combined fresh replay is asserted here.

Run `sha256sum -c MANIFEST.sha256` and `python3 review.py` in this folder. The optional argument to review.py is the original labelled extraction. Python independently scores all 243 trees through depth two with at most two children, checks both tokens for all 31 monotone dual goal pairs on zero through three cells, and checks Chomp through 8 × 8. These checks complement the general proofs.

With Lean 4.34.0 and leanchecker on PATH, run `python3 verify.py PATH_TO_COMPILED_BASE` using a trusted directory containing the original .lean files and matching .olean imports. With no argument the verifier builds its own base imports from the sealed source archive. No network or third-party Lean libraries are required.
