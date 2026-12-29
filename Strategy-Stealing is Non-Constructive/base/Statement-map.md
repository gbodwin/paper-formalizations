# Strategy-Stealing is Non-Constructive [Lean formalization]

Target is Bodwin and Grossman, [arXiv 1911.06907v1](https://arxiv.org/pdf/1911.06907v1), dated 15 November 2019. References below use the paper's printed numbering.

* Definitions 1.3, 1.4. For a finite universe, a player's win predicate is containment of a set accepted by their circuit. The promise in 1.5 uses identical circuits, hence identity relabelling. Winning and optimal first moves coincide in the constructed games because a forced win exists.
* Definition 2.1 and Theorem 2.2. Start with any partial Hex coloring, Red to play. Terminal states included. The external input is Reisch's hardness. Connectivity extends monotonically with more stones.
* Figure 3 and Lemma 2.3. Two copies of the free cells and two fresh tokens. The shared circuit accepts both tokens, red token and Red on either copy, or blue token and Blue on both. Every partition has a winner.
* Lemma 2.4. If Blue can force a win as second, taking b wins and every other move loses to b. Account for pre-owned moves, exhausted copies and tokens claimed out of order.
* Lemma 2.5. If Red can force a win as first, b loses to r by concentrating on an untouched copy. Include the case where neither copy admits any play.
* Theorem 1.5. One oracle query. For every valid optimal reply, return yes exactly when it differs from b.
* Definitions 1.6, 1.7, 2.6 and Theorem 2.7. All explicit finite partial orders, normal play with downset deletion. Grier hardness is external.
* Theorem 1.8. Adjoin a least element m. For every winning reply, return yes exactly when it differs from m. Include the empty source.
* Theorems 1.1 and 1.2 are introductory examples. The general claim following Definition 1.3 has a separate checked counterexample. Footnote 3 brackets upper bounds. Section 3 poses questions. No empirical experiment is part of the two reductions.

## Declaration index

All names below are relative to Steal. The paper uses printed page 1 after the title page.

| Paper location | Declaration | Coverage |
|---|---|---|
| pp. 1–2, Theorem 1.1 | Hex.theorem11, relabel, Hex.crossFlip | Empty positive square Hex, transposition of both colors, with the Hex theorem discharged by Hex.Parity.crossing |
| p. 2, Theorem 1.2 | Chomp.literalCounterexample, Chomp.literal12 | Positive sides m+1, n+1. First wins iff m+n is positive. Poison.lean proves equivalence to the safe-square poset. |
| p. 3, Definitions 1.3–1.4 | Force, determined, Circuit.wins, Winning, Best, best_iff | Alternating finite strategy trees with early win and live opponent turns. The reduction uses only identical circuits. |
| pp. 3, 5–7, Theorem 1.5 | Hex.theorem15, Code.smm_hard | Semantic reduction in Circuit.lean, encoded search hardness in StrategyStealing.lean |
| p. 5, Definition 2.1 | Hex.decision, Hex.win, Hex.Reach, Hex.winDual | Every partial marking, including terminals. Top to bottom is Red. Left to right is Blue. |
| p. 6, Figure 3 and Lemma 2.3 | pair, lemma23, Hex.implements | Complementary winners for every partition, stronger than no draws |
| p. 7, Lemma 2.4 | blueDefense, lemma24 | Blue victory implies b is the unique winning move. Lemma 2.5 excludes b in the other case. |
| p. 7, Lemma 2.5 | redDefense, lemma25 | A winning Red strategy rules out b. Existence of a winning opening follows from pairFirst. |
| pp. 7–8, Theorem 1.8 | Order.theorem18, Code.mp_hard | Explicit downsets, adjoined minimum, transport of outcomes, arbitrary winning reply |
| pp. 3, 7, Definitions 1.6–1.7, 2.6 | Order.Result, Order.total, Order.unique, Order.minimumWins | Normal play on any finite partial order, explicit relations encoded as a Boolean matrix |

## Proof review

A Force proof has a terminating victory, a legal chosen action, or one continuation per legal adversary action. An adversary node requires at least one available move. If the owner has already won, pruning at that node gives the paper's immediate-stop convention. A terminal enemy victory can never be passed over. The finite determinacy proof erases a legal choice from a covering list at each step. On the constructed games Dual rules out simultaneous wins on disjoint hands and gives a winner on exhaustion.

The two copies use exactly the uncolored cells. Initially colored cells appear only in the circuit tests. A virtual hand may be a subset of the real one. An already owned response restores the invariant without claiming a duplicate. Defense.blocks allows spending the spare turn on any free tile. If a board runs out, no nonexistent move is required. For a non-token opening followed by b, failing to take r permits the immediate two-token win. Taking r leaves the pending board response available or already covered. After b then r, the first subsequent cell move leaves one untouched board for Red. The proof treats an already completed board separately through the terminal rules. The original proof does not require uniqueness for Red’s winning openings.

For the poset proof, cutting the new minimum alone leaves the original game. Cutting any old element leaves precisely the embedded old residual poset. Order.transport proves preservation by induction on an entire strategy tree. The empty source yields the singleton target. The Chomp exception does not contradict the minimum-poset theorem because a bar containing only poison leaves no minimum after the poison is removed.

## Bounds and cost model

Write N = n² with n positive, and F for the number of blank cells. The circuit universe has exactly 2F+2 distinct names. Reachability on the six-neighbor board uses N synchronous rounds, with 4N registers per round for both colors on both copies. Hex.sound and Hex.complete prove equality with inductive path existence. The fixed-point proof counts reached cells and uses a strict increase before stabilization.

An expression counts one per literal, input, register reference or Boolean connective. Each assignment adds one marker. Each register update costs 4N+7 expression nodes. The final expression uses 16N+15. Thus Hex.buildSize gives N·4N·(4N+8)+16N+15 per circuit. Two identical copies are printed. This is a node count. It excludes the wire list and name lengths. The poset transformation on n elements emits one dimension word and (n+1)² Boolean relation words. These explicit bounds implement the paper's polynomial transformations. The article gives no numeric running-time constants.

Code.hexCorrect and Code.posetCorrect prove exact equality between emitted words and the formal inputs. For the circuit stream, tags 0 and 1 denote binary AND and OR in prefix order, 2 a Boolean literal, 3 a register read, 4 an input, 5 an assignment, 6 and 7 layer boundaries, 8 an input declaration, and 9 the output. Tag 10 denotes NOT in the extended circuit language. Register names have four fields. Input names are [0] for b, [1] for r, or [2,copy,row,column]. Poset indices are zero for the new minimum and i+1 for original index i.

Code.PSPACE uses deterministic finite-control machines with a two-way tape, binary symbols and blank. The stored interval measures space including the input. Code.DecisionHard expresses polynomial-time many-one hardness into a dimension in unary followed by two bits per table entry. Code.SearchHard allows a clocked TM front end, one fixed bounded-loop word program on its output table, one promised query, and one test of the reply's leading word. No answer is selected by an existential choice in the decoding condition. All permitted answers must give the right bit.

Code.polynomial bounds execution in this streaming model by a polynomial constructed from the syntax. A loop repeats exactly the table dimension times. Code.output_bound bounds output length, Code.wordBound bounds each emitted word by the dimension plus a program constant, and Code.tableLength gives n+1+2n² input bits. Code.substitute and Code.transfer compose the clocks. The word implementation reads the table by index. The next section describes the alternative scanning implementation.

## Bit-cost implementation of the reductions

The namespace here is Steal.Code.Tapes. BitTape.lean, BitEval.lean, BitProgram.lean and BitHard.lean interpret the same fixed program over tapes of Boolean symbols. The header is unary. The body is a row-major array of pairs of bits. Work counters are unary. Output words use a run of true bits followed by one false delimiter. A reply with first word zero begins with false, so the decision bit requires only the first output bit. The tape calculations operate on the bits themselves. Natural numbers in the Timed pairs record charges and are not data used to choose a branch.

Let n be the table dimension, K the static program overhead and T the word charge on that table. Theorem simulation proves equality of the output bit stream and the serialization of the word output. It proves both bounds

    1+T ≤ bit charge ≤ (1+T) · 100(n + 2n² + K + (n+1)² + 1).

For table access, less compares two unary words by advancing heads together. Rows are skipped one dimension-counter pass at a time, two bits per cell. Each lookup is charged conservatively for traversing the data and rewinding counters. All literal sizes and work-tape indices are fixed by program syntax. Execution sweeps a unary counter for each loop. Streams record emitted bits in order, so composition concatenates the output traces. The model counts these operations by the specified sweep charges. It does not count the time taken by Lean's list implementation.

Theorems bit_clock, stream_injective, answerBit and equivalent connect both search-hardness formulations. The reverse direction of equivalent refers to the bit implementation of the given bounded-loop syntax. Theorem restricted shows why a universal reverse compiler is impossible for this syntax. A bit transducer can copy just the table header twice to emit a single word of value 2n. The word bound n+K precludes this for every n>K. This is distinct from the usual polynomial equivalence of unrestricted Turing and RAM models.

## Search upper bounds

| Component | Principal declarations | Verification |
|---|---|---|
| Explicit control | DFS.step, DFS.execute, DFS.root, DFS.inspect | Deterministic search stack with a position, pending move, and suffix of untried actions. A finite path returns the same answer as the recursive specification. |
| Posets | Order.solve_correct, Order.search, Storage.mpStorage | One downset deletion per ply. Empty means loss. The root returns an actual winning move when there is a minimum. |
| Circuit evaluation | Compute.eval_eq, check_eq, layerSpace, Storage.bankWidth, gateWidth | Postfix stack execution, synchronous layers, initial empty register bank. The proof bounds every operand-stack prefix and the encoded names held in successive banks. |
| Winning sets | Compute.hit_correct, subsetPath | Enumerate subsets of the hand, one inclusion decision per input. This works for non-monotone Boolean circuits. |
| Maker-Maker semantics | Compute.mm_correct, candidate_ok, answer_ok | A win test followed, if necessary, by a non-loss test. If neither is possible, any legal opening is optimal. Empty boards resulting in draws do not count as wins. |
| Combined workspace | Compute.nested, Code.smmBudget, Storage.liftMain, Storage.upper15, Storage.upper18 | Subroutines run with caller storage retained. The chosen move meets the same answer predicate used in the hardness proof. |

The input length B is the length of the actual word stream after bit serialization. For the two typed query formats, slotBound B is 4(B+10)². For Maker-Maker, a game stack with n inputs needs at most (n+1)(2n+7) slots, and a subset stack for a hand of size a needs at most (a+1)(a+7). Search proceeds sequentially, with no cache of positions or subsets. The combined allowance includes 4m circuit slots, 3n further slots and 20 constant slots, with m counting the nodes and assignments in both circuits.

The packed position representation adds one list tag per move and counts the encoded identifiers. Each name fits within B bits. The poset stack bound is 4(B+10)²(B+2)+2 bits. For Maker-Maker the two stacks, register banks, postfix code and Boolean operands are covered by 4(B+10)²(B+2)+4B+4 bits. The bank and code estimates use the actual serialized input, including unary names. These are bounds on the defined workspace of the search procedures over a read-only, well-formed input. They do not specify a parser, a low-level memory allocator, or a compilation into one physical tape.

The unrestricted solver correctness lemma Compute.maker_space allows distinct circuits of the same wire and register types, including games with draws and negation. The final packed theorem specializes to the promise subclass used for the hardness result. Code.Identical requires that the empty hand does not win and that every partition has a winner. This sufficient promise includes every output of the reduction. Existence of a winning move is a theorem, Identical.live, derived from these properties. It is not a field of the input.

## Additional semantic audit

* Definition 1.3, extraction lines 87–95. Six.lean and Counterexample.lean prove Six.witness and Six.noExchange. The formulas use the same gate shape with renamed wires. Theorem corrected13 requires a permutation exchanging both objectives. Theorem dualExchange proves that the missing implication follows automatically under complement duality. Merely requiring no draws is weaker, as the witness shows.
* The full-coloring Hex theorem is proved in CompleteHex.lean. Similarly, the construction of partial-board winning predicates, the reachability algorithm, transposition and its effect on strategies are all internal proofs. See Scope.md for the exact source hypotheses and exclusions.
* The search convention follows footnote 3 by separating hardness and the move generator. Storage.main15 and Storage.main18 are conjunctions of these two claims in the stated models. They avoid identifying a multivalued search problem with a decision language.

## Reviewed revision

The main claims are in Results.lean. Code.hardness15 and Code.hardness18 now additionally require the answer relation to be determined by the actual query bits. The proof of each of these assertions, Faithful, is unconditional. This is important because the formal input types carry naming functions and logical certificates that are invisible to a move-finding oracle.

* **Lines 87–95.** Family.Iso has a permutation with inverse and the equivalence for every accepted set. Its induced bijection on accepted sets has inverse preimage. Family.Iso.forward proves the same equivalence for hands containing those sets. Family.Iso.reverseWins adds just the reverse exchange of winning objectives under that same permutation. Family.Iso.square_iff says exactly that applying it twice preserves the first winning predicate. Family.Iso.repaired excludes a Second win. Family.Iso.opening gives a winning opening when the finite set is covered, no empty hand wins and every partition has a winner. Family.Iso.involution supplies a convenient sufficient special case. The condition concerns the objectives, so redundant supersets need not match in the reverse direction.
* **Sharpness.** Six.sameSyntax proves exact circuit identity after renaming. Six.failedAt exhibits the missing direction at 03, which maps to 02. Six.sharp proves that the witness attains the least possible universe size for any one-way isomorphism allowing Second to force a win. Its lower bound requires no draw-free hypothesis. This is a new observation for review, independent of either reduction.
* **Lines 97–105.** Code.General.Query includes two distinct circuits in the sense that equality is optional. A witness that a permutation of the input wires transforms the first circuit into the second is required. Relabel.same checks each connective, synchronous layer and output. The query has at least one wire and its initial position is live. No draw-free, objective-exchange or winning-opening promise is imposed. Code.General.exactEmbedding proves equality of printed queries and answers for the restricted instances. General.upper gives both search traces and the same 4(B+10)² slot bound for arbitrary such queries. The more detailed packed bit trace is specialized to Code.Identical.
* **Lines 264–285.** blueReply and redReply prove the indicated token response itself is legal and winning, including the check that the initial move has not already won. No prescription to continue past an immediate victory is used.
* **Lines 298–330.** Order.reflect recovers the source outcome from each embedded outcome. Order.allMoves identifies all winning openings in the target. Exactly the original winning moves survive among original elements, and the minimum wins iff the source is losing.
* **Representation.** Readback.roundTrip parses the word stream back to both circuits over their printed names with a fuel of at most the stream length per outer call. This is termination fuel, not a running-time estimate. Readback.toWins transports containment even for non-monotone circuits. Readback.simulate transports entire strategy trees. Readback.generalFaithful, smmFaithful and mpFaithful identify the answer sets whenever query bits are equal. The poset proof recovers the matrix entry by entry. No classification of malformed inputs is needed for these promises.

Reisch22 and Grier27 remain explicit inputs. This revision strengthens the interface to the specified bit-stream oracle. The transition-level result below uses a deterministic finite product alphabet on one tape. It preserves this oracle relation.

## A stronger consequence of Figure 3

Unique.lean contains the following strengthening. The original hardness results are in Results.lean. As an additional result, Hex.uniqueToken gives the entire optimal-answer relation for every positive square input. Red wins iff r is the unique optimal move, and otherwise b is the unique optimal move. Lemma 2.5 only rules out b in the Red case. To exclude a cell opening x, Second replies r. If First now takes b, the position is identical to the one reached after b, r, x. The untouched-copy proof applies. Any other legal continuation lets Second take b and win immediately. An already completed Red path may end play when r is taken. See redCellReply and redUnique. The new proof was added after the original proof of Theorem 1.5 and is not used in it.

## Deterministic query and bit-only answer relation

Stream.lean provides the deterministic controller. Code.Stream.theorem15 and theorem18 strengthen the top-level statements to a deterministic query function from bit strings to bit strings. For every decision language L in Code.PSPACE there exist M, t, p and a polynomial budget, fixed before quantifying over the input x. Code.Stream.controller runs M up to the front-end clock t(|x|), reads the unary header and the indicated body, and applies the bit implementation of p. Code.Stream.front proves that the bits consumed agree with the original existential table certificate. Halting is absorbing, so a shorter accepting run gives the same result. Code.Stream.agrees identifies all bit answers with the original typed answer set. In particular, no unprinted promise proof or choice of a preimage of the serialization can affect correctness.

Code.Stream.Hard asserts the budget, validity of this query, nonemptiness of its answer set and correctness for every answer bit string. If L(x) holds then the first bit is true, and conversely. The one-call query cost includes the polynomial front-end time bound, the bit charge of p, one bit test and a separately defined scan allowance 10(s+1)² on the length s of the right tape. The bound s ≤ |x| + 2t(|x|) is proved in rightBudget. This explicit allowance is part of the model. The proof bounds that charge and proves exact parsing on valid outputs. It does not compile the scan to individual TM transitions.

## Full Hex crossing proof, lines 41–46 and 248–261

The crossing argument concludes in CompleteHex.lean. Hex.Parity.existsCross in Crossing.lean labels each cell by its color and whether its starting side can reach it. Adjacent cells of the same color agree on reachability. Mark edges between reached Red and reached Blue. The parity around each elementary triangle is even. Combining triangles gives the same parity along opposite routes around the square. In the absence of both crossings the top and left boundary contributions disagree while the other two vanish, a contradiction.

Separate.lean and CompleteHex.lean prove disjointness. A red path prefix induces a Boolean parity at each blue cell by counting red edges crossing the horizontal cut above it on the left. The initial top stone gives the starting contribution. A local edge calculation shows variation between adjacent blue cells depends only on the current endpoint of the red prefix. When the endpoint reaches the bottom, variation vanishes, but left and right boundary values differ. No blue crossing is possible. The proof applies for every positive side, including one.

Hex.Parity.crossing combines the two facts. Hex.emptyBoard and Hex.exactOpening require no external result. Code.Stream.main15 requires only Reisch22. Code.Stream.main18 requires only Grier27. The earlier factorized theorem statements remain available.

## Single-tape query generation

For lines 97–105 and 120–127, Single.theorem15 and Single.theorem18 in TapeResults.lean instantiate the identical draw-free, general and minimum-poset problems. Their respective source premises remain Reisch22 and Grier27. The additional space results address footnote 3 on lines 125–126. The reductions preserve every permitted answer, including the optimal-move convention from line 102. The [compiler guide](Single-tape.md) traces the proof from the original programs through the transition table and gives the polynomial. This implementation reads the table directly. It avoids requiring a transition-level implementation of the accounting function in Code.Stream.controller.
