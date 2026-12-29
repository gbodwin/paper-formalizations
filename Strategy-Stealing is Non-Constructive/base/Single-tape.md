# One-tape polynomial-time query generation

This extension addresses the computational step in Theorems 1.5 and 1.8 of arXiv 1911.06907v1. All short Lean names on this page are relative to Steal.Single unless another namespace is given.

**What is proved.** Fix an arbitrary deterministic source transducer M, a polynomial t, and any fixed program p in Code.Prog. Whenever Code.TM.outputs t x a holds, simulation proves that compiler M p halts on x within budget t p and writes exactly the unary, false-delimited bit stream of p.run a []. The bound holds for any qualifying table a. In particular the postprocessor has no extra table input. Walk.unique and uniqueOutput show that two bounded halting runs on the same input cannot produce different answers.

**Why it suffices.** Hard quantifies first over every language L decided by a deterministic polynomial-space machine in Code.PSPACE. A single finite machine and polynomial are then fixed for all inputs x. Its output must be a valid query with a nonempty set of replies. For every permitted answer stream, the leading bit is true exactly on L. This is a one-query search reduction. The oracle response and the single bit observation are outside the query-generation clock. Allow one further observation step if counting the test. Oracle solution time is excluded.

## What the machine can do

Control.lean defines a two-way tape indexed by integers. A transition inspects the state and scanned cell, changes that cell only and moves at most one position. A missing transition means halt. Walk.stop allows unused budget, and Writes separately requires a halt. Linked and compile implement structured control with jumps to numbered instructions. Every branch and loop guard costs a step.

Sheet.lean and LinkTape.lean use a product alphabet. For n work tracks there are two ternary fields for input and output, a home flag and n Boolean flags. The alphabet therefore has 18 × 2^n possible symbols. The lists flags and alphabet enumerate the finite symbols. The control modes are the original states plus the instruction addresses and one exit. chart_ok proves exact agreement of the finite table with the transition function. The alphabet and state count can be large, but both depend only on the fixed program and source machine. The transition function receives just the current state and the symbol under the head. Counter values are represented by marker locations. The final output track starts at the final head and is blank beyond the last bit. Work and input fields may still contain data.

FrontTape.lean checks all three head directions against the source machine's list zipper. Earlier halting is absorbing in the source semantics. The linked machine begins the second stage at that halt, leaving its head at the source table header. One step initializes home and all zero markers. The prefix certificate allows unrelated data to the left and after the table. The split at the halt avoids implementing a clock or guessing the dimension.

## Exact resource accounting

Let m be the input length, T = t.atN m, and C(N) = (cost p).atN N. The source promise includes a.n ≤ T. The whole deterministic machine takes at most

    T + 1 + C(T) × (4 × C(T) + 10)

transitions. SingleTape.lean defines this polynomial syntactically by substitution. The front uses at most T moves. The launch uses one. The remaining term follows from the following checks.

* Probe.lean and Sweep.lean encode counter j by a single marker at distance s j from home. An increment costs at most 4s j + 6 steps, a clear at most 4s j + 4, and a write with output length l at most 4l + 3. A comparison looks for the first of two markers, and an equality-to-one test looks exactly one position to the right. All are ordinary scans.
* Lower.lean bounds every counter and output length by the initial bound plus the number of counter operations. Run.lowered converts a budget u starting from zero to at most u(4u+10) tape transitions, including return scans and all loop tests. The intermediate Exec and Run relations certify upper bounds. Neither supplies input advice to the target.
* Count.lean, Lookup.lean and Fetch.lean read a table in row-major order. The first bit at zero-based indices x,y is at N+1+x(2N)+2y. Prefix.pair proves agreement at both bits. If either index is outside the table the result is zero without a cell read. The uniform address charge is N(4N+10)+6. The entire fetch charge adds 2N+1 for the dimension and 9 for the remaining tests, decoding and cleanup.
* BinaryOps.lean and Expr.lean maintain live loop indices below the scratch region. exprOK covers every term, including missing indices, constants and arithmetic successor. Scratch tracks are restored. For the Boolean operations only a value of one counts as true.
* Translate.lean proves buildOK with the original ordered nested-loop semantics. For body charge B, a loop costs N(B+2)+2 operations. Emitting v costs 3v+4 after expression evaluation. The static polynomial uses v ≤ N + e.overhead. Sequences sum the costs and conditionals budget both arms. The fixed finite control suffices at run time.

## Fidelity and limits

TapeResults.lean uses Code.SearchHard, Code.Readback.Faithful and the proved stream encoding. The first bit tests the first unary word. Blue token b and the new minimum both have zero tags, so either indicates a negative source answer. Readback rules out an ambiguity from multiple typed preimages. The proofs retain the draw-free identical-circuit restriction for SMMMove, also cover its general promise, and treat the empty source poset. Theorem 1.5 does not use the invalid inference following Definition 1.3. The earlier six-cell witness and two-way objective-exchange repair are unchanged.

Reisch22 assumes decision hardness for positive square partial Hex positions with Red to play. Grier27 assumes decision hardness for explicit finite posets with downset deletion. Each is a separate deterministic many-one source hypothesis using the stated table encoding and polynomial clock. The crossing theorem is proved. There is no appeal to a nondeterministic computation model. No simulation in the reverse direction, conversion to a literal three-symbol alphabet, rejection of malformed inputs or single-tape implementation of the separate typed space solvers is claimed.

## Independent execution check

The ten checks in transitions.lean.in call the compiled delta function with a separately implemented list zipper. They use hand-written input bits and expected output words. They never call Prog.run to generate the expectation. The test front end moves left, leaves a mark, returns and performs a stationary write. Three trailing bits deliberately remain beyond the table. The tests check halting, leading output position, exact bits, absence of stray output and the time budget. They include complete poset programs for the empty order, singleton and two-element chain, the two Hex input headers, cell values zero and two, invalid coordinates, missing indices, Boolean branches and empty output. The Hex header tests cover the wire-list portion. The full Hex program is covered by the general Lean theorem and the independent game and serialization checks in crosscheck.py. No full-size Hex transition benchmark is inferred.
