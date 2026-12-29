# Private review of On the Structure of Unique Shortest Paths in Graphs

[Exact paper, arXiv 1804.09745v3](https://arxiv.org/pdf/1804.09745v3) · [Public predecessor](https://unique-shortest-paths-lean.greg-bodwin.chatgpt.site) · [Claim register](CROSSWALK.md)

**Disposition.** Greg confirmed on December 27 at 10:41 a.m. Pacific that V and Π are finite throughout. All 44 numbered entries and 143 supporting rows in the [register](CROSSWALK.md) have a disposition under this scope. The original text is unchanged. The predecessor's InfiniteScope module is retained as a historical diagnostic outside the hypotheses. It has no role in the finite theorems.

The v3 text was read using the web reader. Its PDF digest comes from the reviewed companion. Numbered definitions, author conventions, background results, cited work and open questions are distinguished from internal proofs. Entries marked Disproved identify the specific false inference or statement. They include repeated appearances of a single claim. They should not be counted as distinct failed theorems.

## Author decisions applied together

- Treat every system as finite. Word occurrences, indexing and multiplicity are separate from equality of the resulting sets.
- Color both local sides of every edge oppositely. Use graph-hosted comparisons without adjacent self-steps in the matrix argument, including Lemma 3.10. Arbitrary words in the boundary calculus may still contain such steps.
- Use the approved existence proof for real reductions, the algebraic proof of positivity, and only the colorful image for the criterion allowing boundary. For closed surfaces the symmetric exclusion remains.
- Keep the undirected commodity incidences directed and aggregate opposite loads. Use the approved undirected construction and the alternative construction of Lemma 4.3. It permits rematching, copies and new gray routes. When deleting a vertex for Lemma 4.4 expand the shortcuts.
- For 1.17 and 4.8 add acyclicity of the shifted system. Its order may differ. The printed statements remain explicitly refuted. This is the substantive shift correction and no other hypothesis has been added to those statements.

## Finite supporting arguments

For the introductory observation, Perturbation.unique chooses one sufficiently small positive change of each price simultaneously. For a finite family of nonzero route-difference vectors, induction avoids the corresponding zero hyperplanes inside any nonempty open set. The original strict comparisons persist there. A positive change makes every previously nonnegative cycle positive. Minimization on the finite simple routes followed by flow decomposition proves strict optimality against arbitrary other walks with those endpoints. This proves the deterministic existence assertion, with no probability distribution presumed. A missing route cannot be created by changing prices, and a negative cycle can persist under small changes.

In Figure 1 a loop has no internal split, and either deletion leaves the empty family. For the inconsistency, deleting a word leaves one simple prescription, covered by LP.small. Deleting any vertex, or splitting the only word of length three, leaves only simple short words. FiniteSteps.all_short realizes every such family. Further reductions preserve the witness by 1.4. For Figure 2 a kernel computation checks intervals, independently of the obstruction. FiniteSteps.reversal_example proves both outcomes for ac and cba. FiniteSteps.isolate restricts a realizing graph to used arcs, so deleting isolated vertices makes no change.

For Fact 3.8 take two units of flow from 0 to 6 via 3. The decompositions 01346 with 02356 and 01356 with 02346 have the same load, including at both common terminals. For Lemma 4.4 the identity on abc, axd, dc satisfies the full shadow test. After removing x, adc competes with abc. An equal-length original lift filtering to adc would already be adc, which lacks an original ad step. The walk axdc supplies the longer lift. This refutes the blanket length claim while the approved proof handles exactly the competitors lying in a shadow.

## Three checks of the reduction argument

### Page 13, Fact 2.6

Take just the directed cycle u → x → v → u with costs 10, 20, −29. Its lap costs 1, so its three single-edge words are uniquely shortest. Add the prescription uv. The new family remains simple and consistent. The old simple-path costs are −29, −19, −9, 0, 10, 20, 30. Their minimum positive gap is 9. Taking ε = 2 passes the proposed bound, yet the new direct price 30 − 2 = 28 gives the cycle u → v → u cost −1. The old prescriptions now have cheaper walks. PrintedTests.gap_test checks the arithmetic in the kernel.

**Minimal fix.** Work in a complete positive-cycle witness. For a missing required direct step use a price just below the distance, choosing ε below both the positive simple-path gaps and all simple-cycle costs, ignoring empty bound families. A new simple cycle uses the changed arc at most once. Expanding it along the old shortest route restores at least one old positive cycle cost. The same expansion of a simple competitor either contains a positive cycle or is a simple old route. A prescribed word with the changed side already present benefits as much as any simple rival. If the prescribed word omits it, equality on expansion would require both endpoints in order on that word. Consistency with the new direct word excludes that possibility. This argument is optional. The existing Lean proof via rigidity already proves the fact.

### Page 14, a skip can restore realizability

Give the words 013 and 123 unit weights. One uses 13 and the other requires 123, so the two competing segments cannot both be strictly shortest. Splicing yields 0123. The directed unit-weight chain realizes that single word. All three words have at least three vertices. The result is independent of whether trivial words are removed first.

**Minimal fix.** Delete the implication that a skip merge preserves strong metrizability. Keep boundary preservation and the observation that a simple consistent input has no skip. SkipAudit.lean proves the unrestricted compatible splice formula, its weighted form, the closed-subwalk split identity, the rejection test and the counterexample.

### Page 14, unrestricted real reduction can continue forever

Let t = (√5 − 1)/2. Then 0 < t < 1 and 1 − t = t². Start with 0121 of mass 1 and 0131 of mass t. Use the first 01 of the heavier word and insert the entire lighter word. The first merge creates 013121 of mass t and leaves 0121 of mass t². Split the merged word at its last two occurrences of 1. This restores 0131 of mass t and adds cycle 121 of mass t. On the next round interchange 2 and 3. Round n thus starts with the two active masses tⁿ and tⁿ⁺¹. The untouched cycles accumulate by addition of coefficients. Every finite stage has finite support. Each merge uses the actual minimum, and each split consumes the entire merged term.

Descent.infinite_run constructs both moves and validates all states for every natural n. The initialized words are not semisimple. The counterexample concerns the absence of a priority rule. It does not disprove a rule requiring all possible splits before every merge, nor does it refute existence of a reduced representative.

Even for integer masses the printed potential can increase if a skip is taken before splitting. The words 0112 and 131 have unit mass. The adjacent pair 11 allows insertion of 131, giving 01312. Only the noncycle counts toward the printed sum. Its length increases by one, whether length counts vertices or steps. This observation uses the unrestricted word convention of §2.1. The infinite run above avoids diagonal steps altogether.

**Minimal fix.** Restrict the termination claim to rational masses and retain the existing real existence proof by minimizing arc load on semisimple representatives. For positive rational masses clear denominators once. A word with n positive steps costs 2n−1 units per integral copy. A singleton costs one, and each remaining vertex costs one. Count diagonal steps. A proper split of a+b steps into a and b positive steps reduces the cost by one per copy. A merge of a and b steps into a+b−1 steps does the same. A trivial deletion or isolated vertex deletion has positive cost. The budget at the start thus bounds the number of moves.

RationalSteps proves the common denominator exists, that scaling preserves the minimum and subtraction, and that every word is simple, a simple cycle or properly splittable. The length identities and the bound are checked on a multiset of step counts. To pass from words to this multiset, retain a copy of its length per scaled unit of each word. Grouping identical words has no effect. The residual mass is part of the unchanged multiset, and the consumed copies give the displayed transition. This projection forgets labels and allows additional transitions. A skip consumes two distinct terms or disjoint portions of mass. This avoids double-spending a term that might skip itself.

## Topology and source fidelity

### Page 8, oriented lifting

The path-system consequence of the double-cover sketch now has a direct formal proof. Punctures.lean gives a connectedness argument for the complement of finitely many points in a connected surface. SurfaceLift.linked uses it after removing vertices. If face pairs split into two nonempty groups closed under ordinary matches, the two finite unions of closed face disks cover this complement and cannot meet there. Interior points determine one face. At a side, both incident faces belong to the same group, including on closing sides. Each group has an interior point, a contradiction.

TwoSheets.lean duplicates each indexed face in both orientations. An endpoint match determines a bijection of two sheets, and every ordinary side match has its own sheet bijection. The choice is valid on loops as well. Reversing a word reverses the order of its side positions. A nonempty connected component projects onto every base pair because both forward and reverse directions of each matching lift. Sew its corner quotient using the recovered construction. SurfaceLift.oriented_lift returns a directed surface realization and a vertex map. The two projected image sets agree with the **entire** original systems modulo reversal, and the two colors remain distinct both upstairs and on projection. This is stronger than obtaining an obstruction on a proper subset. It does not claim that the constructed topological space maps two-to-one onto the original surface, nor that both directions must occur in one component of an orientable base.

### Page 8, boundary cycles and caps

RimBalance.lean gives a permutation of the actual unmatched directed occurrences. Tail and head counts coincide by cancellation, and the edge signs come from the bordered surface. Its orbits give edge-disjoint closed directed trails. If a simple-cycle partition is desired, split a repeated-vertex trail at two visits and induct on edge count. A gray cap alone would have no endpoint mark. The number of gray faces would also exceed the number of colorful faces, which precludes a perfect matching. Use the approved colorful-only boundary criterion and the predecessor algebraic proof of 1.14. No cap operation is assumed.

### Pages 28–29, what goes wrong with fixed matches

The following example meets the reduced-input setup in §4.2. List the colorful words in order.

    acd  bzda  cazb  dbc  azf  aeg  bzg  bef

Use the reduced gray family

    azd  zbz  bca  cdb  dac  aef  azg  beg  bzf

The colorful words are simple and consistent. The supports are disjoint, neither family contains a skip and both cover the same vertices. The gray cycle zbz has zero endpoint contribution. The two boundaries agree, so the colorful family is nonrealizable by 3.12. Attach zbz at z in azd as allowed on p. 25, producing the following matched readings.

    azbzd  bca  cdb  dac  aef  azg  beg  bzf

Match closing sides by index. Each ordinary label occurs once per color except az and bz. For these match the two occurrences in opposite index order. At the two z corners, the ends of az, the starts of zf, the ends of bz and the starts of zd force the following chain, with indices counted from zero.

    Q0[1] = P4[1] = Q7[1] = P1[1] = Q0[3].

Thus no assignment of new vertices respecting these matches can make that gray word simple. PrintedTests checks the finite lists, slot bijections and forced equality. Pairing.no_split proves the general orbit obstruction. The separate Python verification checks connectivity, links, reduction and boundary directly. This example addresses the fixed-incidence procedure, not a claim about every maximum or every possible rematching.

**Minimal fix.** Use the previously authorized replacement in place of the proposed split, explicitly allowing a change of matching, copies and gray routes. A requirement to preserve an arbitrary original gray multiset under rematching would be a different assertion. The simultaneous restricted exclusion theorems and the minimal shadow tests of the predecessor remain unchanged.

### Page 31, footnote 12

DagCriterion.lean implements the directed cycle as a first edge plus a simple return word, including the one-edge loop. Successive splits expose all selected two-vertex words without losing previously exposed ones. If no such subsystem exists, reachability is antisymmetric. Extend that partial order to a linear order. Conversely, subsequences of an increasing word are increasing, so splitting and deletion preserve the order and cannot leave a cycle. This is separate from the previously disproved circular-shift assertion.

## Independent checks and remaining scope

DiagramChecks reads the existing Lean word definitions for Figures 3–6, 8 and 9. It matches closing sides by index and ordinary sides by directed endpoints except in the unordered Figure 8. Each simple face visits each of its vertices at most once. At each vertex the incidence graph connects all visits and gives each visit degree two, hence a single circle. The dual is connected. In the oriented examples the two adjusted readings agree at every seam. In Figure 8 a chain in the signed dual joins opposite signs of the same face, obstructing a global orientation. The Boolean checks use kernel reduction. The bounded search only adds neighbors along actual incidences, so success supplies a connection regardless of whether that search bound suffices for other inputs.

The independent verifier in independent_checks.py reconstructs the incidence lists without invoking Lean. It checks circular links and connected dual graphs for Figures 3–6, 8 and 9, and computes orientability by lifting face adjacencies to signs. Euler characteristics are respectively 2, 2, 2, 0, 0 and 2. Only Figure 8 fails orientability. By the classification of compact connected closed surfaces, the zero-characteristic examples have torus and Klein-bottle type respectively. This is an application of background mathematics outside the kernel. It does not identify particular drawings up to an explicit homeomorphism. The same verifier checks 512 rounds in the exact ring generated by t and checks the fixed gluing above. The universal descent statement is proved by Lean, independently of this finite computation.

The supplementary calculation enumerates 9,820 directed graphs on three vertices without negative cycles, allowing absent arcs and costs −1, 0, 1 or 2. It checks simultaneous tie breaking and arc omission on 53,070 reachable distinct pairs. It checks 18,864 splits, 54,135 merges, 1,764 rational pairs and the decomposition and deletion examples independently of the formal proofs.

For the introductory algorithmic observation on pp. 8–9, FiniteSteps.separation proves the strict feasibility equivalence. A complete graph with ordered optional intermediate vertices already yields exponentially many simple comparisons by choosing subsets. One may scale a feasible finite strict system to unit margin. Give cycle rows margin equal to cycle length instead, still equivalent by finite scaling. Subtract one from each arc price and test for a negative cycle to separate these rows. With none, the original prices give strictly positive cycles. For each simple prescription, exclude each of its arcs in turn and test shortest alternatives against prescribed cost plus one. Every different simple route with those endpoints omits some prescribed arc. A singleton has no alternative simple route. A cycle separation test and at most one shortest-route test per prescribed step therefore suffice. The actual decision theorem uses the smaller explicitly bounded LP of 3.11. This supplies a mathematical separation argument, without a Lean complexity or LP solver claim.

The inherited model still uses two-sided coloring, loopless hosts, marked occurrences and a local homotopy formulation of orientation. No comparison with a particular library CW type or local homology, nor a reorientation theorem for arbitrary previously fixed disk coordinates, has been proved. These are stronger equivalence questions than the explicit v3 statements. The corrected shift result and other previously approved decisions are documented in the project README and register. The mathematical recheck and independent calculations do not constitute external human sign-off.
