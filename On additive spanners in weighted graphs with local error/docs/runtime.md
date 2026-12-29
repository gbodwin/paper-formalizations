# Polynomial construction in the pinned abstract

**Program versions.** This page describes the earlier mean-cap DP.packed. See [the corrected program](corrected.md) for Raised.wide_packed, its two four-times-mean caps, the edge coefficient 3846400 and its two extra operations per trial.

## Scope

The abstract of arXiv 2103.09731v2 at L19–51 says that the five preceding spanners can be constructed in polynomial time. This is an internal assertion. L267 discusses prior experiments. The paper specifies no computer, exact arithmetic encoding or source of physical randomness. This release gives finite algorithms for the five abstract bounds on **positive rational** input. The real-weight existence proofs are unchanged. The operation model below combines executable counters, replayed comparison bills and padded scans. It treats exact scalar operations as primitives and proves separate bounds on operand size. It gives no compiler, practical speed, total bit complexity or physical entropy guarantee.

| Abstract result | Executable entry | Checked scope |
|---|---|---|
| 1.1 and 1.2 | Finish.run | Frozen-seed ordered completion, exact errors and edge counts, earlier [scan proof](ordered.md), new decision operands |
| 1.5 | DP.packed | Original clipped rates with integer parameters, size caps and bounded rejection. Meter.all_costs gives a simultaneous probability and deterministic work bound |
| 2.1 and 2.2 | Lamp.run | Prim, tree or capped light seed, minimum-peak all-pairs completion, output and work bounds |
 
The separate 1.3 and 1.4 constructions are outside that sentence's list. This supplement leaves their analyses unchanged. In particular the 489600 coefficient still belongs to the distinct existence argument.

## Minimum tree and two lightness procedures

The table consists of unique undirected non-loop edges of strictly positive weight. The caller gives any root in Fin n and positive rational ε. Connectivity of the input is a promise in the contract. The program rejects malformed tables and nonpositive ε. It does not test the connectivity promise. The root entails n ≥ 1.

Prim.grow repeatedly scans all ordered pairs, filters to edges leaving the current vertex set and takes the earliest minimum in vertex order. Its proof tracks a residual edge set linking every vertex back to the current set. For any starting connected comparison graph, follow a simple residual path from the new vertex to the old set. Delete a crossing edge. The part of the path on the new vertex's side reconnects that endpoint to the enlarged set, so the linking invariant survives. The selected edge costs at most the deleted edge. Induction proves connectivity, validity, at most n−1 edges and minimum weight among all connected edge sets. These are the MST properties used here. The older existence proof over subsets is absent from the executable. The sum of pair inspections and frontier entries is at most (n−1)2n².

Let M be the tree weight and α = min(1, ε/4).

* False mode starts with the tree. Lamp.run_spec gives +εW and weight at most (2+135/α)n times any connected spanning weight. For 0 < ε ≤ 4 this is (2+540/ε)n. The bound follows the linear inverse-ε dependence at L1121–1141. The tighter count uses the identity between volume at (2α,W) and volume at (2,αW). With zero endpoint error the close threshold is only 2αW. Four levels now suffice even for very small ε.
* True mode uses d = ⌈n^(1/3)⌉ and the d cheapest incident edges per vertex where available. Add those satisfying n·w ≤ d·M to the tree. Lamp.prepare_spec proves the weight and neighborhood guarantees for this seed. With B = 2+27(⌈4/α⌉+1)/α, the result has +(4+ε)W and weight cubed at most (4B)³n² times the cube of each connected spanning weight. The singleton conclusion follows without division by M.

This direct weighted proof replaces the normalized subdivision and per-vertex budget in the printed algorithm. The two seeds can differ. On the unit four-clique from root 0, Prim gives a star. Here d = 2 and the cutoff is 3/2. Edge 23 is absent from the capped seed and the final four-mode output. With the printed normalization, each non-tree edge costs 2/3 and the budget 4^(2/3) can afford both incident non-tree edges at each leaf. Earlier proofs cover the budget variant and metric transfer separately.

Both modes compute minimum-peak shortest paths and process n² ordered demands by peak, then distance and vertex order. They include diagonal pairs. The computed threshold uses min(4,ε) and weakens to the requested guarantee. Every shortest tie is protected. On failure the program buys the chosen route. Lamp.action proves this union equals buying the trimmed middle and charges it using the mass argument. The gain telescopes in Lamp.phase_spec.

## Cost model

Let e be the number of input rows. A unit is a bounded local operation at a scalar or a position of a scan. Dense weight, adjacency, membership and edge-set updates are primitives. Lists used for search tables and priority records are charged by positions, including linear lookup allowances. Exact addition, multiplication, comparisons and quotient or remainder are scalar primitives. A scan position can include a fixed number of these. Powers of variable exponent may be built by one multiplication per exponent step. Reuse each computed table, each decoded labeling and the common radix bases. Supply words are inputs. The model prices reading the digits used. It excludes acquiring entropy.

Reported probes, slots, visits and tests are actual algorithmic counts or counts proved equal under replay. The remaining scan terms are prescribed padding. The proof bounds their explicit sum. The identification of each padded term with the corresponding dense implementation is a mathematical cost-model choice. There is no operational simulation of Lean lists, finite sets, memory allocation or integer libraries, and the independent diagnostic replay is outside the algorithm's cost.

### Ordered and lightweight programs

For 1.1 and 1.2 see the [detailed schedule](ordered.md). For 2.1 and 2.2 substitute n² demands into the ordered scan model. Lamp.phase_work proves exactly 2(n−1)n⁴ neighbor positions. Its first-pass count uses the number of records and the per-table formula. Later restrictions come from the actual recorded graphs. The comparison bill has at most that many key tests and at most 2(n−1) times the tests in operand edge occurrences. Lamp.cost includes Prim's meter, the light-edge selection meter bounded by n(n+2n²), degree scans, the tree sum, the price filter, validation and ordered completion. Lamp.ceiling is an explicit polynomial of order O(n⁶+(e+1)²). Some slots, including the generic seed allowance in the ordering polynomial, are deliberately unused.

### Randomized +4W

In this section p denotes the requested confidence exponent, not a demand count. For n > 0 set r = ⌈n^(1/5)⌉, d = r², k = floor(n/r⁴), j = floor(log₂(n²))+1+(p+1) and q = p+1. Use a uniform tuple of q packed binary words. The finite exceptional set has size at most 2^(−p) times the input space. Off that one set all pairs satisfy +4W together. The output always consists of valid edges with |E|⁵ ≤ (979200 j)⁵ n⁷. All deterministic ceilings apply even on the exceptional set. See [the original executable analysis](four.md) for the two kinds of exhaustion. For inverse-polynomial failure p may be chosen of order log n. The polynomial cost is in n, e and the numeric confidence parameter p.

The following quantities expand the Lean definitions in Radix, Padded and AllCosts.

* H = 2(3n²+3n) bounds either tape horizon. J = n²+1+(p+1) bounds j. There are at most F = 1600J trial positions.
* Each label denominator is at most 3n. Each word needs at most B = 2(3n²H)F binary positions. Meter.power_code bounds the stack modulus by 2^B and every supplied value strictly below 2^B. Meter.radix_bits covers intermediate radix powers. Meter.first_code and second_code reduce a label access to four digit projections x / m^i mod m and one quotient or remainder to split the pair. This costs nine quotient or remainder steps and at most J+1600+H+n exponent steps after the common setup. The model charges this allowance on every sampler operation, including those needing no digit extraction. At most Bq bits are read.
* The sampler performs at most F(6+(3n+1)2H) charged operations. Seeds use the same initialization as Finish.start after erasing the probe counter. The per-trial frame covers seed scans, collecting the two sets, both destination lists, row headers, extracting first edges or filtered connector paths, and merging output masks. It charges all trial positions, including timeouts. Validation, degree and radix preparation and word tests are separate.
* At most n root tables and n connector tables are used per trial, with k ≤ n. A layer has n(k+1) rows. Each row contributes n neighbor positions and at most one stop option. The slot ceiling is S = F(n·n³ + n·n³(n+1)). Each slot allows a scan of up to n(n+1) previous entries. The key bill counts comparisons and operand edge occurrences separately, bounded respectively by S and 2nS. Meter.erase_trace proves equality of the ordinary and metered table rows at each depth. Meter.stack_ok aggregates over the actual accepted root sets and restricted connector sets. Meter.packedBill_ok includes failed decodes.
* Meter.all_costs proves the final inequality against Meter.allowance together with the probability, error and edge conclusions. The explicit polynomial simplifies to O((e+1)²+n⁴(n²+p+1)(n³+p+1)). The simplification is explanatory. The formal bound is the expression in Padded.lean.

### Operand sizes

Fits b permits nonnegative numerators and positive denominators up to and including 2^b, so b+1 digits may be needed. Suppose every input weight and the rational ε fit b. Meter.offer bounds the length of every proposed path in a budgeted table, complementing the earlier peak and hop lemmas. Meter.dp_bits covers its price and sublist sums, and Meter.path_bits covers any path of at most n−1 edges. Price sums fit (b+1)n and peak weights fit b. Meter.cap_bits handles the tree sum and cross-multiplied seed condition. Meter.coefficient covers both ordered and both lightness thresholds. For A = n+(b+1)n+(9+b)+b+1, Meter.decision bounds the budget by Fits A and Meter.test_bits bounds both integer cross-products of the route test by 2^(2A). The general Fits.cross covers scalar comparisons. These are size bounds for mathematical operands, not a count of internal big-integer or reduction steps.

## Independent checks

A separate AI reviewer examined the new algorithms, the printed reading, the rescaled potential, the two different seeds and the cost model. The independent CostCheck statements expand minimum weight, output guarantees, comparisons and probability scopes. The Python tests enumerate spanning-tree candidates and simple paths on small connected graphs, compare exact edge masks and recompute charges. They also check the metered full-budget tables, one exhausted word supply and triggered edge purchases. Tests provide no proof premises.

The 27 lightness fixtures include a 12-vertex corridor between two unit cliques. The four mode restores a weight-6/5 shortcut after one failed test, with 456192 neighbor positions, 57365 comparisons and 339166 operand edge occurrences. The exhaustive comparison oracle matched all 27 outputs. scripts/ExampleLight.lean prints n, root, mode, ε numerator and denominator, tree and seed scans, visits, candidate count, failed tests, neighbor slots, comparisons, operand terms, scheduled units and ceiling, then the tree and output masks in input order.

The additional sampled tests cover two individual trial bills and an exhausted packed input. A separate optional diagnostic recomputing a complete 1600-trial bill for a nonempty supply under the interpreter was stopped after six minutes without output. It is excluded from the test counts. The bounds for all supplies are proved in Lean. The prior packed graph example is unchanged. The diagnostic count function recomputes portions of the trace and is intended for inspection.
