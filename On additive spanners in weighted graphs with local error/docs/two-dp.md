# Deterministic +2W by finite relaxation

Use LocalError.TwoDP.run L P. L lists positive rational weights on distinct unordered nonloop edges of Fin n. P is a finite set of ordered vertex pairs. Invalid tables are rejected. An empty demand set returns an empty graph with zero charges. The program also accepts n = 0. Every listed weight is preserved by the lookup.

    lake build LocalError.TwoOperands
    lake env lean -DautoImplicit=false -DwarningAsError=true --run scripts/ExampleTwo.lean

## Selection and local error

* Put d = ceil(p^(1/3)), with p = |P|. Form the same d-light seed as the earlier greedy implementation. For each distinct target of a demand, store one table giving a cheapest route from every reachable start. A cell compares total rational weight first and peak second. At a remaining tie it keeps the earliest next vertex in increasing order. The empty route wins at its own destination.
* Each step prepends an edge to an optimal suffix. Adding one weight to the cost and taking its maximum with the suffix peak preserves the weak ordering needed for optimization. A minimum-weight walk uses at most n−1 edges under positive weights. Consequently n−1 layers suffice. For a chosen root the secondary key is hop count. This key strictly decreases along the edges used by first-hop routing.
* TwoTies.lean proves that the new and historical optimizers agree on existence and both key values in each mode. Unreachable pairs give none. The graph need not be identical. For example, a common edge of weight 5 followed by branches with weights (3,1) or (2,2) masks a suffix difference. Both routes have key (9,5). The old ordering can select the former, while the new suffix table chooses the latter. Both meet the same local benchmark.
* The plan for each demand records the missing edges and the vertices incident to the chosen path via a seed edge no heavier than the peak. A vertex hitting more than p/d outstanding plans supplies a root. Choose the earliest such vertex until none remains. At most d trees are needed. The remaining demand plans are bought in full. Their total cost in edges is at most 6nd by incidence counting. Each selected root supplies the +2W detour. Together the seed, trees and residual edges cost at most 8nd. Rounding gives |H|³ ≤ 16³ n³ p.

The historical Ordered.run remains in the package for comparison and to preserve the earlier proofs. The current examples use TwoDP.run. The elaborated-definition traversal in scripts/CallGraph.lean checks that the current programs reach their table implementations without reaching Ordered.walks or Ordered.optimum. The historical entry point checks that the traversal detects both. This test examines project definitions, independent of proof-only references.

## What the counters mean

Let h = n−1 using natural subtraction, T the number of distinct demand targets and R the number of chosen roots. Both are at most n. One table has h layers of n rows with n neighbor positions per row. The depth-zero layer has no comparisons. The volume theorem gives the sum of the underlying sweep counters

    S = (T + R) h n² ≤ 2 n h n².

Each cell has at most n extensions plus a possible stop. The measured minimum selector makes exactly max(0, list length − 1) comparisons. Its erasure is the uninstrumented ordered selector. The bill records C key comparisons and U total path lengths of both operands over those comparisons, including repeated use of a winning operand. The output contract proves

    C ≤ S,    U ≤ 2h C.

U counts the edge terms of the compared path sums in a direct evaluation. This is a logical charge. It does not count compiler optimizations or hardware instructions.

**Rational widths.** Assume each input numerator is nonnegative and both numerator and denominator are at most 2^b. This also covers the default weight 1. For every candidate of every noninitial cell in both sweeps, every sublist sum of its edge weights has numerator and denominator at most 2^a with a = (b+1)h. Its peak has bound 2^b. For operands at such a cell the two comparison cross products are each at most 2^(2a). The inclusive powers correspond to at most a+1 or 2a+1 binary digits. Adding two rationals with exponents u and v increases the exponent to at most u+v+1 by the common-denominator formula. Reduction can only decrease the nonnegative numerator and positive denominator. The proofs are in RatBudget.lean and TwoOperands.lean.

These costs cover relaxation choices. They omit input validation, seed selection, greedy incidence scans, table lookups, rational normalization work, allocation and output unions. No end-to-end time guarantee is asserted.

## Independent checks

The new test enumerates bounded walks independently on small tables. It orders them by cost, secondary key and successive suffix decisions. It computes the comparison count and operand lengths by comparing each candidate with the first minimum of its strict suffix. It also recomputes the seed, roots, purchases, resulting distances and every shortest witness. The cases include all 729 four-vertex tables over absent, 1/3 and 2/3 edges, repeated targets, empty inputs, disconnection, tree and residual purchases, differently weighted shortest ties and a table with denominators larger than 2^80.

The comparison matched 1,467 graph runs, 3,027 shortest witnesses, 139,616 neighbor positions, 26,631 key comparisons and 88,952 operand terms. Four occurrences changed the selected route while preserving its two keys. Four malformed tables were rejected. See verification/two_tests.log and the three independent raw contracts in scripts/Contract.lean.
