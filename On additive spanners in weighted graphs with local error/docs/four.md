# Executable randomized +4W graph

This earlier review describes its own checkpoint. See [the current constructions and operation model](runtime.md) for later changes.

**Version note.** The current +2W entry point is [TwoDP.run](two-dp.md). References below to exhaustive search concern the preserved Ordered.run. The [author-review guide](author-review.md) compares all current interfaces.


This checkpoint implements the graph map used in the all-pairs Theorem 1.5 analysis of arXiv 2103.09731v2. It uses the repaired clipped sampling law and the original two-sample structure. In particular, a successful tape now determines actual edges by finite rational computation. The original existential graph theorems remain available for real weights.

## Running it

    lake build LocalError.FourBudget
    lake env lean -DautoImplicit=false -DwarningAsError=true --run scripts/ExampleFour.lean

The example uses one deterministic packed word. The probability statements assume uniform input over the entire specified finite supply space. No external random generator is assumed by the Lean proofs.

* Supply a table L of unordered edges of Fin n with positive rational weights. Validation rejects loops and duplicate undirected entries. The probability and quality results require n > 0.
* `LocalError.DP.run L j q f` takes q words, each a function from bit indices to Fin 2. `LocalError.DP.packed L j q g` takes their integer equivalents. The low index is the low bit. Theorem packed_eq proves that expanding the packed words gives exactly the same outcome, including all counters.
* Invalid tables return none. On valid input the outcome records whether a word decoded, the number of words and bits read, the edge set, sampler charge and relaxation scan count. If no word decodes, the graph and both inner charges are empty or zero. If a decoded trial exhausts either label tape, that trial contributes no edges. It still pays the two sampler charges. The two ways to fail are distinct.
* The graph does not take the demand set as input. Choose any fixed set P of ordered pairs to analyze, including all ordered pairs. One exceptional set suffices for all of P.

## Exact guarantee

Set r = ceil(n^(1/5)), d = r², k = floor(n/r⁴). The implementation computes r by a bounded minimum and proves 0 < r, r² ≤ 3n and n ≤ r⁵ ≤ 32n. The slightly wider r² ≤ 3n premise handles small graphs while retaining the cap inequality. Let j be the number of blocks of 1600 trials each, and q the maximum number of binary words. Theorems run_spec and packed_spec assert

    |H| ≤ 244800 j n r²
    |H|⁵ ≤ (979200 j)⁵ n⁷
    fraction of exceptional inputs ≤ 2^(−q) + |P|/128^j.

Validity and both edge bounds hold even on exceptional inputs. Outside the exceptional set, for every (s,t) in P and every shortest host walk p between those vertices, H contains a route costing at most cost(p) + 4 peak(p). The host weights in the theorem are the actual table entries, cast exactly into the real-valued graph model.

DP.allPairs sets q = p+1 and j = floor(log₂(n²))+1+q for a caller-selected natural p. The probability that any ordered pair violates its local guarantee is then at most 2^(−p). This gives the all-pairs exponent and logarithmic dependence with an explicit confidence parameter. Restricting P improves the union bound but does not implement the separate Theorem 1.4 demand-sensitive sparsity algorithm.

## Refinement

The graph map is `DP.graphMap`. The same map is used in every trial, fixed before reading any labels.

1. Freeze H₀ using the rational d-light seed. The all-pairs specialization of dividedPlan has m = 0. Each preliminary purchase has size at most 2m, so each is empty. The proof can choose witness paths and neighborhoods to analyze a bad pair, and none of those choices is needed by the program.
2. Select roots A with the clipped rate 6d/n and bridge vertices B with the clipped rate 6/d. Both samplers use the floor-of-mean cap and the previously proved horizon. In the all-pairs proof this retains the size check described in [the sampling audit](original-rates.md). The prior repair of the post-rejection probability formula remains in force.
3. For each a in A, use a relaxation table toward a with every edge free of missing-edge charges. Buy the first edge at each reachable vertex on its minimum-hop shortest route. Theorem tree_spec proves the Rooted predicate and the n-edge bound. The proof uses the strict decrease of the hop count, so inconsistent independent path tie choices cannot cause a cycle in routing.
4. For each b in B, compute a table toward b with budget k relative to H₀. For each s in B, purchase just the missing edges on the cheapest admissible route. The bridge budget counts every occurrence of an edge missing from H₀. The program does not recompute that budget after adding the trees or any other bridge. Theorems extra_spec and bridges_spec prove the same Bridges predicate and k|B|² bound used by the previous proof.
5. Theorems trial_spec and stack_spec use the existing protected-swap counting inequalities, the explicit exhaustion rule and the repetition bound with this fixed executable map. The conditional trial size bound is 153nd. Theorem binary_spec proves equality of the instrumented output edges with Bits.fromBits applied to that map. The original finite-code transfer gives the binary exception count. The only existential choices left in the final statement are the mathematical exceptional set and a uniquely determined return value witnessed by equality to the program.

## Relaxation and accounting

A row is indexed by a start vertex and a remaining missing-edge budget. At depth zero only the trivial walk at the destination is available. A new layer considers the trivial walk and one extension through each possible next vertex. Each admissible extension consumes either zero or one unit of missing-edge budget. The chosen candidate minimizes rational weight, then hop count, then position in the increasing neighbor list. The strict prefix guarantee in Ordered.first_min keeps the first remaining tie. The proof of sweep_best establishes feasibility and optimality over every walk within the current hop and missing-edge budgets. The earlier bypass_bounds removes cycles without increasing either budget or cost. Thus n−1 layers suffice even for the constrained optimum.

For one destination and budget b, the number of inspected neighbor positions is exactly

    S(n,b) = (n−1) n (b+1) n.

The implementation stores each finite layer explicitly and reuses it. It computes one table per destination. Theorem make_slots proves that a completed trial examines |A| S(n,0) + |B| S(n,k) neighbor positions. Theorem one_spec assigns zero positions on timeout and execute_spec sums the charges. Every stack examines at most

    1600 j n (S(n,0) + S(n,k))

positions. This is a polynomial scan count. Each position can involve a linear lookup in a stored list and arbitrary-precision arithmetic. This charge excludes those costs, seed selection, allocation and output unions.

The sampler charge on the decoded stack is at most 1600 j times the earlier limit(n,d). For a label denominator t and numerator a, write h(n,t,a) = 2(n min(a,t)+t) and w(t) = ceil(log₂ t). The bit-read bound, including rejected words, is

    1600 j q [w(n) n h(n,n,6d) + w(d) n h(n,d,6)].

This counts supplied digits. The whole-stack integer representation can be large. The proofs do not count generating entropy, converting integers to tape functions or total physical runtime. The earlier deterministic +2W routine still uses exhaustive walk enumeration. The new +4W map uses no such enumeration.

## Independent checks

The three new raw contracts in scripts/Contract.lean check the constrained distance comparison, the concrete bit-input cardinality, the ordered-pair quantifiers, the returned edge set and the selectable all-pairs guarantee. The independent implementation in scripts/test_four.py uses rational weights and enumerates simple paths by permutations, separately from the relaxation code. It checks 9,216 path queries, including 184 strictly costlier feasible optima, 580 reachable but infeasible cases, and 46 equal-score ties. It also compares 384 graph maps and six packed stack runs. A 25-vertex trial checks a rejected first labeling, acceptance on retry, and full label exhaustion. See verification/four_tests.log for counts and the raw output digest. Tests use the same verification process and do not provide theorem premises or external human review.
