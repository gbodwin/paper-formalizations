> Historical checkpoint. See the [current proof package](README.md) for binding scope, review and replay evidence.

# Verification record

## Repaired union and parameter-domain checkpoint — 10 October 2026

All **47 paper modules** compile with pinned Lean 4.34.0 (293d5d0c0c3f3dded4688b3ccd6a33939ac5102b) and mathlib 5ed2965256430c3649e86755f9576b54eca72435.

- **612 declarations** pass the all-declarations audit, allowing only `propext`, `Classical.choice`, and `Quot.sound`. See `verification/axiom-audit.log` and `Audit.lean`.
- All **47 modules** pass sequential independent kernel replay. The log contains the unchanged earlier module gates, all five real-extension/family replays, and the final strengthened bipartite replay. The canonical module index also passes the actual mk_all --check tool.
- `verification/source-hashes.json` pins every checked module; the root imports exactly this set.
- The full 47-module proof checkpoint [ab37e45d850a2cb182193cec7ab9d1ca4b6da20b](https://github.com/gbodwin/paper-formalizations/commit/ab37e45d850a2cb182193cec7ab9d1ca4b6da20b) passed [exact CI 38064342543](https://github.com/gbodwin/paper-formalizations/actions/runs/38064342543) at 15:52:55 UTC on 10 October 2026: compilation, canonical index, all-declaration axiom audit, and independent kernel replay all passed. The preceding 42-module checkpoint 687850bd2aeafd4e77c98375c7aea74d1a99370c also passed exact CI 38063262538. Earlier checkpoint 8220c07643124bd8557972eee63dc1ab4320dcb5 compiled but failed its module-index formatting check in run 38062420082; its audit/replay steps were skipped. That index issue was fixed before both certified runs.

- The direct-decomposition checkpoint [f5ae64a0957a1f54c54f916f7a86a00222301733](https://github.com/gbodwin/paper-formalizations/commit/f5ae64a0957a1f54c54f916f7a86a00222301733) passed all stages of [exact CI 38061154976](https://github.com/gbodwin/paper-formalizations/actions/runs/38061154976), including build, module-index, allowed-axiom audit and independent kernel replay.
- The repaired matching-bridge checkpoint 9e696639dd68352984343ce7ac917b199c3ec4b9 passed [exact CI 38060122110](https://github.com/gbodwin/paper-formalizations/actions/runs/38060122110).
- The forest-partition checkpoint 6da8e4bbfeb388755dc4aaced3617de0f8b5188f passed [exact CI 38059239134](https://github.com/gbodwin/paper-formalizations/actions/runs/38059239134), completed 14:37:52 UTC.

### Newly proved union results

`LengthExpander.union_sparseCut_explicit` in `UnionBoundConstants.lean` proves the repaired Theorem 4.1 for any finite sequence of nonnegative cuts with positive total attained witness volume, arbitrary integral capacities and node weights, h ≥ 0, and **integer s ≥ 2**. The actual output cut is `(1+1/(s−1)) * totalCut Cs`. It is `(2h,(s−1)/2)`-sparse with parameter

**512s·|A|^(2/s) · (sum of cut costs)/(sum of attained witness volumes).**

The witness is constructed, integral, A-respecting, originally 2h-near and strictly h(s−1)-separated after the scaled union. A sparse orientation and incoming-neighbor pairing replace the source's rooted-forest construction. Pairing loses a factor two, projection has exactly 2A(u) copies, support-preserving integral extraction loses another factor two, and rescaling costs at most twice as much. The intermediate exact loss is 16(K+1), K=ceil(8s(2|A|)^(2/s)). All losses are explicit.

`LengthExpander.degree_sparseSequence_union` in `DegreeUnion.lean` proves Theorem 1.4's simplified form, for a **nonempty** sparse sequence with unit capacities and the original graph's degree weights, with explicit parameter **2048s·n^(4/s)·φ**. Nonemptiness supplies the positive denominator and positive output demand volume. Zero-volume inputs are not declared sparse using a totalized division convention.

### Certified decomposition results

`LengthExpander.exists_direct_decomposition` constructs the actual unscaled cut with explicit slack **8s·(2|A|)^(2/s)**. The auxiliary matching graph's exact edge count equals summed witness volume, so its density directly bounds total cost; finite maximality gives expansion. This proof does not use a union-sparsity premise.

`LengthExpander.exists_degree_decomposition` specializes to unit capacities and the original degree weighting, with cost **≤64s·n^(4/s)·φ·m**. Both results include zero/empty cases and h=0 or φ=0. Their exact checkpoint is certified above.

### Certified arboricity and dependency chain

Theorem 1.3 has an explicit density bound d≤8s·n^(2/s) and a constructed edge partition into ceil(8s·n^(2/s)) actual forests. No Nash–Williams oracle is used. Its checked chain includes actual matching permutations/hikers, exact traversal total 2|E|, short increasing simple paths, a constructed finite deletion blocker, medium counting, exact fixed-size sample incidence counting, hereditary density, and sparse elimination orders.

The matching bridge uses separate outgoing and incoming demand copies: exactly 2|A| vertices and |D| edges. Actual maximum cut witnesses supply support-disjoint stages, exact union edge count, sequential near/far geometry and reversed parallel greediness. Integral extraction is proved by bounded maximality and saturated-endpoint charging, without an integral transportation oracle.

### Independent review and remaining scope

Eight hash-pinned semantic reports in `verification/` cover foundations/cuts/termination; hikers/path/deletion; sampling/density/forests/extraction; matching/sequence geometry; direct decompositions; all thirteen union modules; the graph-level nonmonotonicity and real-parameter forest repair modules; and the five final real-cut/counterexample-family modules. These source-level reviews are distinct from kernel replay and CI. The final union review checks mass, row/column capacities, support preservation, strict separation, constants, positive denominators, theorem scope and absence of circular assumptions.

The main result chains are complete for finite simple graphs with the stated corrections: sharp integer-s bounds and valid all-real n^O(1/s) extensions. **Full literal-source verification is not claimed.** The exact real-s exponent is false without a domain restriction, as witnessed mathematically by K_{a,a} at s=5/2. The new RealParameterArboricity module proves the valid all-real rounded and smooth forest bounds; the simplified cut theorems now extend to every real s≥2 with explicit n^O(1/s) constants, while the general sharp 2/s bounds retain integer scope; the source's literal one-copy matching, fractional-as-integral demand, and arbitrary-arboricity-oracle constant 8α(|A|,s) are not silently adopted. The graph-level nonmonotonicity obstruction is now kernel-checked in RescalingCounterexample: a capacity-100 edge expands at length 2/5 and not at 4/5, for h=1,s=2,φ=35 and unit budgets. The larger two-edge maximal-sequence example remains independently checked mathematically. See `CORRECTIONS.md` and `STATEMENT_MAP.md` for these boundaries.

### Private companion

The existing [private PaperLab](https://paperlab-length-expander-decompositions.greg-bodwin.chatgpt.site) is deployed at source ae77b2168964def3c67d4c49c7d0ec334050576e, deployment appgdep_6aca619940f48191ac9ca24a3fff9d27 (version 12), successful at 16:02:39 UTC on 10 October 2026. Native readback confirms active owner-private access and zero external visitors. The Site pins certified proof commit ab37e45d850a2cb182193cec7ab9d1ca4b6da20b and green exact CI 38064342543; it includes the complete 34-item statement inventory, precise original-claim limitations, all-real repairs and counterexamples, while preserving the full source article byte-for-byte.

JavaScript syntax, all 139 local anchor references, and repeated/back/reset hiker-control behavior passed. The complete HTML has 1849 unique IDs. Actual browser visual/accessibility QA remains unverified. Shared toolchain/dependency directories are reused read-only; local compiler work uses one thread and the shared serialization lock.

### Real-parameter repair

`real_parallelGreedy_iff_floor` proves exact equivalence between the literal real-threshold predicate and the natural floor threshold. `real_parallelGreedy_forest_partition` constructs an actual forest partition with K=ceil(8 floor(s) n^(2/floor(s))) and proves K≤ceil(8s n^(4/s)), including n=0. This is a valid repaired all-real theorem, not the exact printed 2/s exponent.

### Complete all-real cut extensions

The five final modules preserve the exact real output parameters by retaining h*s and strict h*(s−1) geometry, while rounding only auxiliary graph counting. They prove general decomposition slack **8s(2|A|)^(4/s)** and general union ratio loss **512s|A|^(4/s)**. For original degree weights and unit capacities, the all-real bounds become **256s n^(8/s)** decomposition slack and **2048s n^(8/s)φ** union sparsity. This establishes the simplified n^O(1/s) statements for all real s≥2 without asserting the sharper general 2/s exponent.

`BipartiteCounterexample` constructs the literal 5/2-parallel-greedy family, proves its exact edge count and every forest cover's linear lower bound, and proves `no_uniform_four_fifths_forest_bound`. The domain correction is therefore backed by a formal family and a formal no-uniform-constant theorem.

### Final statement coverage

[COVERAGE_AUDIT.md](COVERAGE_AUDIT.md) inventories all 17 unique numbered results and 17 definitions, with a machine-readable companion in `verification/coverage-inventory.json`. The main results are complete with corrections. Exact sharper all-real 2/s cut claims, generic Lemma 4.2’s 8α constant, and unused literal Appendix wrappers are not silently declared proved. No new runtime theorem is claimed.
