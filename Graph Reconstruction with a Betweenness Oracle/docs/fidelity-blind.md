# Independent mathematical fidelity review

**Reviewer** — Codex, independent review agent `blind`. I did not author the Lean proofs. I compared the [STACS 2016 record](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2016.5) and [14-page paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol047-stacs2016/LIPIcs.STACS.2016.5/LIPIcs.STACS.2016.5.pdf) directly with the 24 original `Oracle/*.lean` files without consulting prior reviews or project writeups. The output of `sha256sum *.lean` in `Oracle` under the C locale has SHA-256 `0b8ddb087261039064638e5c884756e527520f24c4ec1a24b456b4257589ff60`. This mathematical review excludes later supplements, compilation, kernel replay and executable tests.

## Main results

All three bounds follow for finite simple undirected unweighted graphs, with a supplied positive degree cap in the randomized results. I found no missing mathematical dependency for these conclusions. Several printed arguments require repair.

Put n = |V|, 1 ≤ D ≤ n+1, c a natural number, and J = 8(c+32)(⌊log₂ n⌋+2) for n ≥ 1. D can equal the actual maximum degree when positive. Use D = 1 for the connected singleton, which needs no queries.

| Source | Lean result and domain | Worst-case query ceiling | Failure at most |
|---|---|---:|---:|
| Theorem 9, p. 5:5 | `theorem9`, arbitrary graphs including disconnected ones | 4n² | 0 |
| Theorem 21, p. 5:10 | `bounded`, connected, degree ≤ D | 2,500,000(⌊√n⌋+1)³ D⁴ J⁶ | (n+1)⁻ᶜ |
| Theorem 28, p. 5:11 | `unique_paths`, connected, geodetic, degree ≤ D | 301,000 n D² J³ | (n+1)⁻ᶜ |

`Learns` and `Solves` quantify one tree or program before the hidden graph. The index bounds queries on every branch, including errors. `Program.E` uses fresh uniform finite draws and rational expectations of failure indicators. Representative models chosen after a transcript are justified by agreement across compatible graphs. These are existential query-complexity proofs. They give no polynomial offline time guarantee or executable extraction. For fixed c the bounds have the required soft-O growth. Theorem 28 improves the printed D³ to D² in this model. I make no novelty claim.

## Local reconstruction and splitting

**Definitions 1–8 and Claims 10–12, pp. 5:4–5:7.** `bet_path` handles repeated endpoints and excludes disconnected pairs. `Star` requires the center to reach each member, closing a vacuity for unreachable vertices in Definition 1. Theorem 9 works component by component. `Geodetic` expresses uniqueness where paths exist. Connectedness supplies global existence. `same_iff_spg` identifies ancestry data with shortest-path graph data. Unique incoming arcs and increasing levels give an undirected tree, since a deepest vertex on a cycle would have two parents. `Spanning.path` proves shortest paths.

Claim 11 needs u,v ∈ X. For X = {u}, a k-query transcript on the graph with only edge uv mentions at most 3k vertices. For n > 3k+2, replace uv with u–w–v through an unmentioned vertex. The singleton shortest-path graph and all answers stay fixed, yet adjacency changes, by the argument of `Oracle.agree` in DistanceLower.lean. The restriction suffices. Theorem 9 spends n² queries each on components and ancestry, then at most two per ordered pair. The deterministic `lower` gives 2k ≥ n(n−1).

**Lemma 15, p. 5:8.** The displayed additive estimate fails for growing D. Take m = 2D³ vertices with D paths attached to a root. One arm has D³ vertices beyond the root, the remaining D−1 positive lengths sum to D³−1. The long arm's first vertex has descendant fraction 1/2. For q of order D log m log log m, the allowed hit count lies within q/(29D) of q/2. By the central binomial coefficient bound its probability for independent draws is O(√q/D + 1/√q), tending to zero. Conditioning on no repetition changes this by at most O(q²/m) = o(1), so subset sampling also fails. This refutes the estimate alone.

`gap`, `trial_error`, `boosted` and `lemma15` test the necessary implications directly. For m ≥ 16 use 4096D draws with replacement and accept empirical fractions in [7/(24D), 5/12]. A bad classification forces squared deviation ≥ 6 times the expected count. Variance gives error ≤ 1/6. Recursive majority of three gives per-vertex error ≤ 2^(−2^i)/3 after 3^i trials. For m < 16 use exact counts. The simultaneous test costs ≤ m(4096D·3^i+16), with error ≤ m·2^(−2^i)/3. Taking i = ⌊log₂ J⌋+1 with J based on m yields the local polylogarithmic factor. Lemma 13 guarantees a mandatory acceptance.

**Lemma 16, pp. 5:9–5:10.** A five-vertex path rooted at one end has D = 2 and m > 2D. Its terminal leaf satisfies even Lemma 13, yet reinserting that leaf leaves the whole original set. Thus the printed cutoff does not guarantee progress. `cut_sizes` and `span_aux` stop at 8D, conserve mass m−1 across overlapping children and decrease dyadic rank on both sides. The base case learns ancestry directly. Risk sums over mass and depth. For D > m the exact base case already fits the target cost. The weighted remark is outside these proofs.

**Claim 18, p. 5:9.** Definition 5 includes self-descendancy. The allowed choice v = x deletes x, contradicting Definition 1. `root_removed` verifies this failure. Assuming v ≠ x suffices by ancestry closure (`avoid`, `claim18`). Disjoint splits in `finish` and `search` are nonroot whenever splitting occurs. The overlapping recursion uses Claims 17, 19 and 20.

## Centers and geodetic completion

**Lemma 23 and Theorem 21, pp. 5:10–5:11.** For s,j ≥ 1, `Sharp.lean` proves a betweenness instance with ≤ 1+8sj centers, strict clusters of size ≤ ⌊n/s⌋ and at most j(1+12sj) row budgets. Failure is ≤ (j+1)n·2⁻ʲ + j(1+12sj)ε for row failure ε. The hit threshold retains heavy clusters with high probability while expected active count halves. The main theorem uses `centers` separately with ≤ 1+3sj² centers and s = ⌊√n⌋+1. The extra logarithm is absorbed. The original files do not quantify over arbitrary oracle types and row costs.

Claim 26 needs a parameter range or additive terms. For an n-vertex star, A = V gives empty strict clusters yet the center's cell contains all vertices. The printed s = √n D² gives nD²/s = √n, insufficient as n grows. With s ≤ n the missing terms are absorbed. Lean retains 1+D+D²⌊n/s⌋, charging vertices at distance ≥ 2 to strict clusters reached two steps from the center. Claims 25 and 27 with recomputed rows suffice for exact local recovery.

**Claims 30–32, p. 5:12.** In `counter30` take K₂, X = V, root x, s the other vertex, v = x and u = s. This is connected and geodetic, X is starshaped, the shortest-path graph is the single edge, D(s) = {s}, v lies outside and the layers are 0 and 1. Even Definition 14 holds. The paper uses whole components as starshaped sets. If proper inclusion is intended, the same witness works on X = {x,s} inside the path x–s–t. No condition excludes known tree edges. Add the alternative u = s and v the parent of s. Otherwise uniqueness forces equal layers. The exceptional edge still satisfies d(s,v) = d(s,u)+1. Any crossing neighbor u is penultimate on the unique shortest s–v path. This fixes the direction in Claim 32 and gives the routing test used by `search`. When there is no neighbor, the final adjacency test rejects.

**Lemma 29 and Theorem 28, pp. 5:11–5:13.** The printed product alone yields D⁴ after substituting Lemma 33. The proof's additive bound suffices for D³. Lean obtains one tree with Lemma 16. `Spanning.transfer` fixes ancestry across geodetic graphs sharing that tree. `Same.down` and `Same.upstream` preserve it recursively, so splitters can be chosen offline. At each of ≤ 3D(⌊log₂ n⌋+2) levels, the subproblems are disjoint. Each outside vertex costs ≤ 2+3D(⌊log₂ n⌋+2) queries by `lemma33`. Thus completion is deterministic within the D² bound, and only the initial tree contributes failure. The original `finish` specializes to this boundary procedure. A generic randomized reduction needs a cost envelope for smaller inputs and explicit error control.

The unknown-degree doubling remark is separate. A timeout alone does not certify an output under an underestimated degree. A possible repair is to verify proposed splits by full descendant enumeration, abort on failure, enforce cell size caps and restart on a failed check. Successful checked splits and exact bases make the rows correct, and edge coverage holds for any nonempty center set. This proposed argument is outside the reviewed declarations.

## Supplement — independent assessment of two additions

I separately read `Witness.lean` and `Reduction.lean` in the 26-file review version. The other 24 file hashes match the original review. This is a source assessment only.

**Proper-subset witnesses.** `proper_examples` uses the triangle K₃ with exact maximum degree 2 and X = {0,1} centered at 0. All shortest paths are unique, X is proper, and the shortest-path graph on X is the known edge 0–1. Claim 18 fails at v = 0. For Claim 30 take s = u = 1 and v = 0. The single descendant meets both splitter bounds, the outside vertex is the parent, and the layers differ. The distance equation of Claim 31 still holds. Both examples meet the printed hypotheses even with strict inclusion. Neither claim requires a minimum recursive input size.

**Corrected generic Lemma 29.** For m = |X| and k = 3D(⌊log₂ m⌋+2), `BoundarySolver` requires a common cost C and nonnegative error ceiling ε over all eligible sets of size ≤ m. Each program must cover every compatible hidden graph with the same public shortest-path graph. A representative graph cannot give the program extra distinguishing information. For size-dependent costs take the maximum over smaller inputs, or use a nondecreasing bound. `reduce_aux` charges at most mk boundary calls by disjoint subdivision and rank decrease. `glue_correct` accounts for both orientations of every crossing edge. With one initial tree, `lemma29` adds mkC queries and mkε failure to Lemma 16. This is an explicit union bound, so a high-probability generic conclusion requires suitably small ε.

**Instantiation.** `search_solver` obtains C = 2+k and ε = 0 from Lemma 33. `via_reduction` discharges the solver premise and recovers the earlier local completion and risk exactly. This closes the generic boundary-reduction gap and independently supports the D² rate. The separate arbitrary-oracle quantification in Lemma 23 remains outside this supplement.

## Final supplement — local claims and finite rates

I reviewed the following additional modules against pp. 5:4, 5:6 and 5:8–5:12 of the same paper.

**LocalLimits.lean.** Both deterministic lower bounds give n ≤ 3k+3 for k queries. For Claim 11, X = {u} is even a reachable star and its public shortest-path graph is empty in both inputs. Only v lies outside among the two endpoints. For Claim 12, X = {r,u,v} with r isolated satisfies Definition 1 under the literal vacuous reading. For n ≥ 4 this is a proper subset. Replacing the sole edge uv by u–w–v through an unmentioned w outside X preserves all answers but changes the induced graph. The ambient graph may be disconnected in Section 3. This second obstruction disappears when reachability is implicit. Both qualifications leave Theorem 9 intact.

**CellLimit.lean.** For 1 ≤ s ≤ n and strict cluster sizes ≤ n/s, `ranged26` gives the uniform factor 3. If cluster sizes are only ≤ Bn/s, the same counting gives factor B+2. For n = m², m ≥ 2, the clique has exact degree D = n−1. With the printed s = mD², A = V has size ≤ s, every strict cluster is empty, and every cell is V. The ratio to nD²/s is m, unbounded. This meets the stated size conditions with inclusive subset notation. If Definition 22 requires proper inclusion, A = V is excluded. In that reading any omitted w belongs to its own strict cluster, so no proper A can even satisfy Lemma 23's uniform O(n/s) guarantee along this family, since n/s tends to zero. The large-parameter application needs a qualification either way. Theorem 21 survives with the revised parameter or a direct quadratic fallback.

**LocalRates.lean.** For m = |X| and every positive ambient degree cap D, `local16` and `local29` bound queries by 300,000 and 301,000 times mD²·budget(m,c)³ respectively, each with failure ≤ (m+1)⁻ᶜ. The latter uses geodeticity and the instantiated boundary algorithm. When D > m+1, exact local ancestry or induced reconstruction suffices. The logarithms depend on m as required by the paper's footnote. I found no further mathematical gap in these additions.
