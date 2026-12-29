# Communication complexity of shortcut sets

This review covers Gregory Bodwin and Luba Samborska, [arXiv:2611.08978v1](https://arxiv.org/pdf/2611.08978v1). All names below are in the `ShortcutComm` namespace except the test terms in `PaperComparison`.

## What the bounds count

Section 3 charges transmitted bits on the worst input and the worst random draw. It explicitly permits unrestricted local computation. No runtime, memory or sample-generation time bound is asserted for these protocols. Historical running-time results in the introduction and §2 are citations. The binary protocol model charges stop messages, unsuccessful executions and the lower-bound continuation. Both parties may have overlapping edge sets.

- **Theorem 3.** `upper_shared` gives one public finite uniform draw chosen before both inputs. For every fixed tail parameter t, every input and every supported draw, cost times D² and answer size times D³ are bounded by C n² (1 + ⌈log₂(n+1)⌉)². Failure on each input is at most 1/nᵗ. The domain is 1 ≤ D and D³ ≤ n. The proof includes the small-diameter case and the exact lifting parameter.
- **Theorems 4 and 25.** `lower`, `lower_dag` and `lower_tapes` prove the lower bound b n^(2c/(c+1)) / D^(c−1) for fixed integer c ≥ 1 and 0 ≤ ρ < 1/2. The positive b and δ and threshold precede n and 1 ≤ D ≤ δn. The success event requires agreement and validity jointly. The DAG restriction applies only where stated. There is no answer-size limit. The continuation sends precisely pD bits even on failure.

## Source crosswalk

| Pinned pages | Claim and checks |
| --- | --- |
| 1–3, 6 | Definition 1 and model. `Valid.reach_eq`, `Protocol.cost_exchange`, `Public.realize`, `PublicTapes.compress` and the three bounds above. The historical table and Theorem 2 are explicitly cited. |
| 3–4 | `Examples.powers` provides the actual bit-cap estimate whenever Dʳ ≤ n and r ≥ 2. `Examples.cube` and `Examples.fourth` give the optimizing integer indices and ties. `Examples.monotone` compares choices at different powers. `PaperComparison.illustrations` checks the numeric exponents 1 and 13/12 on DAGs. |
| 4–5 | §2.1.1. `Overview.forest` uses singleton PathBFS for the incoming and outgoing passes. `Overview.sub`, `through`, `bits`, `pair` and `transfer` prove the subgraph property, communication and one simultaneous event for all shortcut sets. If the forest has a valid hop bound d, lifting gives max(D,d). `Overview.simple` obtains the size guarantee with order n²/D bits up to logarithms. Its local choice uses existence from Theorem 3 on the public graph. No additional communication or external axiom is needed. The proof of Theorem 3 is independent of the overview. |
| 5 | §2.1.2. `Overview.comparison` charges each path once for PathBFS. The reverse-BFS calculation uses `SampleCost.chosen` and the public cap described below. |
| 6, 20–21 | Definition 5, Lemma 24 and the DISJ reduction. `disjLower`, `bridgeSystems`, `pathInput`, `Paths.System.only_path`, `Paths.System.intact`, `Paths.System.forced`, `Paths.reduce_law` and `cost_subtract`. The dependency from [9] is proved in the parameter range used. |
| 7–9 | Definitions 6, 7, 12 and Lemmas 8–14. `Cover.Result.definition6`, `Algorithm.valid`, `Algorithm.size_run`, `Algorithm.bounded_dag`, `Cover.pathCover_spec`, `BFS.bfsOut_spec`, `BFS.bfsIn_spec`, `PathBFS.pathBFS_spec` and `PathBFS.pathBFS_bits`. |
| 10–15 | Lemmas 15–17, 19, 21–23 and Claims 18, 20. `Labels.init_spec`, `Labels.Fixed.threshold`, `Labels.no_path`, `Labels.mark_spec`, `Labels.extract_spec`, `Queries.ask_spec`, `Queries.Updates.bits`, `Queries.session_spec`, `Queries.all_queries` and `Cover.pathCover_spec`. The DAG and bounded-path assumptions are from p. 6. Arbitrary finite query sequences include repeated empty answers, which cost zero. Only successful extractions are counted toward 2n/D. The initial exact-k version is checked separately by `PaperComparison.claim_eighteen`. |
| 21–26 | Lemmas 26–29. `SCC.scc_spec`, `SCC.diameter`, `SCC.lift`, `Bypass.reduce_spec`, `Bypass.Invariant.witness`, `Lift.valid`, `Capped.capped_spec`, `Capped.find_spec`, `Dags.dag_spec` and `retune_spec`. The shared network of real edges supplies a witness through the removed set. The ceiling-one case removes all vertices. The reductions discharge the §4 promises and the small case covers D below 100. |

## Author-approved clarification to page 5

In the naïve reverse-BFS comparison, the number of roots equals the number of vertices on the sampled paths. For n = D³, the expected total is Õ(D²), giving Õ(D⁵) expected bits. A public cap converts this to a bounded-error worst-case communication bound. These statements concern the comparison in §2.1.2. The sharper protocol in Theorem 3 has deterministic size and bit bounds on every run and retains its original high-probability guarantee. Theorems 4 and 25 are unchanged.

For a fixed disjoint cover of q paths on v distinct vertices, every path belongs to the same number of uniform size-k samples. Double counting gives q times the expected number of sampled vertices equal to kv. The empty cover costs zero. When kD ≤ mq, this gives a mean of at most mD² from disjointness alone. See `SampleCost.mean` and `SampleCost.uniform`.

Algorithm 1 uses k = min(q, ⌈32hq/D⌉) with logarithmic h in the formal implementation. Rounding may add one path. After the reduction on pages 23–24, every original route in the residual DAG has at most L vertices with LD ≤ 2n. Every chain in the closure expands to an original route containing its vertices. Hence v ≤ min(n, qL), so for q > 0 the expectation is at most 32hn/D + v/q ≤ (32h+2)D². This accounts for small covers and saturation. `SampleCost.chosen` applies this to the actual public path cover, with the reduction supplying the length bound. No deterministic upper bound on the volume of an individual draw is assumed.

Put M = (32h+2)D² and C = 8(32h+2)⌈log₂(n+1)⌉D⁵. These costs apply to the reverse-search step alone. For a general multiplier r, the probability bound 1/r requires r > 0. The uncapped reverse searches give both players every requested reachability answer with expected cost at most C. If the public sample has more than 4M vertices, both players can abort before transmitting a bit for this step. Otherwise they perform the exact searches. Markov’s inequality gives abort probability at most 1/4 and the cost is at most 4C for every draw. The independent vertex draw preserves this estimate. If another failure event has probability at most 1/12, their union has probability at most 1/3 without an independence assumption. See `SampleCost.reverse_spec`, `SampleCost.capped_spec`, `SampleCost.page_five`, `SampleCost.joint` and `SampleCost.bounded_error`.

## Wording and checks

The page 21 phrase “below D” is read as “at most D”, consistently with Definition 1 and the conclusion on that page. The threshold in Lemma 21 is below the cap, so capped labels suffice. The proof only counts nonempty QueryPath responses in the path-extraction charge on page 14. This leaves the sequence of calls unrestricted.

`verification/SourceCheck.lean` restates the principal claims using explicit walks, local outputs, per-input probabilities and numerical costs. It also tests the overview and both numerical corollaries. `verification/OverviewFinite.py` independently checks small directed graphs, the sampling inequality and the exponent calculations. These finite tests supplement the Lean proofs.

