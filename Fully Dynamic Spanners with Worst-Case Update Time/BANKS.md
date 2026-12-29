# Grouped five-spanners on an unlimited oblivious stream

[Theorems](Banks.lean) · [Probability](BanksChance.lean) · [Controller](BanksMachine.lean) · [Contract](BanksView.lean) · [Finite theorem](Handoff.lean) · [Repair and obstructions](ALIGN.md)

This is the corrected grouped construction for Theorems 4.4 and 4.5 in Bodwin and Krinninger, *Fully Dynamic Spanners with Worst-Case Update Time*, arXiv 1606.07864v1. The universal printed Lemma 4.3 remains false. The construction groups both endpoints' whole neighborhoods, pays one spoke per colored block, pools representatives by ordered center pair across the blocks of each layer and uses a second grouped layer before retaining the last residual.

The source evidence remains the labeled v1 text, SHA-256 f875da32c25a0a79e29aba4e5b3f286c17a60e12c6b1cfe6137288312c3a5870. L129–148 give the empty start and oblivious input, L764–824 the lemma and targets, and L1048–1082 the phase argument. This hash identifies the text extraction. No substitute edition was used.

## Exact contract

Use namespace DynamicSpanners.Regroup.Link.Cycle. Fix a natural exponent p and any ordered-arc stream E on Fin n, independently of the random tapes. Each edit toggles one arc. For a simple undirected stream give each edge a consistent orientation. Opposite witnesses and loops are also supported. Distances and containment use the undirected projection.

When floor(log₂ n) ≥ 36(p+256), grouped44 and grouped45 prove Grant for plan44 and plan45. For each fixed p only finitely many n lie below this conservative cutoff. Maintaining the input itself there is the usual analytic finite-exception argument. The constants are impractically large.

* Every tape tuple in the experiment satisfies Accounted at every edit. The two master graphs have the right union. nextEdit returns the next machine and its view, with logical work bounded by perEdit. For any edge, checkEdge answers actual undirected adjacency on that view in at most 1 + 2·queryBudget record batches. The equality holds even when sampling fails.
* For **each prescribed index i**, including zero, nᵖ times the number of tape tuples failing at i is at most the count of all tuples. Success means the chosen union is a subgraph, has all-pairs stretch at most five and has at most 50M²h² directed witnesses. Use p≥1 for a meaningful failure bound. Tapes can be reused across phases. No simultaneous high-probability event over infinite time or guarantee for adaptive inputs is asserted. The finite simultaneous theorem with its own parameters remains in Handoff.lean.
* The experiment uses r independent lists of x(n+1) uniformly sampled labels with replacement. Only the first k = x(⌊n/(d+1)⌋+1) entries per list are needed for a palette. Both banks share one immutable empty template. Initializing by inserting prefixes costs O(r(1+k) log n) under the dictionary model. This one-time estimate and physical random generation are outside the update counter.

## Parameters

Set w = floor(log₂ n)+1, b=12w, r=(p+2)w and x=(p+20)w. Write R(j,z) = 2^(floor(floor(log₂ z)/j)+1). Set d=ah², K=ad and B=16bMh.

| Target | q | h | a | M | P |
| --- | --- | --- | --- | --- | --- |
| 4.4 | R(9,n) | R(3,x) | q³ | q⁶ | q⁵h³ |
| 4.5 | R(4,n) | R(4,x) | qh | q³ | q²h⁴ |

The proofs radius, room and calibration establish rounding, capacity and probability inequalities. In particular z ≤ R(j,z)^j ≤ 2^j z for positive inputs. Both plans have KB ≤ nP, clock(4n²) < 2ᵇ, 4nᵖ ≤ 2ʳ and 4nᵖr(10M²) ≤ 2ˣ. The prior scale44/45 and service44/45 lemmas apply without supplied histories or extra feasibility hypotheses.

For fixed p the proven size caps have orders n^(4/3) log^(2/3) n and n^(3/2) √log n. The proven batch bound is O(1+r(1+P)). With O(log n) worst-case work per batch this yields O(n^(5/9) log³ n) and O(√n log³ n) per update. These meet both printed size and time allowances. This paragraph converts the integer inequalities to asymptotics analytically.

## Rotation

BanksTransfer adapts the earlier Transfer argument to the grouped master's lexicographic arc set. Route an external toggle to the shrinking side if it owns the arc and to the growing side otherwise. After the toggle move the least surviving shrinking arc, if any. There are at most three actions overall and two per side. At age j in a phase of m=n² edits the shrinking side has at most m−j arcs. Its log has length at most 2m+2j and the growing log has length at most 2j. At the boundary the shrinking graph is empty, the growing state is promoted intact and the new growing side takes the cached empty template. There is no drain of pending work for the expired bank.

The proof logs are deterministic reference objects. machine_eq identifies both online states with the finite controllers on precisely those logs, including the order of transfers, pending queues and phase counter. No online replay is required. Link.one applies separately at either terminal index with N=2nᵖ. Each bank consumes at most half of the allowed failure count. A union bound suffices because the histories depend only on E. The lemma recover extracts an edge cover from each distance guarantee. The lemma both composes by union without multiplying stretches. The guarantee concerns visibleAt of the actual controller.

## From pulses to record batches

The counter includes the master, enqueue, service, selection, routing and phase decision. A batch is a fixed number of dictionary actions, with conservative allowances.

1. **Packed neighborhoods and prefixes.** Keep inverse slot positions, directed membership, degrees, ordered block members, split prefixes and sampled subsets. A deletion fills a hole using the last slot. Earlier repair_ok proves agreement with the unique inverse position. In BanksMaster, adjacent and delta_ok reduce a prefix change to the toggled key and at most one boundary key using a maximum or minimum. Retain pre-edit membership or a bounded edit log during screening. due_ok and local_eq replace full residual comparison by two local membership probes per candidate. At most 14 candidates, 12 child edits and 91 instructions give a masterWork allowance of 139 batches including the base edit and the parent trace. Sorting this bounded candidate list takes constant work.
2. **Incidence and bucket postings.** The inverse list ports records blocks containing a neighbor. ports_change changes one posting. Its length is at most one at packed boundaries and at most 92 within a packet by state_thin. lookup_eq reads colors via these postings and sampled minima. The ordered color-pair list has length at most 92². An inverse list inv stores the old keys of each arc. rekey, sparse_eq and rewrite_bound allow removal and reinsertion by touching only old and new lists, even when the table contains stale entries inside a paused scan. Each refresh inspects two port lists and both key lists. Each job refreshes both directions. Thus cap = 2(2·92 + 2·92²) bounds this actual record volume per pulse for every replica.
3. **Service and enqueue.** Trail tracks states reached by queued instructions. slot_bound uses the master state at each instruction and the worker simulation. An active scan iterates over the private larger block. At deletion the removed key may be merged with the ordered remainder. The replica processes no later row edit before finishing the scan. A successor cursor or persistent root suffices. BanksQueue gives a separate indexed FIFO refinement. send writes one descriptor at the tail, pump reads the front when starting a queued job and indexed_ok gives exact agreement at every instruction. After t slots the next ticket is t and debt is at most tn. During a lifetime there are at most 364n² tickets and debt is at most 364n³. The queue can restart empty and overwrite each ticket before reading it.
4. **Selection and queries.** choose inspects at most r+1 entries. The two roots point to first zero-debt replicas, with an empty root for a late bank. The query tests spokes, ordered-bucket minima and final prefix membership via inverse lists. It checks both directions in both banks. emits_ok, choice and roots_ok prove agreement even without a sampling success assumption. No reference-counted output union or enumeration is required. Listing witnesses, reporting changes on a switch and retaining old public views are outside this interface.

| Operation | Maximum logical batches |
| --- | --- |
| Service pulse | 1 + cap |
| Instruction in one replica including enqueue, two palette tests and debt | L = 4 + (1+P)(1+cap) |
| Local action | A = 139 + r(1+91L) |
| Two-bank external edit | 6 + 3A + 2r |
| Current undirected adjacency | 1 + 2·[2(5 + 3·92 + 2·92²)] |

The update formula includes ownership and minimum lookup, three local actions, one phase branch and both root selections. Each indexed posting or boundary operation uses a constant number of ordered-dictionary accesses on polynomial-size keys. Two resettable arenas plus the immutable template can use a cursor per arena, dropping an expired arena by resetting its cursor. Polynomial space suffices since a bank lives at most two phases. This is a paper-level argument under standard worst-case dictionaries, word operations and constant-time root and arena switching.

## Verification boundary

Lean proves record counts, posting identities, local prefix and screening formulas, the indexed FIFO simulation, root query, rotation and probability theorem. The extensional executable functions can still enumerate, sort and search. The work functions are mathematical meters that can recompute intermediate states. Their own evaluation cost is outside the counter. The refinements justify dictionary replacements at the indicated interfaces. No compiler, allocation, reclamation, entropy or instruction-level RAM time bound is claimed.
