# Corrected Light EFT runtime continuation

## Verification target

Baseline `bb3638534dede704b19e57e92124e702546a55ed`, tree
`086cce6d43d07fc52e24717a706e6aa55a10f02e`. All Lean module names below
are in the LightEFTSpanners library. This document states the target and gaps.
Only statements with successful Lean receipts count as checked results.

The source is the Nov 16 Overleaf revision of *Fault Tolerant Light Spanners -
corrected lower bound*, main.tex revision 01660676ce28f9300000003849059c3.
Theorem 13 is labelled thm:alg-polytime. Algorithms 2 and 3 use alg:ftpoly
and alg:polymultitree. The handoff limits this randomized verification to
the corrected simple-graph model for f ≥ 2. The separate bounded-f discussion
and native multigraph theorems do not expand that domain.

For every valid list of m records (unique natural ID, endpoints in Fin n,
positive normalized rational weight, distinct endpoints, distinct unordered
endpoint pairs), interpret G by the unordered keys. The weight table is
zero off G. Disconnected graphs, empty lists and ties are allowed. The
output must retain original IDs. For natural k ≥ 1, f ≥ 2, confidence s,
rational ε > 0, and (in Algorithm 3) rational η > 0, set

* Algorithm 2 uses q = 2f and quota h = 1.
* Algorithm 3 uses q = 2f + floor(ηf) and h = 1 + floor(ηf).
* Use t = (1+ε)2k−1 ≤ (1+2ε)(2k−1), with t+1 exactly the introduction's
  extremal argument. In the body proof use ε' = 2kε/(2k−1).
* For an attained optimum R at q, bound failure of the **joint** event
  IsEFTSpanner G H w t f and competitiveLightness H R w ≤
  2 + 256 f extremalLightness(n,t+1)/h by (n^s)⁻¹.
  In regime 3 the second summand is at most 256 extremalLightness(n,t+1)/η.
  Keep Lean's zero-denominator convention. Handle n ≤ 1 deterministically.

The reference executable consumes only validated graph records, scalar
parameters and a random source. No sorted list, preserver, packing, hosts,
optimum, accuracy hypothesis or sample assignment may be final inputs.
The optimum is for comparison in the proof. Saturation q ≥ n−2 permits
returning G, avoiding enumeration proportional to a large binary q.
For sampling use the proved polynomial schedule N = 128(s+5)n+1.
For a finite fair-bit implementation the target is N at confidence s+1
and a separate rejection-failure budget ≤ n^−(s+1) when n ≥ 2.
Write D for the number of slots. Use one independent uniform binary
word per slot of width b = 1 + log₂(D f n^(s+1)) rounded down, with log₂(0)
taken as zero. Put K = floor(2^b/f). Accept words below fK and select exactly
those below K. The decoder charges the entire rectangle including unused
slots for all candidate positions, component labels, repetitions and
unordered pairs (including diagonals). On rejection it returns none.
The exact successful mass identity and the unconditional failure estimate
are proved in CorrectedFairTape and CorrectedFairBudget.

## Continuation checkpoint

At `b7caba3d` there are two routes through the same measured controller.

* `Raw.algorithmTwo_guarantee` and `Raw.algorithmThree_guarantee` in
  CorrectedRawAlgorithms use only valid raw rows and scalar parameters.
  The large-budget branch returns the same list. Otherwise
  `Reference.exact_minimum` checks all cuts of all sublists and
  `Reference.pack_spec` searches a list of length 2^(m(q+1)). This is
  an executable exponential reference implementation. It proves joint
  output correctness and the bit budget for the independent source.
  It cannot prove the polynomial runtime part of Theorem 13.
* `Raw.producers_two` and `Raw.producers_three` abstract the two
  routines as `Producers.Correct` on unsaturated inputs. Use
  `Raw.lp_seedOK` to discharge the seed side from `SeedRounding.SolverSpec`.
  The optimal residual LP with half-support progress and an efficient
  constructive packing remain open. No cost field is hidden in Correct.
* `Raw.checked_spec` proves invalid records are rejected. For valid rows
  a Plan supplies its exact word dimensions and its executable decoder.
  `Plan.execute_iff` connects its Option result and the failure event.
  `Hosts.controller_spec` computes labels, incidence and eligibility.
  The source uses a finite product of independent uniform binary words.
* `Raw.Guarantee` includes the stated stretch inequality, polynomial
  random-input bit bound, and one joint failure probability against an
  attained minimum. `Raw.Success` includes the original-edge sublist,
  EFT and lightness inequalities, LP calls, list preparation and controller
  loop metrics. Exhaustive reference optimization makes zero LP calls.
  This count excludes the search operations. The success event also
  counts any rejected tape as failure, independent of its decoded result.
* `Raw.test_widths` bounds numerator magnitude and denominator of every
  distance entry, candidate and intermediate minimum at round i ≤ n by
  fewer than 2^(1+n(b+1)), where b bounds input magnitudes, denominators
  and k. The test threshold has both magnitudes below 2^(3b+6).
  This proof works directly on reduced rationals with cross products.
  The sign and option tag need additional bits.

The following inventory records the original interfaces. See the status
above for the implementations that now discharge them.

## Proof interfaces and gap inventory

| Stage | Existing declarations | Obligation |
|---|---|---|
| Statements | CorrectedIntroVoting, algorithm_two_two_approximate_high_probability and algorithm_three_two_approximate_high_probability | Preserve both parameter substitutions and output guarantees. The exists_algorithm_* versions pick a minimum by existence. |
| Rational specialization | CorrectedRuntimeIntroGuarantees, exists_two_approximate_seed_intro_high_probability and introStretch_le_twice | Combine the introduction stretch with the polynomial repetition schedule. |
| Raw graph and ordering | SeededGreedy.input filters LightSpanners.greedyInput. CorrectedVotingOutput and CorrectedVotingOutputWeight use membership, nodup and input_sorted. | Generate descending records, with equal weights in original order. The tail-first loop processes ties in reverse input order. Prove the guarantees for this order. A permutation alone would not imply output equality. |
| Seed | CorrectedRuntimePolynomialGuarantees.exists_measured_two_approximate_seed_high_probability takes hQ and happrox. ConnectivityOptimum.exists_minimum_preserver gives the comparison witness. | Implement and charge a q-preserver with weight at most twice every minimum. The citations are Dinitz, Koranteng and Kortsarz, Relative Survivable Network Design (2022), and Dinitz, Koranteng, Kortsarz and Nutov (2023), based on Jain. |
| Packing | CorrectedVotingHosts.exists_voting_forest_hosts uses the doubled subdivision, exists_simple_eulerian_forest_packing, exists_projected_forest_family, componentEligible and componentHost. | Implement the Chekuri–Shepherd packing or a proved substitute, returning q+1 acyclic subgraphs of Q, connecting each missing edge's endpoints in each forest, congestion ≤ 2. Construct and enumerate component labels. Counting leaves ≥ q+1−2f = h unaffected hosts. |
| Sampling | CorrectedVotingFreshTapes.assignment_update_prefix, execution_inaccurate_probability, CorrectedVotingPolynomialSamples.polynomial_inaccurate_probability | Supply the independent 1/f trials and prove tape use, adaptation, and total error. Accuracy 1/16, vote threshold 1/8, exponent N/128. |
| Measurement | CorrectedExecution.assignment_run_spec gives equality for any supplied list and complete host enumeration. CorrectedRuntimeSampleVoteExecutable.represented_vote_correct relates encoded records to the rational vote. | Pay for materializing records, all data structures and accesses, arithmetic, tests, bits and output. Join the measured run to the same graph event. |
| Final checks | scripts/CorrectedLightEFTCheck.py, scripts/CorrectedLightEFTAudit.lean | Strict aggregate compile, singleton replay, recursive actual-owner, type, body and axiom audit, independent semantic review, exact-commit CI where available. |

## Cost model and verification rules

Count list reads, equality tests, rational comparisons and cell allocations
in deterministic preprocessing. To establish bit complexity, refine each
charge using bounded binary IDs, endpoints, numerators and positive
denominators, with address lengths derived from storage. Charge copying by
bits moved, addition and comparison by operand widths, and multiplication
and division by schoolbook quadratic bounds. Use the proved distance widths
for every intermediate operation.
Charge random bits and every counter update. The target is polynomial in
n, m, numeric confidence s and the binary lengths of input numbers.
A polynomial in numeric s is not a polynomial in log s. The controller's
current loop budget uses unit-cost tables and sets and cannot certify this
target on its own.

Use the pinned lockfile, Lean 4.34.0 commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b,
mathlib 5ed2965256430c3649e86755f9576b54eca72435. Follow CORRECTED_LIGHT_EFT.md.
Keep one compiler, a shared lock, 64 MiB process stack, at least 8 GiB
available at admission, and only propext, Classical.choice and Quot.sound.
Do not reuse receipts across changes to their inputs. Historical checkpoints
are excluded by the documented sparse checkout. Progress weights are
10/10/20/20/15/15/10 for contract, records, seed, packing, randomness,
composition and final review. They measure this continuation only.

## Binary distance and vote model

The binary RAM stores a rational as a signed numerator and a positive
denominator, plus a tag for missing values. The basic price functions are
in CorrectedBinaryArithmetic. On a scratch magnitude of u bits, move charges
16(u+2) bit units for operand access, writes and control. Multiplication
and division with remainder also pay (u+2)². These are prices defining
the model, with no timing claim about compiled Lean or its allocator.
`Binary.euclid_bound` proves the explicit reducer needs at most 2u
divisions and keeps the arguments within u bits. `plus_spec` and
`times_spec` use the rational normal form and include two exact divisions.
The arithmetic slot pads cheaper tests, copies and branches to this rate.

`Binary.query_spec` proves exactness and cost for two distance rows on
an addressable matrix. `Binary.check_spec` includes materializing that
matrix from stored masks for Q, E, T and S, together with a weight table.
`Binary.vote_spec` implements one whole vote on a list of such masks.
It returns exactly the one-eighth test, paying
(1 + m(checkSlots(n)+2) + 4) arithmetic slots for m sample masks. Each
slot pays for scratch precision 2W+1, where W = Binary.width n b.
The verified local address bound covers the distance workspace. Input
and output record production, global address and counter bounds and
the link to a single charged run remain separate proof obligations.

`Binary.tally_spec` uses uniqueness of component indices to replace set
insertion by counting. `Binary.loop_spec` proves equality for all tapes and
every candidate order with the measured edge controller. For either
algorithm `Binary.compute_spec` preserves both the acceptance decision
and the original output records on each word tape. It charges the binary
controller and the final row scan, given stored frames and masks, with an
explicit bound `Binary.controllerBound`. The input bit width b bounds
numerators, denominators, IDs, k and ε. Generating the frames and
preparing the random-access tables still need to be charged, along with
the global addresses, before this becomes a whole-run runtime result.

## Combined theorem and open premise

All names in this section are under `LightEFTSpanners.Raw.Binary`.
In CorrectedPolynomialComposition the statement `conditional_polynomial`
gives a single natural-coefficient polynomial for both algorithms. The
single argument is n + m + inputBits + s + 1. Here s is numeric and the
input width is the maximum of the binary lengths of f, k, ε, η, edge
IDs and rational weights. Endpoints are Fin n. `precision_fits` proves
the machine sizing from the raw data. `counters`, `tape_capacity` and
`address_bound` bound counters, rejection thresholds and addresses in
the allocated arena. `uniform_overhead` proves a polynomial for the
post-producer charge, with the cost model of the binary vote above.
The charges include reserved slots for validation, list operations,
mask and table creation, direct tape decoding and output. See
CorrectedMemoryBudget and CorrectedStoredRun for the precise formulas.
These are algorithmic charges, not an extraction or compiler timing proof.

`Verified` contains a work limit on **every** source value as well as
the joint failure event and random bits. `Job.output_iff` identifies the
event with the actual option result. `safeJob_spec` covers validation.
The saturated branch executes without calling either producer. On the
remaining branch, `prepareTape_spec` builds the visit records from the
forests and reads the independent binary word source directly. `execute_spec`
identifies the resulting report on every tape. `job_verified` joins
this to the probability theorem and adds the two producer charges.

The premise `PolynomialFront` requires correct results, output size and
a uniform polynomial bound on quoted producer charges. Its use as a
machine bound requires a separate implementation and accounting proof.
In particular taking any algorithm and attaching an arbitrary zero
charge would not prove runtime verification. This obligation is OPEN.

`reference_two` and `reference_three` apply without a supplied producer.
Their cost is mixed. `enumeration_eq` proves the count of allocated
search slots, 2^m(1+2^n) + 2^(m(q+1)) outside saturation. It omits the
internal work of each predicate. `overhead` is the binary cost of the
other stages. No polynomial runtime follows for this front.

## Cut and LP reductions

`Flow.find_spec` and `no_route` certify the bounded residual search.
`Flow.reaches_iff` tests integral cut thresholds using k rounds. The
search is implemented on materialized tables. `Flow.network_cut` counts
one orientation per unordered crossing and `Flow.subset_equivalence`
matches the exhaustive cut test on any subset of a valid input.

`Flow.compact_iff` in CorrectedCompactSeed replaces all the residual LP
cut constraints with a per-edge classification and rational flow equations.
The classifier is integral, with numeric demand q+1 capped by n in actual
unsaturated instances. Flow variables are distinct for each endpoint
pair. There are at most n²+n⁴ variables including capacities. Denominator
clearing proves the equivalence on rationals only. It is not a polynomial
implementation of the rational solver. The projected optimum in x must
be chosen carefully. An arbitrary vertex of an extended formulation is
not assumed to project to a vertex. Rounding progress and a polynomial
priced LP implementation remain open.

## Projected half-variable theorem

CorrectedProjectedProgress proves `HalfSupport.projected_progress` without
an optimizer assumption. For every purchased subset, a feasible rational
edge vector which is extreme in the projected relative cut polytope has
an unpurchased edge of value at least one half whenever the purchased
set fails coverage. `solver_of_projection` discharges all fields of
`SolverSpec` given a `ProjectedOptimum` for the compact formulation.
The half-variable property has been removed from the oracle interface.

The proof restricts to the positive unbought coordinates. Touched cuts
reach the full demand when every such coordinate is below one. Untouched
cuts keep their values. A common positive rational radius permits both
signs of a perturbation with zero sum on every tight row. Extremality
thus gives separation. Two touched cuts have a pair of touched
replacements. Submodularity or posimodularity and positivity preserve
all signed row sums on the active support. Maximal laminar reduction
retains separation. The integral token argument in CorrectedLaminarBudget
and the linear rank argument in CorrectedLaminarRank force a half edge.
This is a mathematical progress result. Constructing and pricing the
projected optimizer and the packing are still open obligations.

## Ordinary minimization suffices

`CoordinateMin.selected` makes one initial objective call and n² coordinate
calls. Coordinates are all ordered vertex pairs interpreted as unordered
keys. Duplicates and diagonals are harmless. Each call fixes the attained
objective and all previously attained coordinates by equality rows. The
prefix defines a face by the midpoint argument in `refine_face`. At the
end every edge value is forced, so the projected vector is extreme even
when the extended optimizer returns arbitrary flow witnesses.

`selected_spec`, `selected_oracle` and `produce_spec` give a seed with
at most m(1+n²) minimizations against a compact LP with these additional
rows. `Optimizes` assumes exact linear minimization on feasible requests.
No vertex or progress oracle remains. This call count does not bound
the work per minimization or the rational widths of their answers.

## Constructive Eulerian packing

`Pack.allocate_spec` in CorrectedPackingDescent is for finite integer
edge tables with explicit distinct identifiers, including loops and
parallel copies. Every cut must have even size. For k positive it
constructs k disjoint edge sets. Each connects all pairs whose edge
connectivity is at least 2k. The methods use exact integer comparisons
and a bounded flow procedure, with no supplied split decisions or
initial coloring. In the paper application k here is q+1.

* `canSpan_spec` reduces graphic span to an integral flow check. Each
  original identity contributes one unit per cut it crosses.
* `paint_spec` uses m(m+1)+km(m+2)+1 iterations for m active edges.
  If a free edge can enter a color, add it or exchange for a lower
  edge. If every color spans it at its current level, raise its level.
  The sum of levels plus the sum of one plus level over assigned edges
  increases. A missing level gives a block spanned internally by each
  color. A complete assignment gives a low-degree vertex by handshaking.
* `combine_spec` lifts colorings through simultaneous contraction of
  all components of the block. `safe_partner` derives a splice from
  the even splitting lemma when the block is empty. The executable
  scans a list of n times the square of the input length of triples
  and checks the actual connectivity of every pair.
  `restore_spec` assigns both spliced edges the same color on return.
* `descent_spec` proves one active identifier disappears per step at
  minimum. The implementation caches the updated endpoint table and
  the colors. The returned sets may have cycles. The projection to
  simple forests and the charged implementation require further proofs.

## Forest lists for the controller

`Pack.produce xs Z q` reads the original edge rows of the seed, uses two
tagged copies of each key and requests q+1 colors. `doubled` proves the
exact boundary count. `project_joins` proves that projecting to keys and
greedily omitting redundant edges preserves endpoint connectivity.
`acyclic_of_forest` converts the cut witness for each retained key into
the bridge property. `two_copies` injects the forests using any one key
into its two tags. These results combine in `produce_spec` to prove
`CorrectedVoting.Packing` and in `produce_length` to bound each list by
the number of input rows. Both regimes use precisely this interface.
The deterministic executable does not enumerate forest tuples.

The recursive endpoint and color caches use explicit `Memo` data passed
across calls. An earlier function-valued version led to repeated work in
the interpreter. On the same test with four disjoint routes of length two,
the first run was interrupted after three minutes. The explicit tables
passed that test along with the doubled triangle and empty case.

## Measured packing and revised runtime boundary

`Pack.Meter.packed` returns materialized rows and an integer work count.
`packed_spec` identifies those rows with the unpriced producer and bounds
the count. `uniform_packing` gives one polynomial independent of the
instance. `Raw.Binary.polynomial_of_seed` supplies the forests in both
regimes and retains the joint failure, output and work statements.
Its single producer hypothesis is now `PolynomialSeed`. Correctness and
a justified price for the seed are still required.

The packing price is defined on scalar slots of a padded binary RAM.
Each slot allows operand reads, writes and control plus a scan of the
addressable arena for indirect accesses, charged at Binary.heavy. The
computation addresses seed keys and endpoints by index. Original
rational weights and numeric IDs stay in the controller input table.
For m input rows there are at most 2m tagged identities. The number of
colors is at most n on the branch that performs the preparation.

* CorrectedFlowTariff charges a capacity matrix scan, n residual-search
  sweeps per round and a matrix update for each successful augmentation.
  Route lists have at most n arcs. Cell magnitudes are bounded by twice
  the number of active identities. The bound also covers loops.
* CorrectedPaidScan, CorrectedPaidExchange and CorrectedPaidPaint charge
  the executed searches and the scheduled height passes. Table and
  control prices are padded by the full input size for each scan.
* CorrectedPaidSplit and CorrectedPaidReduction charge every pair query
  at a tested triple or every representative search in the contraction
  branch. CorrectedPaidDescent includes the table copies and lift.
* CorrectedPaidProjection charges a connectivity test per projected
  key and the masks and row scans. CorrectedPaidPacking bounds addresses
  and integer registers using the padded arena and proves a total bound
  on the returned work count. This is an algorithm-level cost model.
  It does not describe compiler optimizations, memory management or
  wall-clock time. The identification with the intended machine and
  sufficiency of the declared tariffs require independent semantic review.

## Reduction to decisions with a gap of one unit

`SeedBudget.generate_spec` replaces exact numerical optimization by the
Boolean contract `Probes` in CorrectedBudgetSeed. For H = m+1 and W the
weights multiplied by the product of input denominators, the query
requires a feasible residual vector x with 2 x_e ≥ 1 and
H W(F) + 2 H ∑_{d outside F} W_d x_d ≤ T. The test must accept every
such request. Acceptance must imply feasibility with threshold T+1.
Here F contains the edges already purchased. Each query uses only F,
the next candidate e, a threshold, the graph and the parameters.

`RationalVertex.vertex` selects a rational vertex of no greater cost
than any feasible point by maximizing tight original constraints within
a cost ceiling, without counting that ceiling. This and projected
progress prove existence of an affordable half edge. In a trial at
budget b, round r uses T = H b + r. After m rounds the total extra cost
is at most m < H. Thus any result costs at most b in the unscaled
integer units W. Every b at least twice a feasible comparator succeeds.
The final coverage test uses bounded flow. `bisect_spec` requires no
monotonicity below the comparator's doubled cost. The number of budget
iterations is the bit length of twice the total W, bounded by
`ceiling_digits`. There are at most m² decision calls per trial.
This route makes no exact minimization calls. The gap decision solver
and complete accounting of this seed still require implementation.

### Strict linear feasibility

The integer matrix solver in StrictLP.loop takes finite row and
column lists for caching and an iteration limit. The specification reconstructs the
perceptron from a trail, uses exact positive integer row multipliers,
rounds a frequent violation to a grid with denominator 8d², and
changes the rows using integer operations. StrictLP.loop_sound
gives a rational strict witness for any positive answer.
StrictLP.loop_complete gives a positive answer in limit d L steps
when there is a point and each of its d positive unit shifts strictly
feasible with squared norm at most 2^L. This is a promise guarantee.
There is no guarantee of a negative answer for a feasible system
outside this promise. Witnesses, shifts, rational change-of-basis
matrices and determinants are proof objects and are never inputs.
See CorrectedPerceptron, CorrectedNormalizedRows, CorrectedRankOneChange,
CorrectedRescalingLoop and CorrectedDeterminantLimit. Still required
are the graph reduction, slack repair, and binary cost analysis.

### Constructive seed

SeedMatrix.compute xs q is now unconditional. The theorem compute_spec
assumes just Raw.Valid xs. For threshold T, the explicit integer matrix
uses one homogeneous coordinate, all n(n+1)/2 unordered keys (including
diagonal), and all n⁴ ordered shipment cells. Every adjacent pair with
connectivity at least q+1 has its own shipment constraints, with upper
capacities, upper bound one, one-sided skew and lower balance. The other
adjacent pairs have forced fraction one. The graph test uses integral
augmenting paths. No list of cuts is constructed.

CorrectedAffineTest lifts exact bounded points to StrictLP.Simplex by
integer scaling and gives additive error 1/D in each inequality on
acceptance. CorrectedMatrixMagnitude and CorrectedMatrixWitness supply
coefficient bounds and exact bounded witnesses from Flow.Compact.
CorrectedSeedMatrix and CorrectedSeedTranslation specify executable
integer constraints and prove their interpretation. The possible loss on
each cut is at most C/D, where C = 1+n+2n². CorrectedApproximateShipment
and CorrectedCutRepair prove that increasing each residual fraction by
C/D, capped at one, repairs every cut and every half-edge constraint.
CorrectedPriceRepair sets D = 1+2HWC, with W the sum of cleared prices,
so this change and the budget-row error together cost at most one
scaled unit. CorrectedConstructiveSeed composes these facts with the
budgeted rounding proof. Binary charging and integration with the full
runtime remain open at this checkpoint.

## Combined result on raw data

The entry point is LightEFTSpanners.Raw.Binary.end_to_end in
CorrectedEndToEndRuntime. The jobs algorithmTwo and algorithmThree
are specializations of two and three with actual producers.
The theorem instantiates polynomial_of_seed with the proof
SeedMatrix.Meter.polynomial_seed. There is no seed, packing, optimizer,
ordering, tape assignment, cost function or correctness hypothesis
for an external subroutine in this statement.

Read Verified, Outcome, Job.failure and Job.output_iff in
CorrectedBinaryJob for the meaning of the result. The work guarantee
is for every tape, including rejection exhaustion. The simultaneous
stretch and competitive-lightness guarantee is with respect to the
unconditional tape law. Failure includes exhaustion. The source is
a finite product of fresh uniform words of power-of-two range, charged
by its full bit capacity. The guarantee is on the rational simple
graph domain only, including the deterministic saturated branch.
Input size is n + m + inputBits + s + 1. Confidence s and the vertex
count enter numerically, while f, k, positive rational epsilon and
eta, edge IDs and weight magnitudes enter by binary length.
The measured work is an algorithm-level binary RAM tariff, not
execution time for Lean's evaluator or a compiled host architecture.

### Seed tariff and supporting bounds

* CorrectedIntegerGrowth and CorrectedSolverRegisters bound matrix
  growth, normalization products, the accumulated perceptron position
  and partial sums. A row transformation with grid M multiplies
  coefficient magnitudes by at most (1+2d)M². Each failed iteration
  therefore adds at most that many magnitude bits. The register
  scratch bound includes dot products and the signed update.
* CorrectedPaidPerceptron and CorrectedPaidRescaling charge a scan
  of all rows and a cached position update per inner step.
  The cached position equals the exact sum of the trail. Charge the final scan, frequency computation,
  normalization, direction and changed table as applicable. The
  charged loop equals the solver and satisfies the indicated slot
  bound. Safe tracks every matrix reached, including failure.
* CorrectedProbeDimensions and CorrectedPaidProbe bound every call
  by 1+n²+n⁴ columns (including repetitions in the cache), and at
  most 3+n²+n²(3n²+n+1) rows including the homogeneous positivity
  row. Pair classification is padded to a capacity construction and n
  augmentations per pair. Matrix assembly reserves a full scan for
  every coefficient, including scans of original rational records.
  The charged trial uses the actual number of solver iterations.
* CorrectedPaidPurchases performs a full scan even after a hit.
  CorrectedPaidBudget charges each trial, including unsuccessful
  trials and the final purchase run at the selected budget. It
  pays for the preserver checks by the same all-pairs tariff.
* CorrectedSeedMachine pays for a scan of a padded arena for every
  scalar slot and prices the signed word including scratch at
  Binary.heavy. The accounting is separate from the mathematical
  SeedData field counting exact optimization calls (zero).
  CorrectedPolynomialSeed establishes the uniform size bound.

The chronological sections above describe earlier checkpoints.
Open obligations in those sections that are explicitly addressed
by later sections do not remain premises of end_to_end. Verification
receipts, semantic review, and CI status must be read separately.

### Execution refinements

CorrectedSmallSeed proves every preserver is the entire graph for
m ≤ q+1 and small_compute identifies this with the same seed.
SeedMatrix.Meter.machine uses this branch and charges records.
The general solver uses explicit memo tables for the current
perceptron position and the matrix between rescalings. Its
search_spec and run_spec prove exact agreement with the trail
and functional-matrix specification. CorrectedSeedExecutionBounds
instantiates both Safe and the query work bound at the purchase
states used in every trial with budget at most top. The inductive
proof of search_spec in CorrectedPaidBudget enforces that bound on
the midpoints, even on unsuccessful trials.

scripts/CorrectedConstructiveTests.lean covers contradictory and
feasible one-dimensional systems, zero rows, signed rounding, exact
integerization, both jobs in saturation and outside saturation on
empty and nonempty sparse examples. The nonempty examples outside
saturation take the small-seed shortcut. The high-degree polynomial
general solver is intended for the asymptotic claim and has not been
benchmarked on a full dense graph.

### Individual fair bits

CorrectedIndependentBits defines a uniform Fin 2 bit at every
(position, host, repetition, unordered key, bit offset). The
binary place-value map is bijective, including for empty words.
Fair.bits_event proves exact equality of probabilities for every
event on the word tape. CorrectedBitSourceRuntime proves
Job.addressCount_eq and Job.bitFailure_eq. In particular, for each
job the bad event is exactly the absence of an accepted output with
the stated properties. The theorem Raw.Binary.end_to_end_bits uses
the same polynomial and includes every bit of every allocated word.
Job.wordView specifies how to read the bits in place as little-endian
words. The sum in Job.wordValue describes the value already stored
in a word, and is not a separately charged conversion program.

## Theorem 13 with explicit lightness and storage bounds

Start at `Raw.Binary.theorem13_runtime` in CorrectedTheorem13Runtime.
This is the rational simple-graph specialization for f ≥ 2. For each
algorithm the same successful output and the same attained comparator
satisfy **both** bounds. Write L for λ(n,(1+ε)2k) and
U for 9 + (2048/ε) n^(1/k). The caps are

* Algorithm 2 uses min(2 + 256 f L, 2 + 256 f U).
* Algorithm 3 uses min(2 + 256 L/η, 2 + 256 U/η).

The proof uses the existing NativeWeighted.CorrectedIntro.extremal_envelope
through rational_envelope. It specializes end_to_end_bits with the same
uniform work polynomial and unconditional failure probability. There is
no new union bound and no second execution. For fixed ε, η and n ≥ 1,
the explicit terms have the numerical growth claimed in Theorem 13.
For n = 0 the displayed formulas are retained without absorbing constants.

The Storage conjunct in CorrectedJobStorage bounds the actual input
encoding, the comparison with q+2 even when saturation skips all forests,
the controller and distance addresses, and the length of a tape word.
It bounds distance candidates and every partial minimum for every sampled
graph. In the active branch it also bounds the packing arena and registers,
the seed arena, and the signed solver width. PurchaseRegisters applies to
every candidate and purchase round at every budget up to the top of the
binary search. It includes query agreement, work, and InRegisters for
every rescaling step, including the terminal matrix. The invariant
records normalization and position operands. StrictLP.Meter.scratch
bounds partial dot products and update arithmetic separately.
These are capacities for the declared RAM model. They do not assert
a formal translation of the program into native machine instructions.

## Execution schedule after independent review

The following conventions are part of the algorithm-level binary RAM
model for the final jobs. They apply to the code above in place of any
earlier description that would prepare the same data twice.

1. Retain input rows in the wide input table. The packing stage takes
   a view of their endpoint keys. Its local addresses and endpoint
   records never have to hold a wide input ID or a rational numerator.
   Read IDs and weights from the original rows in the corresponding
   wide stages. The final scan copies whole selected rows.
2. In `Binary.active` compute `candidates` and `compileTables` once.
   Project the labels once, in table order. `tableIndex` uses those
   labels for enumeration. `labels_eq`, `indices_nodup` and `indices_all`
   justify the enumeration. Use the stored lengths and (n+1)n/2 to
   size the tape. `scheduled` retains these buffers for
   `executePrepared` and `prepareWithTables`. `active_eq` proves equality
   of the complete dependent job with the original specification,
   including tape shape and the result and charge for every tape.
   The specification's component enumeration and sort are proof-side
   descriptions of these same buffers.
3. Use consecutive little-endian words, addressed by candidate position,
   host ordinal in the compiled table, repetition and triangular index
   of the sorted pair (including equal endpoints). The frame traversal
   increments a position counter. Its tail-function notation denotes
   a view at the next position. Host traversal carries the ordinal
   alongside the table entry. No nested function chain or repeated
   component equality computation is required for an address.
4. For both tape sizing and capacity, `Fair.width` computes c = D f
   first, returning 1 immediately when c = 0. Otherwise start at 1 and
   multiply by n exactly s+1 times before multiplying by c. The
   `8*(s+1)` part of `setupSlots` covers both loops. There is no
   discarded oversized square. Both callers have n positive whenever
   c is positive. `Fair.width_intermediates` bounds each live power
   and product, including c. `Fair.width_eq` preserves the formula used
   in the law and capacity proofs. In the first review's empty example
   (n=7, f=2, k=1, s=10000, ε=1/3, η=0) both counts vanish, the tape
   width is 1 and the capacity is 33. The new tests also check zero
   slots at s=2^40.
5. `Storage` includes the seed register allocation and the reachable
   purchase invariants. The arithmetic lemmas are supporting theorems.
   `StrictLP.Meter.scratch_mixed` bounds two independent partial dot
   products, with independent final coordinate factors.
   `scratch_alter` applies the bound to the actual signed update with
   b·b and x·b on the full coordinate set. The earlier `scratch` is
   the equal-product specialization.
