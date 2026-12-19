# Source-to-Lean status map

[Two addressed words](verification/PREFIX_STATE_20261219.md) hold the
binary counter and consumed prefix across retries. Reading both back
preserves the full report. A separate polynomial accounts for storing
and retrieving them on all inputs.

[Demand-driven sampling](verification/COMPACT_PREFIX_20261219.md) rejects
malformed sources without requesting a bit. On parsed inputs the checked
vertex and edge solvers stop at the first complete frame. Under independent
fair bits, the validity and simultaneous price guarantees persist. The
polynomial work counter includes every retry and the preliminary parser.
Complete physical bit time remains open.

[Fresh bit requests](verification/COMPACT_FRESH_20261219.md) use a
binary counter to build the entire tape, allowing redundant high zeroes in
the length word. With an independent fair-bit primitive the distribution
of the returned frame has the simultaneous price bound. The work
counter includes the bit loop, the length calculation and the copied
solver. This is a recorded-work result.

[The binary confidence interface](verification/COMPACT_BINARY_20261219.md)
computes a common fair-tape length from the literal graph length and the
confidence word. Both models have the [simultaneous comparison
guarantee](verification/COMPACT_OUTPUT_20261219.md) and copy all three
external bit lists, including the unused suffix. The recorded bound is
polynomial in graph length, confidence width and numerical confidence.
The caller supplies the uniform tape. The [sequential mask reader](verification/SEQUENTIAL_CUT_FRAME_20261219.md)
is a separate path for supplied list storage.

[Exact comparisons for Theorems 3–5 and 28–32](verification/EXACT_COMPARISONS_20261219.md)
give explicit constants and separate the two power hypotheses. The proof
of Theorem 5 compares both exact integer factors without a supplied oracle.

[Proof corrections and scope](CORRECTIONS.md) records the endpoint repairs and
normalizations. [Theorem 29](DirectedFlowCutGap/ExactUnitCostComparison.lean)
now has an unconditional comparison at bounded choices of exact parameters.
[Theorem 33](DirectedFlowCutGap/OriginalMassUniformLaws.lean) has finite
uniform laws at the original total in both models. The near-linear list
target at the original factor on arbitrary dense graphs is separate.

Pinned source: Bodwin–Samborska, arXiv:2604.03412v3 (9 July 2026).
This is a partial checkpoint. The main vertex and edge rounding bounds,
randomized output guarantees, and attained optimum and corollary interfaces
are proved. Both pipelines execute from original graph bitstrings with a
polynomial random-read bound. The physical fractional prefix and packed
integer controller have separate deterministic polynomials. The composed
vertex, edge and adaptive charge counters also have polynomial bounds in the
original input dimensions. The original-input solvers also have counted parsing,
and the adaptive solver can reuse a single charged threshold-demand computation.
The physical source entry counts serialization, binary dispatch fuel, validation and terminal decoding. The edge solver also measures flat price and weight matrix assembly, line adjacency, fractional row projection, gadget cut projection, and final output conversion. `PaidDirectEdgeWire.wire_line_polynomial` bounds the additional scalar line preparation on every literal edge source and tape, and `edgeWithLineControl_value` preserves the entire earlier paid result. `wire_boundary_polynomial` also includes the additional indexed price decode and final cut or witness projection. `FramedSolverRecords.edge` and `FramedSolverRecords.vertex` retain the earlier paid result while carrying the modeled framing record count through success or rejection. `wire_round_work_polynomial` additionally accounts for the reached fractional-row and successful cut projections through all attempted adaptive rounds. The joined original solver bounds carry measured gadget work through the reached edge rounds and cache work through the vertex solver, together with their source records. `OriginalSourceFraming.readBinary_checked` proves a bit-model bound for framing, including malformed and truncated inputs. `PhysicalSourceInputJoin` reads the three retained tables and invokes the original typed validators. `PhysicalSourceInputJoin.vertex_arrays` and `edge_arrays` bound the modeled typed input array work, including rows assembled before rejection. `FramedVertexStorage.array_polynomial` joins those vertex arrays to the fractional cache and the returned plan arrays. `BinaryLineLabels.prepare_control_polynomial` bounds nested line tabulation and its indexed reads. `FramedDirectEdgeWire.recorded_polynomial` bounds the combined recorded work on successful edge executions. The complete bit-time composition still needs a width-sensitive refinement of the remaining structural word operations.

`PaidFramedVertexWire.wire_polynomial` and `PaidDirectEdgeWire.wire_polynomial` extend the recorded-work bounds to every original source and literal tape. A failed round keeps its incurred charge, and later rows and samples execute only after the preceding one succeeds. The returned results, unread suffix, and old phase charges agree pointwise with the earlier entries.

The [addressed original-input work bounds](verification/ADDRESSED_RESOURCE_BOUNDS_20261129.md) extend the polynomial recorded-work guarantee to the executable entries that initialize their own addressed cache and frame the literal source. The run bound accounts for live physical records, retained extent, and ordered events. The final vertex and edge polynomials cover framing, addressed table reads, typed validation, and the existing paid solver cores on every literal source and tape. Their argument is source length plus the numerical confidence degree. A single structural bit-time proof for the remaining inner solver operations is still open.

The [repeated machine comparison proof](verification/MACHINE_SAMPLE_COMPARISON_20261201.md) runs a fixed rational comparator in the restored-sample minimum of both original entries. The successful frame decoder supplies the exact step count, and the original parsers supply the stored-field bounds. The proofs preserve the complete optional output, literal unread tape and finite fair-tape laws, and bound the composed recorded work. Prices among the rounded cover rows within each sample still use the earlier routines.

The [framed cover-row comparison proof](verification/MACHINE_COVER_ROW_COMPARISON_20261201.md) runs inside both original-input solvers. The same complete optional result and fair-tape laws follow at accepted inputs, with explicit polynomial recorded-work bounds. The [weak connectivity screen](verification/WEAK_CONNECTED_FACTOR_SUPPORTS_20261201.md) prunes the universal exact edge-factor search while preserving the original total-weight parameter.

Both original solvers run the fixed machines for the setup size, products, sums, and draw bound. The result, unread tape, and fair-tape laws are preserved, and the composed theorem bounds recorded work by a polynomial in the source length plus numerical confidence. Structural bit time for the remaining callbacks is open. [Machine setup arithmetic](verification/MACHINE_OUTER_ARITHMETIC_20261201.md)

For four or more vertices, the exact universal edge factor already stabilizes by a total weight of half the number of possible nonloop arcs. The compiler uses this cutoff in its exhaustive search. When the original budget times a fixed multiple of the original factor covers the number of possible nonloop arcs, the vertex-near-linear uniform edge family follows at that multiple of the original factor up to a constant. [Exact half-budget cutoff and uniform families](verification/HALF_BUDGET_EDGE_FACTOR_20261201.md)

The [guarded rational edge sampler](verification/GUARDED_LARGE_BUDGET_EDGE_FAMILY_20261201.md) uses the original graph bits and a literal fair tape. The budget guard gives a vertex-count uniform horizon with marginal at most eight times the original factor times each arc weight. The fallback keeps the same marginal and validity bounds with its own horizon. The frame requires an empty explicit-demand list, and exact factor and cut search remain exhaustive.

The [paid compiler-slot proof](verification/PAID_COMPILER_SLOTS_20261202.md) records the original fixed program's reached address tests, solver offset and instruction label shifts. The checked dispatch result is unchanged, with a proved reserve for those compiler operations.

The [binary-plan output proof](verification/BINARY_PLAN_OUTPUT_20261202.md) gives an alternate original edge entry with the same optional bit frame on all sources and tapes and a polynomial recorded charge.

The [direct mask and tape proofs](verification/DIRECT_MASKS_AND_TAPE_20261202.md) write the same output bits and recorded fees by traversing the mask arrays, and bound the numerical precision on the tuned branch and the number of bits consumed by the original threshold sampler.

The [streamed instruction entries for both original solvers](verification/STREAMED_ORIGINAL_OUTPUT_20261202.md) use the tail-recursive instruction writer and the same checked loader. The new complete optional bit frames match the earlier frames on every original source and tape. Recorded work remains polynomial, with full structural bit time separate.

The [literal horizon and streamed instruction proofs](verification/LITERAL_HORIZON_AND_STREAMED_ROM_20261202.md) bound the original threshold wire's family size by a polynomial in literal source length, independently of numerical precision. The fixed checked dispatcher also has a tail-recursive slot writer that produces the same instruction bits and preserves the complete dispatch result with measured writing and loading fees. General exact-factor preprocessing, priced-cut search and the surrounding structural bit-time obligations remain separate.

The [original-budget horizon selector](verification/RATIONAL_HORIZON_CHOICE_20261202.md) chooses the smaller of the numerical-precision and positive-arc horizons before constructing either cut family. On a decoded positive-dimensional original threshold frame it verifies the shorter bound, valid original cuts, the bounded-rejection law, unconditional marginals at the original budget factor, and the exact unread suffix when the tape suffices. General dense near-linearity and the full bit-time obligations remain open.

The [packed canonical instruction stream](verification/PACKED_ORIGINAL_ROM_20261202.md) replaces fixed runtime block generation in both original solvers with kernel-checked serialized segments. The output frames still agree byte for byte with the earlier solvers.

The [indexed packed-ROM option](verification/PAID_INDEXED_PACKED_ROM_20261203.md) tabulates the immutable instruction and exact recorded fetch fee for each slot on larger fuel budgets. A closed charge specializes the canonical below-threshold compaction test. Both complete original output frames and their fees agree with the packed reference.

The [near-unit shortcut](verification/NEAR_UNIT_HORIZON_20261202.md) bypasses the general profile when a direct cutoff gives the exact original factor and the positive-arc horizon is no larger than the least possible tuned horizon. The original literal sampler returns the same full output for every source and tape.

The [mandatory-arc surplus sampler](verification/NORMALIZED_SURPLUS_QUOTA_20261202.md) gives at most twice the vertex count in cuts at the original factor. The guard uses the surplus above unit weight and the count of arcs that every reachable original demand path must use. The sampler builds the quotas directly from those arcs. Its [measured original-input entry](verification/MEASURED_NORMALIZED_SURPLUS_20261202.md) accounts for the binary guard, mandatory mask and count, branch-specific normalization and quotas, and the reached literal draw. The [paid heavy-arc variant](verification/HEAVY_RESIDUAL_SURPLUS_20261202.md) keeps the same vertex-count and original-factor bounds when the residual graph satisfies the surplus guard.

The [measured paid-arc residual entry](verification/MEASURED_HEAVY_RESIDUAL_20261202.md) verifies binary membership at the inclusive 1/8 threshold, the original residual guard and quota construction, the reached tape selection and the output lift. It can lift only the chosen cut, with exactly the same optional result, internal sampler fee and unread tape on every literal input. The recorded polynomial includes the lift whenever a cut is selected.

The [refined original surplus guard](verification/SURPLUS_EXCESS_20261202.md) replaces a worst-case weight allowance per nonmandatory arc by a common ceiling and the sum of weights above it. It gives the original-factor family within twice the vertex count when the refined guard holds. The original-frame entry preserves the old band and admits additional dense graphs while preserving the fair-tape law and exact unread suffix.

The [measured refined surplus sampler](verification/MEASURED_SURPLUS_EXCESS_20261202.md) uses the earlier binary guard first. On refusal it measures the scaled excess check with exact binary arithmetic and keeps the same ordered quotas and complete optional literal outcome. Its polynomial covers recorded work for parsing, the reached guards and the reached draw.

The [refined surplus block theorem](verification/REFINED_SURPLUS_BLOCKS_20261202.md) synchronizes different short quota families. Under original threshold-path coverage, a per-block surplus or below-unit certificate, and positive-arc overlap at most b, it gives exactly 2n uniform slots at marginal 8b times the original factor times each original arc weight.

The [checked labeled surplus sampler](verification/LABELLED_SURPLUS_DRAW_20261202.md) checks a supplied vertex labeling and block budgets before drawing from the actual `2n`-slot family. Its fair-tape marginal is at most eight times the original factor times arc weight. Successful cuts satisfy all original threshold-one demands, and the literal interface records consumed and unread bits.

The [measured used-label sampler](verification/METERED_LABELLED_SURPLUS_20261202.md) prepares at most one quota list per used label and measures the reached binary checks, modular list lookup and tape draw. It gives the same complete optional result, fee and unread tape. A separate heavy-arc theorem lifts the labeled family from a checked residual graph to the original demands at the original factor.

The [original graph and binary-label entry](verification/BINARY_LABELLED_SURPLUS_WIRE_20261202.md) reads the existing original graph bitstring and a separate list of binary label words. It checks label values and row count, preserves the exact typed result and literal tape, and measures the reached parsing and draw under the recorded-work model.

The [local label-span guard](verification/LOCAL_LABEL_SPAN_20261202.md) uses a certified bound on how many arcs a path can visit within a label class. The checked sampler admits additional blocks by testing original arc weights as possible ceilings. The original `2n` uniform family and original-factor marginal follow for accepted labels.

The [sorted surplus guard](verification/SORTED_QUOTA_GUARD_20261202.md) reduces the best local ceiling test to summing the largest permitted nonmandatory weights. It preserves prior accepted draws and certifies the same original-factor marginal for its checked class. The binary top-quota routine has a separate recorded work bound.

The [measured sorted block preparation](verification/MEASURED_SORTED_BLOCK_20261202.md) applies the binary guard to original graph fields and produces the same normalized quota list for accepted blocks under an explicit recorded budget. The final-vertex lemma separately bounds compatible paths by class size minus one.

The [automatic sorted original-input entry](verification/AUTOMATIC_SORTED_LABELS_20261202.md) derives weak components, tries earlier block preparation first and uses the binary sorted guard on its fallback. Its full optional result and unread tape agree with the checked sorted-label draw. The original-wire law gives the exact fair-tape rejection probability and bounds the unconditional arc marginal at the original factor under that guard.

The [sparse sorted preparation](verification/SPARSE_SORTED_PREPARATION_20261202.md) omits absent pairs from binary sorting and skips label blocks with no arcs. It preserves the exact sorted guard, selected cut and fair-tape law.

The [balanced sorting work bound](verification/LOG_SPARSE_SORT_WORK_20261202.md) accounts for each reached merge level. The binary graph guard can use the actual arc count for its sorting and top-quota summation bounds, with the ambient scan still charged.

The [balanced binary quota option](verification/BALANCED_BINARY_QUOTA_20261203.md) checks the same sorted guard and prepares the same ordered block cuts with a quadratic recorded addition bound in the selected quota length.

The [checked binary quota option](verification/CHECKED_BINARY_QUOTA_READS_20261203.md) accounts for checked indexed reads for the original total, mandatory-mask inspection and counting, and retained arc collection. Its graph and block variants prove the same exact sorted predicate and ordered cuts under the input-width and span hypotheses. The outer addressed-machine runtime remains open.

The [sorted paid-residual sampler](verification/SORTED_PAID_RESIDUAL_20261203.md) includes each original arc of length at least 1/16 when n ≥ 4 and the original total exceeds one. If the remaining graph passes the sorted component guard, it verifies exactly 2n uniform slots at eight times the original factor, and transfers validity, the finite fair-tape law, and exact unread tape to the encoded original input.

The [measured sorted paid-residual draw](verification/MEASURED_SORTED_PAID_RESIDUAL_20261203.md) charges original parsing, checked graph mass, reached cutoff and sorted residual preparation, and the selected output lift. Its full optional result and unread tape match the residual reference for every input. The finite fair-tape marginal uses the original factor when the residual guard accepts.

The [checked-index sorted paid-residual entry](verification/CHECKED_SORTED_PAID_RESIDUAL_20261203.md) charges original heavy-arc vector reads and the sorted fallback’s graph reads when the fallback is reached. It preserves the literal outcome and inner sampler fee on every source and tape, with a separate recorded-work cap.

The [automatic weak-component entry](verification/AUTOMATIC_WEAK_LABELS_20261202.md) derives the labels from the original graph, including zero-weight actual arcs, and runs the measured labeled sampler. Its bounded draw uses the supplied literal random tape, and the per-block surplus or below-unit guards still apply.

The [original-input projection and residual-budget proofs](verification/ORIGINAL_PROJECTION_AND_RESIDUAL_BUDGET_20261201.md) join the addressed round projections to both original solvers and compute the final comparison dimensions from the literal source. They prove pointwise output equality, cut validity under the stated input and tape hypotheses, the finite fair-tape laws, and polynomial recorded work. For Theorem 33, the residual-budget test also gives the vertex-count edge horizon at the original factor when the remaining modified weight fits the original budget. A smaller residual gives a deterministic cut with unchanged tape. The covered subclasses and the runtime obligations are stated alongside the executable entries.

At original total edge weight one, the [unit-budget sampler](verification/UNIT_BUDGET_EDGE_FAMILY_20261201.md) constructs at most twice the vertex count of valid cuts. Each arc has marginal at most twice its original weight, which is twice the exact original factor times that weight for at least two vertices. The literal graph entry checks the unit budget and proves the bounded fair-tape law with no priced-cut search.

The measured original unit-budget entry checks the total by binary arithmetic, decides the empty-cut branch with charged shortest-path calls, and emits the same ordered quota list on the remaining branch. It preserves the optional result and unread tape for every literal source and tape. Its deterministic preparation bound uses the source length and decoded dimension. [Measured unit-budget entry](verification/MEASURED_UNIT_BUDGET_ORIGINAL_WIRE_20261201.md)

For positive vertex count and original total weight `1 ≤ W ≤ 1 + 1/(2n)`, a separate sampler constructs at most `4n+2` valid original cuts with deletion marginals at most `4w(e)`. The bound is at most four times the original edge factor times each arc weight when `n≥2`. Both original projected solvers also share one computed field width across the reached modes and final comparison. [Near-unit sampler and shared comparison width](verification/NEAR_UNIT_AND_SHARED_PROJECTION_20261201.md)

For `n≥4` and `1 < W ≤ 1 + 1/(2(n−1))`, the exact universal edge factor is two for arbitrary real weights and prices. The rational evaluator uses this formula before searching graphs. A literal binary entry checks the interval and returns the exact factor with a quadratic recorded-work bound in stored widths. The existing vertex and edge setup arithmetic also has a bound in the binary widths of the dimension and confidence parameter. [Exact near-unit factor and setup work](verification/EXACT_NEAR_UNIT_FACTOR_AND_SETUP_20261201.md)

The [compact cache and fractional-cover proof](verification/ADDRESSED_COMPACT_CACHE_20261130.md) allocates three fixed-address words per logical cell and reads its own counters. Lean proves that the compact controller preserves all logical instructions, literal events, the old heap prefix and the terminal plan. The full addressed fractional table runs on the empty graph in the executable suite. The [compact resource proof](verification/ADDRESSED_COMPACT_RESOURCES_20261130.md) bounds the compact heap and charged work across the complete terminating controller trace and proves a polynomial bound for canonical fractional inputs including serialization, fuel computation and terminal readback. [The compact fractional entries for both original wire formats](verification/ADDRESSED_COMPACT_ORIGINAL_WIRES_20261130.md) share the checked charged source parser with earlier solvers and give the same full optional result and literal tape suffix. They have polynomial recorded-work bounds in source length plus numerical confidence. [The compact hard-round join](verification/ADDRESSED_COMPACT_HARD_ROUND_20261130.md) also runs the hard cutoff through the fixed compact addressed table, uses the literal tape guard and reads the actual terminal mask. Both full compact solvers retain the earlier result and polynomial recorded-work bounds. [Compact original-source framing](verification/ADDRESSED_COMPACT_FRAMED_WIRES_20261130.md) runs the fixed framing table over the literal original input, reads the three reached compact tables, and joins that validation with both compact solver phases. Complete outer structural bit time remains open.

The [combined binary validation for both original inputs](verification/VALIDATED_ORIGINAL_INPUTS_20261201.md) checks each reached relocation and preserves the entire optional cut or witness and unread tape. The work proof uses the exact instruction allowance and the stated record operations.

The [binary record-copy dispatcher](verification/COPIED_DISPATCH_RECORDS_20261201.md) charges instruction installation and the payloads read and written by the actual opcodes, collector and validator. The corresponding original vertex and edge wrappers preserve the complete optional result and unread random tape, with polynomial recorded work. Serialization, plan readback, rounding and pricing use the existing charges, and complete addressed-machine bit time remains open.

The [copied terminal reader](verification/COPIED_TERMINAL_PLAN_20261201.md) charges the concrete heap reads for tags, linked words and fractional rows on the actual returned plan. Its polynomial bounds follow from the reached heap and root widths at the positive collection threshold. Both copied original entries include the new readback charge and preserve the complete output and unread tape.

The [cached dispatcher and plan reader](verification/CACHED_DISPATCH_RECORDS_20261201.md) reuse installed instruction records and retain the exact snapshot charge across heap updates. Their complete results and fees agree with the original binary scans, including padded or invalid addresses. Both copied original-input entries now use these equivalent implementations.

The [heap ownership and framed original-input proofs](verification/CACHED_HEAP_OWNERSHIP_AND_FRAMES_20261201.md) preserve the complete cached run and fee while releasing the old heap before append. The framed entries run the shared fractional plan through the addressed shortcut and row-frame operations in both rounding modes. Their complete outputs, including unread tape, agree with the checked original solvers. The bound counts recorded work in source length plus numerical confidence.

The [copied original inputs with machine row comparisons](verification/COPIED_ORIGINAL_MACHINE_ROWS_20261201.md) join that fractional entry to the addressed sample and cover row machines. One computation of the original-source controls supplies both rounding modes and final price selection. Lean proves equality of the complete optional output and unread tape, and a recorded-work polynomial in source length plus numerical confidence.

The [closed-form binary charge proofs](verification/EXACT_RECORD_CHARGES_20261201.md) compute the same values and fees for scalar copies, cell and frame records, and comparisons. The copied dispatcher and layout preparation use these compiler rewrites. Their logical transitions and recorded charges agree on the complete run.

Fusing the instruction and record copies preserves the complete values and recorded fees. The cached dispatcher installs its fixed instruction table through a direct array traversal. [Proof and fixture](verification/FUSED_PROGRAM_RECORDS_20261202.md)

The [serialized checked instruction table](verification/LITERAL_INSTRUCTION_ROM_20261202.md) represents all nine opcodes in bits. Its decoder bounds work on every source, including malformed or truncated records. Both original-input variants decode the canonical program before dispatch and preserve the full optional output and unread tape. Their polynomial bounds cover recorded work with the fixed serialized program supplied.

The [paid instruction writer](verification/PAID_CANONICAL_INSTRUCTION_WRITER_20261202.md) charges the serialization of the typed checked program before the loader and dispatcher. Both original-input solvers preserve their complete optional output and unread tape, with a polynomial bound on the combined recorded charge in the source bit length and confidence parameter.

The [serialized final output frames](verification/SERIALIZED_ORIGINAL_OUTPUT_20261202.md) add the paid final result codec to both original bitstring entries with the paid instruction writer. Decoding recovers the complete optional cut or witness and the original unread suffix. Lean bounds the combined recorded work by a polynomial in the source bit length and numerical confidence parameter.

The [checked stable-band original wire](verification/STABLE_DYADIC_WIRE_20261202.md) uses the original total weight to certify the stable-band hypothesis before the draw. The computed catalogue has at most twice the binary logarithm of the maximum path length many exceptional bands. For positive vertex count, original weight below one and all nonexceptional bands have the near-linear original-factor family. The guard uses the existing exact evaluator, which remains exhaustive in general.

The [narrow critical budget windows](verification/CRITICAL_BUDGET_WINDOWS_20261202.md) give the original-factor uniform edge family away from at most ⌊log₂(n−1)⌋ multiplicative intervals for n ≥ 2. A positive precision k shrinks each interval to endpoint ratio 1 + 1/k and uses the horizon at n*k. The endpoints are defined as factor thresholds by infima.

The [precomputed exact budget profile](verification/EXACT_RATIONAL_BUDGET_PROFILE_20261202.md) computes rational cutovers and endpoint flags for the universal edge factor at a fixed vertex count. Given the table, a rational query returns the exact factor using at most one threshold test per possible failing integer. For reachable powers of two, the computed cutovers agree with the infima in the critical-window proof. Constructing the table still uses exhaustive enumeration.

The [adaptive precision proof](verification/ADAPTIVE_EDGE_PRECISION_20261202.md) constructs a safe positive precision from the exact precomputed profile at every rational budget. The original-frame entry accepts every valid positive-dimension frame with that profile and retains the exact finite fair-tape law at the original factor. The family horizon still depends on the numerical precision.

The [charged adaptive edge control](verification/MEASURED_ADAPTIVE_EDGE_CONTROL_20261202.md) measures original-frame parsing, actual arc-weight summation, precision arithmetic, rescaling and the final factor comparison against a packed profile. The complete draw agrees with the adaptive reference for every source and tape. Lean derives a polynomial recorded control bound from the source length, decoded dimension and intrinsic profile width.

The [exact profile shortcuts](verification/BUDGET_PROFILE_SHORTCUTS_20261202.md) generate the entire canonical profile through four vertices without exhaustive search and use direct formulas for both initial records in higher dimensions. The charged adaptive original-frame entry runs with its own generated profile. Higher records in dimensions at least five still use the exhaustive construction.

The [binary-indexed collector and instruction scans](verification/CHECKED_BINARY_MEMORY_20261201.md) preserve the full optional proposal and machine step. The work bounds charge binary address operations and count record moves as units.

The [tail-recursive compiler rewrite](verification/TAIL_MEASURED_DISPATCH_20261201.md) preserves the complete measured run and charge while carrying the charge in an accumulator. A two-million-step fixture checks fuel exhaustion, exact work and unread input.

The [checked original-input work proof](verification/CHECKED_ORIGINAL_WORK_20261201.md) preserves the complete optional result and exact unread random tape for both solvers. It counts collection and failed validation, plan decoding, parsing, line preparation and the reached paired rounding and price selection. The recorded bound is polynomial in the source bit length plus the numerical confidence exponent. The [charged setup proof](verification/CHECKED_FRACTIONAL_SETUP_20261201.md) serializes the literal fractional source and computes its instruction allowance by certified binary polynomial evaluation. Addressed-machine bit time still requires a width-sensitive realization of the array and record operations.

The [uniform-chain control proof](verification/UNIFORM_CHAIN_CONTROL_20261130.md) charges clone-label enumeration and adjacency construction through the original addressed mass and size solvers. It preserves the optional solver result and unread tape. The chain work is charged even when the later cutoff rejects the tape.

The [addressed fractional cover proof](verification/ADDRESSED_FRACTIONAL_PLAN_20261129.md) runs the fixed fractional instruction table and reads the terminal plan from its actual final addressed heap. Both original-input solvers use that plan for rounding. The proof preserves the cut or infeasibility result and unread tape, and gives a polynomial for the combined recorded work. The same checkpoint states the feasible-demand condition for cut-only output and a near-linear edge family at the doubled weight budget for Theorem 33.

The [addressed packed rounding proof](verification/ADDRESSED_PACKED_ROUNDING_20261129.md) connects the original hard-round encoding, the fixed addressed controller and literal-tape check, and the addressed mask read. It preserves the optional mask and exact unread tape and bounds the recorded work in the vertex count and numerical number of trials in the active range. The integer cutoff uses this implementation.

The [addressed solver rounding proof](verification/ADDRESSED_SOLVER_ROUNDING_20261129.md) uses the addressed cutoff in both literal-source solvers after addressed fractional cover. The original output and unread tape agree pointwise with the earlier solvers. Successful parsing and sufficient tape give a valid result. A feasible fractional comparator gives an integral cut. The source length and numerical confidence bound the combined recorded work.

The [measured solver control proof](verification/ADDRESSED_SOLVER_CONTROL_20261130.md) adds the binary arithmetic and selection costs of amplification to both original entries. The edge entry also charges measured decoding, line construction, gadget assembly, and edge-mask projection. The two entries still preserve the original optional output and unread tape, with a polynomial bound on the enlarged recorded work.

The [amplification price selection](verification/AMPLIFICATION_PRICE_SELECTION_20261120.md) measures the reached mask and price reads and the binary fee sums while preserving the earlier minimum and ties. `vertex_terminal_selection_polynomial` and `wire_terminal_selection_polynomial` carry the polynomial bounds through the original vertex and edge sources.

The [streamed amplification](verification/STREAMED_AMPLIFICATION_20261120.md) carries the current winner and totals through the literal sample walk. It records binary accumulation of the successful sample fees and preserves the earlier result and tape. `vertex_terminal_stream_polynomial` and `wire_terminal_stream_polynomial` bound the recorded work on both original sources.

The [measured cover rows](verification/COVER_ROW_SELECTION_20261120.md) compare stored cut prices by index and accumulate the previous fees in binary. Both original inputs preserve their earlier results, phase fields, and unread tape. The new recorded-work bounds include work already spent when a later row or sample runs out of tape.

The [edge array storage proofs](verification/EDGE_ARRAY_STORAGE_20261120.md) connect the source arrays, decoded prices, line arrays, physical cache and returned plan to one binary reservation schedule. The row and gadget proofs also bound the modeled array placements of each reached attempt. [The packed edge layout](verification/ORIGINAL_EDGE_PACKED_LAYOUT_20261120.md) adds the cutoffs of all reached rounds and the successful in-round projections in literal attempt order. Its polynomial bounds apply to the resulting reservation schedule. A full structural bit-time bound still requires preparation, stack, and other remaining word operations.

The [combined solver reservation proofs](verification/ORIGINAL_SOLVER_STORAGE_20261120.md) add reached vertex cutoffs and the final edge cut or witness arrays. Each recorded-work total and its explicit binary reservations have a joint polynomial in the original source length, numerical confidence degree, and initial address width.

The [round preparation layout](verification/ORIGINAL_ROUND_PREPARATION_20261120.md) attaches the modeled heavy, port, replica, and uniform preparation arrays before each reached cutoff in both original solvers. A separate binary payload copy proof tracks words and addresses in one contiguous allocation. [The round mask projection proof](verification/ROUND_MASK_PROJECTIONS_20261120.md) adds the modeled arrays of each reached weighted, uniform, and heavy mask pullback. The [explicit stack proof](verification/ORIGINAL_FRAME_STACKS_20261120.md) preserves both original measured executions and adds the modeled row and sample frame reservations. The [addressed mask and storage proof](verification/ADDRESSED_MASK_STORAGE_20261120.md) measures binary index construction and the port and full-fiber scans, and proves a disjoint block copy through an addressed bit-word store. The [payload trie proof](verification/ADDRESSED_PAYLOAD_TRIE_20261129.md) retains the existing sequential block-copy behavior and bounds the modeled copy work in the address and payload widths. A fixed-instruction lookup emits the exact stored word, distinguishes missing from empty payloads, and preserves the heap and input tape. The [payload write proof](verification/ADDRESSED_PAYLOAD_WRITE_20261129.md) adds a fixed-instruction trie update with caller return and the binary allocation guard on a supplied typed store. The old and new roots remain readable in the resulting heap. The [one-word copy proof](verification/FIXED_PAYLOAD_COPY_20261129.md) combines lookup, the allocation guard and insertion on a single addressed heap. The [fixed block controller](verification/FIXED_PAYLOAD_BLOCK_20261129.md) repeats that copy on one heap and matches the sequential reference for every count, including overlap and early failure. The preparation charges advancing and storing both keys. The [legacy-store entry](verification/LEGACY_PAYLOAD_BLOCK_20261129.md) now charges conversion, physical preparation and the fixed block through the halt. It preserves the disjoint initialized copy contract and every observation outside the destination. The [reserve-and-copy proof](verification/ADDRESSED_RESERVE_BLOCK_20261129.md) runs both operations in one fixed instruction table after measured preparation of a supplied legacy store. It retains the original base, returns the expanded extent and proves the exact fresh-range copy. The remaining obligation is to use these components with the solver’s source, storage and control phases in one addressed execution.

The [persistent array push proof](verification/ADDRESSED_ARRAY_PUSH_20261129.md) executes the reservation, both headers, ordered data copies and appended word in one addressed run. It charges the binary command generator and physical heap construction from a supplied store. This realizes a single bit-word array push with initialized source data and retains the earlier root and all observations outside the fresh range.

The [cached heap append proof](verification/ADDRESSED_CACHE_APPEND_20261129.md) combines three persistent array pushes into one addressed reservation and script. It prepares from supplied cached counters and encoded legacy data, verifies the exact appended cache cell and histories, and bounds preparation, reached instructions, physical growth and halt.

The [cache continuation proof](verification/ADDRESSED_CACHE_CONTINUATION_20261129.md) runs a second append from the root and extent returned by the first, without another legacy conversion or trie construction. The final heap retains both earlier roots. A paid live-heap lookup appends only the normalized key and distinguishes an absent key from an empty word.

The [read-backed cache append proof](verification/ADDRESSED_CACHE_READBACK_20261129.md) reads the cache length and both cumulative counters from the current physical trie and feeds the literal words into the next append. The initialized cache layout, its base, and the retained extent determine the operation. The physical heap length bounds the necessary read width.

The [addressed controller proof](verification/ADDRESSED_CACHE_CONTROLLER_20261129.md) joins all fixed reference instructions on one live cache. Allocation reads the stored extent directly. A complete run starting from a represented cache preserves the original control state, call frames, unread tape and ordered events. The framing of the original source and a whole-solver structural time bound remain separate obligations.

The [addressed original source proof](verification/ADDRESSED_SOURCE_WIRES_20261129.md) begins with the literal source bits, constructs the empty cache, runs the original parser, reads the three retained tables, and hands them to the original typed validators. Both complete solver entries agree pointwise with the earlier framed solvers, including validity and the unread random suffix under the existing tape bound. A joined structural bit-time bound from source to cut remains open.

The [native addressed runner](verification/ADDRESSED_NATIVE_EXECUTION_20261129.md) uses a Lean-checked compiler rewrite. Its cached interpreter agrees with the modeled runner on the complete state, ordered request and emit events, fuel exhaustion and recorded charge. The executable checks include original framing and both original solver entries.

The hard integer cutoff now calls a terminating packed interpreter without evaluating an initial fuel formula. `PaidTotalRawGraphExecution.complete_trace` bounds a complete reference trace using a tape extension inside the termination proof. The executable receives the original tape. `GuardedFuelFreeRounding.meets_old_entry` preserves the returned option and proves that recorded work stays within the earlier bound for every positive-level packed input.

The [packed cut-mask copy](verification/PACKED_MASK_ASSEMBLY_20261120.md) certifies the hard branch’s output word length, measured typed mask construction and each allocated address width. Its recorded allowance, returned mask and unread tape agree with the earlier implementation.

The [cached controller storage proof](verification/PACKED_CACHE_STORAGE_20261120.md) follows the initial cache fold and the executed packed prefix through halt or tape exhaustion. It bounds modeled persistent-array allocations, copy instructions, address widths and the operands of completed cache reads and appends.

The [measured mask readback](verification/PACKED_MASK_READBACK_20261120.md) uses binary index arithmetic and charges the cached reads of the actual final cut mask. Lean proves polynomial metadata work for every literal tape in the active regime and preserves the earlier result and recorded work.
[Physical amplified solvers](verification/PHYSICAL_AMPLIFIED_SOLVERS_20261119.md)
[Composed charge bounds](verification/PHYSICAL_AMPLIFIED_COST_20261119.md)
[Original input phases](verification/ORIGINAL_INPUT_PHASES_20261119.md)
[Physical source framing and edge composition](verification/PHYSICAL_SOURCE_FRAMING_20261120.md)
The [packed scalar execution](verification/PACKED_SCALAR_EXECUTION_20261120.md) includes the control instructions, initial cache and guarded charge accumulation. The same packed run supplies the measured mask reader. Lean bounds their combined work and links the cache and terminal mask allocations in one binary reservation trace for every literal tape in the active regime.

The [binary vertex fractional source proof](verification/BINARY_VERTEX_SOURCE_DISPATCH_20261120.md) joins the original physical parser, exact cached execution and counted terminal readback. Its separate cache layout follows the actual completed literal execution and bounds the binary reservations.

[Recorded work for every source and tape](verification/PAID_SOURCE_SOLVERS_20261120.md)
[Terminating packed rounding without numerical fuel](verification/FUEL_FREE_PACKED_ROUNDING_20261120.md)

| Source item | Verified scope at this checkpoint | Still required |
| --- | --- | --- |
| Theorems 1–2 | Main all-cost vertex and edge bounds, actual randomized guarantees, attained sum-flow duality, physical fractional dispatch and packed rounding on one literal tape. The original-input solvers preserve the verified output and unread suffix. | Complete deterministic bit-time bound for the outer composition |
| Theorems 3–5 | Exact comparisons and quantitative power-bound implications for c ≥ 0 | Complete bit-time analysis of the transformations |
| Corollaries 6–8 | The executable paired vertex and edge solvers achieve the minimum of both Corollary 6 factors. Attained normalized sparsest/concurrent-flow optima and weak-decomposition PMFs establish the mathematical corollaries. For Corollary 7, [the exact normalized edge optimizer and mode selector](verification/SELECTED_SPARSEST_EDGE_20261124.md) use exhaustive rational elimination. [The budgeted joint-path alternative](verification/BUDGETED_SPARSEST_EDGE_20261124.md) computes candidates with controlled cost and mass and selects the smaller verified finite-tape sparsity scale. [The vertex threshold and tape entry](verification/RATIONAL_SPARSEST_VERTEX_ROUND_20261124.md) rounds supplied rational lengths with both ideal sparsity bounds and the corresponding finite-tape probability bound. [The normalized vertex optimizer and repeated edge solver](verification/SPARSEST_OPTIMIZERS_20261124.md) compute endpoint-excluding vertex lengths and a selected finite vertex round, and amplify the budget-selected edge solver by actual sparsity on the original tape. [The amplified vertex solver](verification/AMPLIFIED_SPARSEST_VERTEX_20261124.md) uses the same exact objective per separated request and verifies a tunable failure bound on the original tape. [The original-input dispatch and width proof](verification/SPARSEST_DISPATCH_WIDTHS_20261124.md) handle already disconnected and inseparable demands, and bound the budgeted edge solver’s candidate count, stored fields and measured shortest-path calls. [The bounded vertex solver and cumulative edge path work](verification/BUDGETED_VERTEX_PATH_WORK_20261124.md) supply both vertex comparator scales with tuned finite-tape failure, and bound the reached binary searches across the actual edge candidate selection. `SelectedWeakCutLaw.verified` identifies the normalized law of the original-input sampler with the minimum of both loss bounds. [Measured binary covering](verification/MEASURED_CONCURRENT_COVER_20261124.md) preserves the complete covering state and bounds the state arithmetic, shortest-path calls and bottleneck comparisons on both typed graph inputs. [Measured budgeted covers](verification/MEASURED_BUDGET_COVER_20261124.md) refine every generated edge and vertex candidate and account for repricing, canonical binary conversion, covering arithmetic and oracle work, and emitted lengths. [Measured original sparsity selection](verification/MEASURED_ORIGINAL_SPARSITY_20261124.md) counts the named budget-grid and selection arithmetic and produces the same original edge and vertex tape results. [Measured path columns](verification/MEASURED_PATH_COLUMNS_20261124.md) account for binary comparisons along each retained path and the visit multiplicities. The budgeted edge and vertex solvers keep their exact scores, cuts and unread tape. [Measured sparsest preparation](verification/MEASURED_SPARSEST_PREPARATION_20261124.md) also accounts for free-resource detection, the harmonic threshold and scaling into the exact original rounding input. [Paid tape execution](verification/MEASURED_SPARSEST_TAPE_20261125.md) carries the measured bound through scaled input widths, original-graph rounding, binary score comparisons and tape exhaustion, with unchanged literal results. [Paid dispatch](verification/MEASURED_SPARSEST_DISPATCH_20261125.md) extends the modeled bound to typed graphs of every size and verifies the exact suffix when the supplied tape meets the stated budget. | Complete structural bit time and the unrestricted near-linear exact-weight decomposition horizon |
| Lemma 9 | Actual all-regime randomized law, uniform ε expected-size and n^(-κ) high-probability size bounds. `PhysicalEpochInputProgram.physical_epoch_input` produces exact original-label order and grid assignments from the stored mask and literal fair tape. | Deterministic bit complexity of the full controller |
| Theorem 10 | Cited background only | Not claimed formalized |
| Lemma 11 | Actual indexed-path level crossing, including infinite distances | Complete |
| Lemma 12 | Every selected demand is internally cut. The loop preserves processed-demand correctness. The packed controller computes the midpoint cut, updates masks and mass, and refreshes the cache on the same heap. Its input, guarded execution and cut readback have explicit cost bounds. The total positive-level entry uses its termination proof and runs without constructing fuel. | Complete outer deterministic bit-time bound |
| Lemma 13 | Actual restart sequence, analysis-epoch splitting, whole-trace bounds, outer recursion and explicit global parameters | Complete finite mathematical component |
| Lemma 14 | Actual uniform-level law, unconditional stopped-prefix expectation and full-epoch truncation bound | Complete finite component |
| Lemma 15 | Actual capped-ceiling horizon, active-state tail, unconditional outer cost and global parameter specialization | Complete finite mathematical component |
| Lemma 16 | Exact finite-law pushforward, supported active-prefix coupling, actual joint-event tail and graph-pair union bound | Complete finite probability component |
| Lemma 17 | Constructed charging and actual-cap application to adaptive states; numerical global-cap denominator comparison | Complete finite mathematical component |
| Lemma 18 | Actual maximal endpoint-safe family, common residual paths and stable-gate bound used on actual adaptive states | Complete repaired finite component |
| Lemma 19 | Explicit finite indexed base-path bound, including floor and constant slack | Complete finite component; see correction log for fixed-λ bookkeeping |
| Lemma 20 | Actual balanced median shortcuts, edge/mediator counts and two-edge paths | Complete finite component |
| Lemma 21 | Concrete occurrence charging with multiplicity≤2 | Complete finite component |
| Lemmas22–25 | Actual charge set, both alternatives, constructed canonical fan, exact level-value bridge | Complete finite stable-state components |
| Lemma 26 | Corrected scan, first-crossing graph extraction and maximal-family application | Complete finite stable-state component |
| Lemma 27 | Actual maximal family, proved comparison candidate and exact stable-gate mass comparison | Complete finite stable-state component |
| Theorem 28 | Unit-to-uniform comparison at m ≤ 6n, B ≤ 2W with constant 2 | Constructive runtime |
| Theorem 29 | Endpoint-preserving comparison at m ≤ 4n², B ≤ 3W with constant 6 | Constructive runtime |
| Theorems 30–31 | Exact factor comparisons via dyadic edge-to-vertex and split-vertex constructions, path and cost bridges, and bounded-oracle forms. The original edge solver measures line assembly, row and cut transport, and dyadic gadget assembly. | Complete constructive bit time |
| Theorem 32 | Uniform positive-slack implication from a mass exponent to a vertex-count exponent for c ≥ 0 | Constructive runtime |
| Theorem 33 | [Bounded positive overlap](verification/BOUNDED_OVERLAP_ARC_BLOCKS_20261201.md) keeps the original factor and common horizon with an additional multiplicative factor equal to the maximum number of blocks containing any positive actual arc. [Uniform blocks can share zero-weight arcs](verification/SHARED_ZERO_ARC_BLOCKS_20261201.md) when every positive arc belongs to at most one block and every threshold path lies in a block. `ExactFlowCutGap.vertex_law` and `ExactFlowCutGap.edge_law` give the finite probability laws at the paper's least integer factors on `Fin n` at the original total. The vertex family has a near-linear horizon. `edge_uniform_at_original_arc_count` bounds the edge horizon by the actual arc count up to logarithmic factors. [`edge_uniform_at_original_positive_arc_count`](verification/MEASURED_BUDGET_COVER_20261124.md) improves the count to actual positive-weight arcs, retaining the original weight budget and factor. [The executable rational positive-arc family](verification/MEASURED_ORIGINAL_SPARSITY_20261124.md) uses the computed instance factor and the same original-factor bound on literal tapes. Other near-linear vertex-count bounds hold under the positive-weight floor, the small-mass condition, the outgoing light weight budget, or with bounded or sufficiently large total weight. [The light-tail theorem](verification/LIGHT_TAIL_EDGE_FAMILY_20261130.md) also gives this horizon when the count of light tails times the capped total weight is at most the vertex count. [Zero-distance contraction](verification/ZERO_CLASS_EDGE_FAMILY_20261130.md) preserves distances and uses the positive arc count of the contracted graph at the original factor. The rational executable lifts every bundled cut back to its original arcs. [The distance-margin proof](verification/THRESHOLD_SLACK_EDGE_FAMILY_20261124.md) also applies on dense graphs when all original distance-one demands have distance at least 3/2, or when their margin covers the actual loss from dropping light arcs. [The guarded rational sampler](verification/GUARDED_ORIGINAL_EDGE_FAMILY_20261124.md) tests preservation of the actual original demands, uses a vertex-count horizon when that test passes, and otherwise uses the original positive-arc family. [Arc-by-arc pruning](verification/ARC_PRUNED_EDGE_FAMILY_20261125.md) preserves the same threshold demands and bounds the horizon by the remaining positive arc count at the original factor. [The positive-support factor search](verification/POSITIVE_SUPPORT_EDGE_FACTOR_20261125.md) enumerates inclusion-minimal cuts on positive-weight arcs and uses one price coordinate per such arc. It checks demands in the original graph and returns the same exact integer instance factor. `RationalInstanceEdgeFactor.least_le_original_factor` bounds the computed exact instance factor by `efg(n,W)`. `RationalDerivedEdgeFamily.law_spec` and `draw_law` use that factor on the original rational input. [Budgeted rescaling](verification/BUDGETED_RESCALE_EDGE_FAMILY_20261125.md) reserves length one on saturated arcs and spends the remaining original budget on the retained subunit lengths. The executable guard tests every original threshold demand and reaches the vertex-count horizon if the check passes or the pruning fallback retains at most `n` positive arcs. [Measured binary preparation](verification/MEASURED_BUDGET_RESCALE_EDGE_FAMILY_20261125.md) bounds the rescaling and demand-guard work in the stored input widths and graph size. It gives the same ordered cut family and literal draw as the original-budget sampler. [The exact factor search now bisects an interval](verification/BISECTED_EDGE_FACTOR_20261125.md) bounded by the smaller count of positive-weight nonloop tails and heads. It skips rational feasibility when the empty cut suffices or the endpoint cap determines the answer. The remaining candidate-cut enumeration and rational feasibility steps are exhaustive. [The checked frame and two-endpoint shortcut](verification/CHECKED_RESCALE_WIRE_20261125.md) derive measured input widths from the actual source, reuse the preparation and return the full reference draw. The shortcut also avoids the feasibility tests when at most two actual positive nonloop tails or heads are available. [The executable two-sided oracle and ranked binary sampler](verification/RANKED_EDGE_ORACLE_20261125.md) meet the exact instance priced bound on their respective checked graph classes. For the rankable class, the binary sampler returns one valid cut at the original total weight with marginals at most `2 w(e) efg(n,W)` and consumes no random bits. The packed edge sampler realizes the smaller calibrated headline bound from literal bits. | The unrestricted near-linear uniform edge horizon at the original weight budget with the paper’s multiplicative slack, an efficient general exact-factor oracle, and complete structural bit time remain open. The denominator example below rules out a vertex-only horizon at the exact factor with no slack. [The three-vertex example](verification/EDGE_PREPROCESSING_FACTOR_20261129.md) shows that preprocessing may increase the exact total-weight parameter. |

The [dyadic weight-band proof](verification/DYADIC_ORIGINAL_FACTOR_BANDS_20261201.md) gives the vertex-count uniform horizon and edge marginal at most `16 · efg(n,W) · w(e)` throughout any band `[2ⁱ, 2ⁱ⁺¹]` with `efg(n,2ⁱ⁺²) ≤ 2 · efg(n,2ⁱ)`. For `n ≥ 2`, each finite prefix contains at most `2 ⌊log₂(n−1)⌋` bands that fail this comparison. The construction at the original factor in those bands remains open for unrestricted dense graphs.

The [rational family and tape proof for stable bands](verification/RATIONAL_DYADIC_ORIGINAL_FACTOR_20261201.md) applies that comparison to the existing executable family builder. Lean proves the original demand cuts, vertex-count horizon, marginal bound and exact bounded-rejection probability for the prescribed literal fair tape.

The [rational universal edge-factor computation](verification/UNIVERSAL_RATIONAL_EDGE_FACTOR_20261130.md) returns the exact universal integer factor at rational total weight by exhaustive enumeration. Its correctness covers real input assignments and real prices at that budget.
The [exact small edge factors](verification/EXACT_SMALL_EDGE_FACTORS_20261130.md) give closed formulas through three vertices, a universal path-length bound, and saturation of the factor above total weight `n(n−1)`. The rational evaluator uses these formulas and caps the budget before running the general exhaustive search.
The [active-coordinate evaluator and four-cycle bound](verification/ACTIVE_COORDINATE_EDGE_FACTORS_20261130.md) reduce each enumerated region to its actual arc lengths and selected demand potentials. Adding isolated vertices preserves the lower bound `efg(n,W) ≥ 2` when `n ≥ 4` and `W > 1`.
The [reduced search and weight-dependent horizon](verification/FACTOR_SEARCH_AND_WEIGHT_HORIZON_20261130.md) omit self loops and unreachable pairs in exact enumeration and give a uniform family at the original factor with scale depending on the smaller of the positive arc count and the vertex count times the ceiling of capped weight.

The [degree-ordered search](verification/DEGREE_ORDERED_EDGE_SEARCH_20261130.md) filters the loopless adjacency matrices before enumerating reachable demands. Relabeling preserves the exact all-cost specification.

The [arc-reversal proof](verification/REVERSAL_EDGE_FACTOR_SEARCH_20261201.md) lets the streamed exact search skip one direction when the sums of squared indegrees and outdegrees differ. It maps each reversed threshold demand and returned cut to the original graph at the same weight budget and factor. The search is still exhaustive over the retained cases.
The [depth-first search](verification/DEPTH_FIRST_EDGE_FACTOR_20261130.md) delivers each ordered support to the compiled factor evaluator as soon as it is complete and stops traversing when the attained value reaches the proved ceiling. The exhaustive reference, exact result at rational budgets, and general worst-case complexity retain their stated scope.

The [bounded tight-constraint search](verification/BOUNDED_TIGHT_REGIONAL_SEARCH_20261130.md) streams candidates whose selected tight rows number at most the active coordinate dimension. The selected normals span every tight normal at an extreme minimizer, so the compiled evaluator retains the exact result for real weights and prices.
The same evaluator now [streams the demand subsets](verification/STREAMED_DEMAND_SUBSETS_20261130.md) of each reached graph. The two subset orders have identical membership, and Lean proves that either order gives the same bounded maximum.
The [regional feasibility check](verification/REGIONAL_FEASIBILITY_SEARCH_20261130.md) skips tight-subset search when the original projected constraints are infeasible and reuses the base solution when they are feasible. The exact universal result is unchanged.

The [floored reweighting feasibility test](verification/FLOORED_BUDGET_REWEIGHTING_20261130.md) preserves the original factor and vertex-sized horizon when its projected budget-and-demand constraints admit a solution. The fixed admissible floor still restricts which graphs succeed.
The [search over eligible supports](verification/REAL_FLOORED_REWEIGHTING_20261130.md) decides whether any real reweighting satisfies the same floor, original budget, factor-two length cap, and original threshold demands. It is exhaustive in the worst case.

The [heavy-edge cut criterion](verification/HEAVY_PATH_CUT_20261130.md) proves an integral cut when the allowed loss bounds the number of arcs on every original threshold-demand path that avoids the heavy edges. If sixteen times the original factor is at least `n - 1`, the single-cut uniform family meets the original marginal bound.

The [ordered graph generator](verification/ORDERED_EDGE_GRAPH_GENERATION_20261130.md) constructs loopless supports row by row, requiring the next outdegree to be at least the previous one. The rational evaluator retains the universal exact specification and the Hamiltonian search cutoff.

The [exact boundary cases](verification/RETAINED_READS_AND_EXACT_BOUNDARIES_20261130.md) give the universal edge factor below weight one, at weight one, and for at most two vertices. The compiled entry uses these cases directly.

The [exact four-vertex formula](verification/EXACT_FOUR_EDGE_FACTORS_20261130.md) gives zero below weight one, one at weight one, and two above weight one. The rational evaluator uses this formula before attempting its general search.

The [addressed weighted mask proof](verification/ADDRESSED_WEIGHTED_PROJECTIONS_20261130.md) reads the original selection bits and native labels from addressed storage in both modes, retaining the exact cut, suffix, and reference fees.
The [native reuse proof](verification/WEIGHTED_NATIVE_REUSE_20261130.md) preserves the entire weighted entry result and recorded charge while reusing physically packed fields and repeated closures in the compiled execution.
The [addressed final mask proof](verification/ADDRESSED_FINAL_PROJECTION_WIRES_20261130.md) extends those reads to the final uniform and heavy projections on both original formats, with the same complete result and a polynomial recorded-work bound.
The [compact-framed paired proof](verification/ADDRESSED_FINAL_FRAMED_PAIR_20261130.md) starts those same paired solvers with the verified compact literal parser and retains the exact optional result, unread tape, and polynomial recorded-work guarantee.
The [addressed shortcut row proof](verification/ADDRESSED_SHORTCUT_ROWS_20261130.md) reads complete predecessor rows as addressed words. Both original solvers preserve their full optional results and unread tape, also when using compact framing. The positive-price original edge and vertex cases and parser-only rejection are covered by the native fixtures.
The [addressed cover-frame proof](verification/ADDRESSED_COVER_FRAMES_20261130.md) connects binary frame storage to both paired inputs. It preserves the complete result and unread tape with a polynomial bound on the additional recorded work.
The [compact parser with shortcut rows](verification/COMPACT_PARSER_AND_SHORTCUT_ROWS_20261130.md) reuses the original shortcut-row continuation after compact literal parsing. Both positive original inputs and parser-only rejection have native gates.

The [addressed sample frames and price comparison](verification/ADDRESSED_SAMPLE_FRAMES_AND_SCORE_20261130.md) store the reached samples and read the price fields for both original entries. They preserve the full result, unread tape, and prescribed fair-tape law with polynomial recorded work.

The [Hamiltonian path bound](verification/HAMILTONIAN_EDGE_FACTOR_CAP_20261130.md) proves `efg(n,W) ≤ n−2` for every `n ≥ 4` and nonnegative real budget. The exact rational-budget evaluator can stop its search when a case attains that bound.

The [direct sample-storage proof](verification/DIRECT_ADDRESSED_SAMPLE_STORAGE_20261130.md) writes each reached successful sample before requesting the next. Both original-input entries restore the frames in reverse visit order, preserve the complete result and unread tape, and bound recorded work by a polynomial in source length plus numerical confidence.

The [live addressed sample-storage proof](verification/LIVE_ADDRESSED_SAMPLE_STORAGE_20261130.md) keeps successive writes and reads in one append-only heap. The accumulated payload lengths give enough fuel to restore every saved frame. Both original solvers preserve the complete result and fair-tape law, with polynomial recorded work.

The [shared row and sample heap](verification/SHARED_LIVE_STORAGE_20261130.md) uses a disjoint, reusable interval for the reached rows in that same heap. Both original-input entries preserve the optional result and tape suffix, have polynomial recorded work in source length plus numerical confidence, and preserve the fair-tape law under its parser and tape-budget hypotheses.
The [compiled sample traversal](verification/TAIL_SAMPLE_CONTROL_20261130.md) now separates descent from reverse readback. Lean proves equality of the full storage response, including the returned heap and recorded work.

The [heavy-edge horizon](verification/HEAVY_EDGE_FAMILY_HORIZON_20261130.md) sizes the original-factor family after deleting the arcs permitted in every cut. Reinstating those arcs preserves all original threshold demands and marginals.

The [demand-path horizon](verification/DEMAND_PATH_EDGE_FAMILY_20261130.md) also discards residual arcs outside every simple path for the original threshold demands. The original factor holds with a horizon determined by the retained positive arcs and capped total weight.

The [exact rational edge oracle](DirectedFlowCutGap/RationalExactEdgeOracle.lean) checks each reached candidate against one Boolean closure of its residual graph. Lean proves equality to the per-demand rational checks, preserving feasibility, candidate order and the returned price-optimal cut. When the empty cut is feasible, the executable oracle returns it before enumeration. Lean proves that it is the first minimum even when other cuts have zero price. The reference specifies the exhaustive ordered candidate list. The compiled selector prunes that search and retains the same first minimum. The general exact-factor evaluator still has an exhaustive worst case.

The [demand-path support theorem](DirectedFlowCutGap/WeakDecompositionDemandPathSupport.lean)
uses the original weight budget and universal edge factor, with a uniform
horizon proportional up to a logarithm to the positive arcs retained by a
cover of all original demand paths. It uses the original graph directly
and gives an eight-times-factor marginal bound. The earlier dense-path
horizon first includes eligible heavy arcs and has a separate capped
residual bound. The [rational corridor](DirectedFlowCutGap/RationalDemandPathCorridor.lean)
computes such a cover using one shared reachability closure. It may retain
walk detours. The [dense witness](verification/DemandPathSupportExample.lean)
has just one arc on original demand paths despite an arbitrarily large
separate complete component. The horizon is proportional to the
retained positive count up to the displayed logarithm in that count,
the vertex count and the original weight budget.

The [executable rational corridor family](DirectedFlowCutGap/RationalCorridorEdgeFamily.lean)
computes the exact factor of the corridor restriction and bounds its family
length by the original-budget horizon at the retained positive arc count.
The cuts and bounded fair-tape draw satisfy the original graph's validity,
marginal and unread-suffix guarantees. The restricted exact-factor search
can still be exponential, and the horizon depends on the corridor size.

The [paid corridor family](DirectedFlowCutGap/RationalPaidCorridorEdgeFamily.lean)
first keeps the original demand corridor. When the original size and total
weight certify factor at least one, it includes corridor arcs of weight
at least one eighth in each cut. The residual family uses the retained
positive count of its own corridor. The original budget bounds the
horizon and the original factor bounds every marginal. The bounded
fair-tape draw preserves valid original cuts and exact unread suffixes.

The [directed zero-bypass family](DirectedFlowCutGap/RationalZeroBypassEdgeFamily.lean)
removes a positive arc when a directed zero-weight walk reaches its head
from its tail. This preserves all weighted distances and separation by
positive-only arc deletions. The original and reduced graphs have the
same valid rounding factors and exact least integer instance factor.
The paid residual corridor family on the reduced graph gives valid
original cuts and preserves the bounded fair-tape guarantees. Its horizon is bounded by the formula evaluated at the original total
and universal factor, using the retained positive corridor arc count.
Its marginals obey the original universal factor.
The [direct instance-factor test](DirectedFlowCutGap/RationalDirectInstanceFactor.lean)
returns zero when the empty cut suffices and one when the nonempty
compulsory demand arcs alone separate every threshold demand. The
zero-bypass evaluator invokes this test on the reduced graph and uses
exact finite enumeration when the test declines.

The [checked replacement routes](DirectedFlowCutGap/RationalCheckedReplacementRoutes.lean)
accept a proposed subgraph by computing and retaining shortest routes
for every original arc. Each route must have length at most the original
arc length. Lifting a cut then selects every original arc whose route
meets that cut. Lean verifies original demand separation and the same
per-weight marginal constant by summing the route edge marginals.
The [checked replacement family](DirectedFlowCutGap/RationalCheckedReplacementFamily.lean)
builds the paid residual family on the accepted subgraph and lifts every
cut using the same prepared route table. Its original-budget horizon
uses the positive arc count of the residual corridor. The bounded draw
verifies original cut validity, rejection probability, per-arc marginals,
and the exact unread suffix. The
[greedy selector](DirectedFlowCutGap/RationalGreedyReplacementSubgraph.lean)
constructs an accepted subgraph by testing each actual arc for a route
of no greater length after deletion. Every accepted deletion preserves
all directed distances, including unreachable ordered pairs. The family
on the selected graph always passes the route check, and its horizon uses
the positive residual-corridor arc count. Some dense graphs retain all
arcs, and the selector gives no general sparsity bound.
The [replacement factor proof](DirectedFlowCutGap/RationalCheckedReplacementFactor.lean)
places each original price on the edges of its retained route. The
transformed weighted price is bounded by the original weighted price.
Together with cut restriction in the other direction, this preserves
all valid rounding factors and the exact least integer factor on the
automatically selected graph. The evaluator can still enumerate cuts
and price constraints on that graph.

[Paying for original arcs](DirectedFlowCutGap/PaidOriginalDemandFactor.lean)
gives an exact all-cost residual equivalence at a fixed factor when every
paid arc has full deletion allowance. The residual oracle serves the
original demands. Deleting arcs of weight at least one also preserves the
threshold demand relation, so the executable evaluator can use the residual
threshold oracle for every positive integer factor. The original empty-cut
check determines whether the least factor is zero. The residual evaluator
can still enumerate cuts and price constraints.

The [half-weight conflict evaluator](DirectedFlowCutGap/RationalHalfConflictFactor.lean)
recognizes graphs with uniform half weights and no shortcut for any
two-step walk between distinct endpoints. The exact factor is zero when
there are no two-arc conflicts. Otherwise it is one if the conflict graph
is two-colorable and two if it is not. A degree-price argument forces an
all-cost factor-one cut to choose exactly one arc in every conflict.
The executable recognizes this condition with one Boolean closure on
doubled parity states. The paid-unit entry also applies to eligible
residual graphs after removing unit-or-longer arcs. These accepted
branches use no enumeration of candidate cuts or counterprices. The
unrestricted factor search and a full addressed-machine cost bound
remain open.

The same evaluator now checks weights on the list of actual arcs and
checks possible second arcs row by row. The resulting conflicts are the
same finite set and number at most the product of the actual arc count
and the vertex count. The parity test reads opposite state cells directly
from one encoded closure matrix and stops on the first incompatible pair.
Its polynomial work bound covers the closure, result encoding, and the
reached cell scan under the closed-matrix storage model. Adjacency
construction, host value operations, and unrestricted exact search
remain outside that bound.

The [binary half-weight check](DirectedFlowCutGap/HalfWeightScan.lean)
compares the shifted stored numerator with the stored denominator. It
handles padded and unreduced binary fields and stops on the first
non-half weight. The separate guard charge covers the actual reached
weight reads and bit comparisons after listing actual arcs.

On a uniform half-weight graph with shortcuts, every valid cut still
hits the two-arc walks whose distinct endpoints lack a direct arc. An
odd cycle of those conflicts makes factor one impossible, so the exact
factor is two. The extended evaluator uses this certificate when it
applies. The total entry also tries the half-weight tests after paying
unit-or-longer arcs and otherwise uses the existing exact finite search.

When the demand conflicts admit a coloring, the evaluator can construct
complementary candidate cuts from one parity closure. It certifies factor
one only after both candidates pass exact checks against every original
demand and the original empty cut fails. The colorable condition alone
leaves the full demand check pending. On a path with two shortcuts this
certifies factor one for a demand spanning three arcs. The total entry
retains the exact finite search for unresolved cases.

For the [directed three-cycle](DirectedFlowCutGap/RationalWeightedTriangleFactor.lean)
with every actual weight in `[1/2, 1)`, the exact integer factor is one
when the original total is at least two and two below that boundary.
Below two, unit prices on the three arcs contradict factor one because
all three pairs are mandatory conflicts. At or above two, keeping the
most expensive single arc yields a valid complement cut at the required
price. The executable reads the three rational weights and checks the
interval and exact total. This evaluator is specific to the fixed
three-cycle.

The [factor-tuned edge family](verification/ACTUAL_TUNED_BUDGET_20261203.md) gives a near-linear horizon at the original factor up to a constant for arbitrary real edge weights outside the level-scaled critical windows. The rational sampler uses the same comparison at the actual transformed budget and proves the original-demand, fair-tape, and unread-suffix guarantees on accepted inputs.

The [clipped preprocessing family](verification/CLIPPED_MODIFIED_EDGE_FAMILY_20261130.md) keeps the vertex-near-linear horizon at the original total while using the exact factor at the clipped modified total. Original-factor transfer uses the corresponding weight or factor comparison.

The current scoped gate is [the constructive workflow](../.github/workflows/flow-constructive-rounding.yml).
The adaptive edge-family extension has a [separate exact-commit gate](../.github/workflows/flow-adaptive-family.yml) and a [proof scope record](verification/ADAPTIVE_EDGE_FAMILY_20261119.md).
The charged vertex modes and original-width envelope have a [full-library gate](../.github/workflows/flow-library-verification.yml) and a [proof scope record](verification/CHARGED_VERTEX_20261119.md).
The fixed sampled-cut state update has a [proof scope record](verification/ROUND_STATE_UPDATE_20261119.md). The [physical fair-tape epoch](verification/PHYSICAL_EPOCH_SCAN_20261119.md) draws, scans and refreshes one represented epoch, with explicit instruction and heap bounds. The [physical adaptive controller](verification/PHYSICAL_ADAPTIVE_CONTROLLER_20261119.md) proves stabilization and repeated fair-tape epochs from a represented cache. The [original-graph controller](verification/ORIGINAL_GRAPH_CONTROLLER_20261119.md) builds that cache from adjacency and threshold words and links the resulting literal-tape cut to the established law. The [raw controller](verification/RAW_GRAPH_CONTROLLER_20261119.md) computes the restart ratio and budgets and returns the actual cut under the finite fair-tape law.
The [binary vertex preparation](verification/BINARY_VERTEX_PREPARATION_20261119.md) measures the scalar work on the observed cover rows and proves the literal-tape law, validity, and a source-length envelope for the returned counters. The integer cutoff gate and edge and adaptive transformations have separate cost scopes.
The [binary edge preparation](verification/BINARY_EDGE_PREPARATION_20261119.md) composes the literal input with binary gadget weights, prices and row rounding, and bounds the returned counters. Its exact output and tape agree with the earlier edge solver.
The [binary adaptive family](verification/BINARY_ADAPTIVE_FAMILY_20261119.md) joins exact parameter computation and normalized adaptive prices to the binary edge solver. The calibrated entry has the literal-tape law, original-weight frequency and confidence guarantees, and a polynomial for the returned operation counts.
The [closed shortcut matrix and original ports](verification/CLOSED_PORT_ROUNDING_20261130.md) reuse one all-pairs closure through removed pivots. Both original formats preserve their optional results and literal unread tape.
The [measured port fields and weighted mask pullback](verification/MEASURED_PORT_LAYOUT_20261130.md) read the original adjacency, retain the removal bits and preserve the original core and clone-fiber projections in both solver modes.
The [addressed cost-replica matrix](verification/ADDRESSED_COST_REPLICA_MATRIX_20261130.md) reads the normalized cost replica’s repeated parent coordinates through the physical trie in both paired entries.
The [addressed closed-port survivor proof](verification/ADDRESSED_CLOSED_PORT_SURVIVORS_20261130.md) adds physical reads of the surviving port adjacency in both paired modes while preserving every reference preparation field and the complete original-input results.
The [addressed shortcut closure proof](verification/ADDRESSED_SHORTCUT_CLOSURE_20261130.md) uses physical reads at each removed pivot and the final diagonal pass in both paired solvers. It preserves original-output observations and accounts for the new preparation work.
The [addressed port input proof](verification/ADDRESSED_PORT_INPUT_FIELDS_20261130.md) reads original adjacency, low-core flags, and the closure's pivot flags through the addressed heap, while preserving all original-output observations and bounding the resulting recorded charges.
The [addressed uniform-chain proof](verification/ADDRESSED_UNIFORM_CHAIN_ADJACENCY_20261130.md) uses actual addressed adjacency for each reached chain and preserves both original-input results.
The [immutable matrix proof](verification/IMMUTABLE_ADDRESSED_MATRIX_READS_20261130.md) reuses the same physical snapshot across closed-port and cost-replica reads with ordered values and a bounded recorded charge.
The [addressed heavy rational fields](verification/ADDRESSED_HEAVY_RATIONAL_FIELDS_20261130.md) read unreduced lengths and prices from physical words and use the parser-derived width bound in the paired recorded-work proof.
The [addressed heavy adjacency path](verification/ADDRESSED_HEAVY_ADJACENCY_20261130.md) packs and reads the actual physical matrix in the size mode of both paired original inputs, preserving the same return and polynomial recorded-work bound.
The [measured replica and residual solvers](verification/ADDRESSED_REPLICA_PAIRED_WIRES_20261130.md) charge retained cost-clone and heavy-residual reads in the paired original-input entries while preserving the same cut, unread tape and prescribed finite fair-tape law.
The [paired survivor solvers](verification/ADDRESSED_SURVIVOR_PAIRED_WIRES_20261130.md) share one canonical plan and preserve the exact fair-tape law, suffix and price guarantee after the measured port and mask operations.
The [survivor preparation](verification/MEASURED_SURVIVOR_PREPARATION_20261130.md) charges the induced shortcut matrix and retained binary port records in both original solver modes.
The [final mask pullbacks](verification/FINAL_MASK_PULLBACKS_20261130.md) use measured chain and residual label reads on both original solver formats.
The [replacement-walk family](verification/REPLACEMENT_WALK_EDGE_FAMILY_20261130.md) transfers a sparse directed subgraph family at the original factor times its certified stretch.
The [binary source and terminal reader](verification/BINARY_SOURCE_READBACK_20261119.md) frame the dispatcher input, evaluate its instruction bound on binary words, and pay for validation and conversion of each reached terminal row or witness.
The [paired multicut solvers](verification/PAIRED_MULTICUT_20261119.md) run both modes on the same literal fair source, choose the cheaper cut at the original prices, and prove the Corollary 6 minimum bound with the original confidence.
The [amplifier and controller boundary](verification/BINARY_ROUND_BOUNDARY_20261119.md) charges the exact trial computation, shares the decoded prices, and verifies the hard controller’s packed input words and mask copy. The same checkpoint gives a near-linear exact-weight family when the original weights already satisfy the positive-weight floor.
The [dyadic gadget assembly](verification/BINARY_GADGET_LAYOUT_20261119.md) charges the actual arc collection, retained-label selection, adjacency matrix and price tests while preserving the exact reference layout.
The [line projections and exact-weight family](verification/BINARY_EDGE_PROJECTIONS_20261120.md) verify the charged line matrix and each edge boundary, and give a near-linear exact-weight horizon when the total of the tiny weights is sufficiently small.
The [weight-budget proof](verification/WEAK_DECOMPOSITION_WEIGHT_BUDGET_20261120.md) proves monotonicity in the exact total, gives two more edge horizons at the original factor, and measures the original edge and weak-cut wire matrices.
The [direct binary edge entry](verification/DIRECT_BINARY_EDGE_WIRE_20261120.md) computes the cover plan from the original edge wire and passes it to the same physical rounding and selection. Lean proves identical results and unread tape for every input and both modes.
The [exact marginal law](verification/WEAK_DECOMPOSITION_EXACT_MARGINALS_20261119.md) uses finite convex separation to obtain loss α from the original all-cost factor in both models, with validity on the whole support.
The manifest `verification/component-verification.json` records an earlier
component checkpoint.
Independent reviews record semantic scope and boundary cases. No desired
main bound, optimizer, graph-path correspondence or favorable random outcome
is introduced as a custom axiom.

The current 90-component checkpoint adds exact retained integer control,
concrete integer distances and midpoint cuts, exact joint finite epoch sampling,
and natural-parameter all-regime bounds/cost thresholds. The final adaptive
retained-output law, complete operation/bit bounds, rational transformations
and initial fractional solver are still open algorithmic obligations.

The 100-component checkpoint proves the actual single-pass retained state and
output laws, computed demand-mask/tape bridge and event counts. It also adds
counted residual/encoded candidate implementations with the explicit scope
limits in README.md. Nonterminal execution, stronger retained-edge/factory
costs, fair bits, weighted transformations and the constructive initial solver
remain separate full-paper gates.

The 112-component checkpoint adds concrete retained-edge early-stop flow,
constructed candidate enumerations/dictionaries, the actual nonterminal sampled
execution test, a factor-three rational covering recurrence with a certified
column oracle, and generic adaptive bounded-fair-bit error transfer. Full graph
bit lowering, weighted execution, concrete covering oracle/guesses and total
operation/bit complexity remain explicit unfinished algorithmic obligations.

The 130-component checkpoint adds the actual positive-cost graph-cover oracle
and output encoding, computed clone/shortcut inputs and pullbacks, concrete
integer distance/input charges, and the lazy literal-bit realization of the
actual retained controller. The latter includes ideal-law identity, default
support validity, event-error and all-branch bit-call bounds plus a substantive
nonterminal execution. Full runtime/arithmetic, the remaining reductions,
original-input LP dispatch/guesses and the concrete weak-LDD family remain open.

The 153-component checkpoint adds concrete zero-aware vertex-LP dispatch and
objective guesses, exact raw-rational graph-oracle/state/output refinement,
actual weighted preparation/uniform/heavy inputs and cut pullbacks, and shared
binary primitives plus whole-monad bounded-bit decoding. Component operation
and width bounds do not complete the controller/storage/address simulation.
The executable edge path, full outer composition and generic exact-W transfer
remain open; this checkpoint is not a full-paper release.

The 162-component checkpoint adds actual Boolean-list word/rejection and binary
rational primitives, complete retained controller and sampled-result refinement,
and concrete natural epoch/dyadic-root construction. Their local instruction
and word bounds do not complete the actual binary/storage/address join, the
edge-resource solver, weighted outer algorithm or generic exact-W transfer.
This remains a partial-paper checkpoint.

The subsequently verified 174-component checkpoint adds binary covering recurrence/width/charge components,
explicit sampler/signed-arithmetic/storage components and a retained-count
analytic lemma. These additions do not finish full algorithmic runtime or
Theorem 33's efficient exact-W construction. The exact-commit aggregate gates and combined binary-cover execution test
passed at fc11ede6; the full paper remains unfinished.

The 191-source integration branch adds seventeen unverified working components
for clean compiler feedback. It closes no additional paper statement until
compilation, execution and independent semantic gates are reconciled.

The pending 193-component candidate repairs the earlier integration and adds
literal common-denominator integer masses and binary prefix selection. The
actual approximate-packing trace has a proved pathwise 3-alpha marginal bound
under its stated reached-state oracle contract. It does not supply that oracle,
the adaptive success law, binary mass construction or final exact-W algorithm.
No additional whole-paper result is declared complete by this integration.


The [retained uniform-chain checkpoint](verification/ADDRESSED_CLOSED_CHAIN_20261130.md) applies
closed adjacency, multiplicity and clone-coordinate reads to both original
compact framed graph entries. The full optional result and unread random tape
are unchanged. The new charges enter the same theorem for recorded work. Typed
conversions and the rest of the outer graph reductions still require a complete
addressed bit-time proof.

The [retained addressed evaluator](verification/ADDRESSED_LIVE_CACHE_20261130.md)
keeps the same heap and charge prefixes through compact framing, fractional
cover and hard rounding. The compiler-equivalence proofs preserve the complete
reached state, ordered events, terminal behavior and recorded work. An executable
fixture completes the addressed hard table directly on an empty graph.

The [paired original-wire proof](verification/ADDRESSED_PAIRED_WIRES_20261130.md)
executes both headline rounding modes sequentially from each original source.
It chooses the cheaper actual cut using the original costs. Lean checks the
finite fair-tape output law, the joint price bound, and the polynomial in source
length plus numerical confidence for recorded work.

The [shared plan checkpoint](verification/ADDRESSED_SHARED_PAIRED_WIRES_20261130.md)
keeps one canonical plan per original instance and reuses it across both paired
rounding invocations. The exact finite uniform output law is preserved. Both
original formats use at most the previous paired recorded work on every tape.

The [measured binary plan backend](verification/ADDRESSED_BINARY_PLAN_WIRES_20261130.md)
returns the same canonical plan and original solver output through the measured
binary source parser, fractional recurrence, row decoder, and existing rounded
cut solver. The executable fixtures include nonempty original inputs.

The [sample readback and indexed lookup](verification/ADDRESSED_SAMPLE_LOOKUP_20261130.md) combines two checked pieces. Both paired entries preserve their full output and fair-tape law with explicit reverse-address work. The fixed same-heap sum and lookup program reads and decodes one represented sample with a paid terminal attempt. The [reverse frame sequence](verification/REVERSE_FRAME_SEQUENCE_20261130.md) bounds repeated lookup and heap growth when the already saved frames satisfy the cursor and width premises. The [paired fixed sample restoration](verification/FIXED_SAMPLE_RESTORATION_20261130.md) establishes those premises from the run that actually saved the frames, and uses the fixed lookup from both parsed source entries. The [streamed restoration](verification/STREAMED_SAMPLE_RESTORATION_20261130.md) carries out the complete nonempty reverse lookup sequence in one fixed execution, then decodes the emitted frames and uses the established scoring fold. The [paired price-row program](verification/MACHINE_PAIRED_PRICE_ROWS_20261201.md) computes and compares both reached final rational prices in one machine run, with fixed fuel bounds derived from row counts and field widths. It preserves both complete optional outcomes, the unread tape, and the fair-tape laws.

The [reached-sample price program](verification/MACHINE_SAMPLE_PRICES_20261201.md) computes each reached sample's rational cut price inside both original paired solvers and proves polynomial recorded work through the parsed entries. It preserves the full cut or witness, the literal unread tape, and the fair-tape laws. Comparisons within the repeated minimum and the surrounding solver callbacks still have separate addressed-machine bit-time obligations.

The [original edge sampler and finite-tape proofs](verification/ORIGINAL_EDGE_SAMPLER_ATTEMPTS_20261201.md) select the unit, near-unit, or residual family on the original graph and retain the sampler's reached work when its tape ends. The unit-budget entry also includes measured parsing and family preparation. The general draw fee is bounded in the chosen family length and trial budget.

The [measured near-unit entry](verification/MEASURED_NEAR_UNIT_ORIGINAL_WIRE_20261201.md) reads the original graph bits once, checks the weight guard, and produces the earlier ordered quota family. Lean bounds the combined parser, preparation and bounded draw ledger, including refusal and short tape, and preserves the earlier optional output.

The [bounded default and common-arc quota proofs](verification/ORIGINAL_EDGE_DEFAULT_AND_COMMON_ARCS_20261201.md) ensure a valid original edge cut on every sufficiently long tape after a valid parse. The fair-tape marginal bound absorbs the default into a factor of two and preserves zero marginals. When the common arcs carry at least half a unit of original weight, their normalized quota family has at most twice the vertex count, with no upper bound on the original weight.

The [measured common-arc quota wire](verification/MEASURED_COMMON_ARC_QUOTA_20261201.md) checks the original total and measures each reached singleton threshold test, the masked mass, binary normalization, ordered quota preparation, and the attempted draw. It returns the exact earlier quota order on the guarded branch, including when positive stored fields occur on absent arcs. The raw graph parser requires an empty explicit-demand field. The full optional output agrees on every source and literal tape. With enough fair bits, the rejection probability is the bounded draw's rejection law, and deletion marginals are at most four times the original exact factor times the original arc length. The work bound uses the decoded dimension, source length and numerical trial count.

The [disjoint arc block theorem](verification/DISJOINT_ARC_BLOCK_FAMILIES_20261201.md) gives the original-factor edge family when each original threshold simple path is contained in one of the disjoint blocks. The uniform index uses the original total and factor and a single common horizon. It suffices that each block has at most a chosen number of positive arcs, with the vertex-count horizon when that number is at most the number of vertices. The theorem includes a separate corollary for labels constant along actual arcs, so the bound can depend on the largest weak component's positive arc count.

The [checked compact fractional dispatcher](verification/CHECKED_COMPACT_FRACTIONAL_DISPATCH_20261201.md)
uses verified address relocation and reads the complete terminal plan. The
original vertex and edge entries preserve the full optional result, unread
tape, and fair-tape law. The fractional ledger bounds the canonical
instruction count. Complete addressed-machine bit time remains open.

The [charged exact budget query](verification/MEASURED_EDGE_BUDGET_LOOKUP_20261202.md)
scans the precomputed endpoint records once and returns the exact edge factor
for a nonnegative rational budget. Its comparison ledger is linear in the
number of records and quadratic in a shared bound on the widths of their
numerators and denominators and those of the input. Building the table still
uses exhaustive search.

The [budget table width proof](verification/BUDGET_PROFILE_WIDTHS_20261202.md)
bounds the reduced numerator and denominator of every generated cutover by
`2^b(n)` for an explicit polynomial `b` in the number of vertices. For a
packed canonical table, the recorded comparison cost of an exact rational
query is therefore polynomial in the dimension and the supplied input width.
The construction of the table still uses exhaustive search.

The [tunable rational edge sampler](verification/TUNABLE_RATIONAL_EDGE_WIRE_20261202.md)
implements the critical-window result on original threshold-one encoded graphs.
It uses a positive integer precision and the exact precomputed profile. The
short-family entry is guaranteed to accept outside the critical windows and
below unit weight. Lean proves the original-demand cuts and their fair-tape
marginals at the original factor. A width-dependent ledger covers the two
factor queries in the packed version. The surrounding deterministic bit time
and the short-family guarantee for unrestricted dense graphs inside the
critical windows remain open.

The [direct-demand shortcut](verification/DIRECT_DEMAND_LEAST_CUT_20261203.md)
recognizes precisely the instances with an inclusion-least feasible edge cut.
Its original-input frame contains a minimum cut for every nonnegative price
vector and leaves the entire tape unread. The threshold-weight entry gives a
singleton uniform family at the original exact edge factor on its recognized
class.

The [measured edge shortcut and checked collection](verification/MEASURED_DEMAND_RESERVED_COLLECTION_20261203.md)
preserve the complete optional frames of their respective edge entries.
Both have a polynomial bound on the recorded charge. The packed entry
charges a conservative reservation at a collection boundary and reuses
the typed collector and its checked layout. These results leave full
structural addressed-machine bit time open.

The [direct-demand-first edge solver](verification/DIRECT_DEMAND_FIRST_EDGE_20261203.md)
uses the addressed shortcut when it recognizes a least cut and otherwise
runs the binary-plan solver on the entire original tape. Lean proves
completeness with the existing tape bound and no increase in the probability
of exceeding any price threshold on feasible inputs. The work bound covers
the recorded charge, with a source-length bound on the shortcut branch.

The [fuel-reserved packed edge solver](verification/FUEL_RESERVED_PACKED_EDGE_20261203.md)
reserves the dispatch charge once and executes the same checked state
transitions. It preserves the complete optional edge frame and unread tape.
The reservation covers the prior dispatch ledger at positive thresholds.


A [checked common-period potential](DirectedFlowCutGap/CertifiedConservativePotential.lean)
certifies that every actual arc length equals its nonnegative potential
increment divided by a supplied positive integer period. The checker gives
the exact instance factor zero or one using reachability and supplies a
uniform list of at most `2(n+1)` valid cuts. Every actual arc has marginal
at most twice its original length. If `n ≥ 4` and the original total weight
is greater than one, the same list meets the exact universal factor
`efg(n,W)` at the original weight budget. The construction counts the shifts
between consecutive breakpoints without iterating through the period.

The [denominator lower bound](DirectedFlowCutGap/UniformCutDenominator.lean)
gives, for every vertex count at least three and every positive integer
`q`, a graph at total weight one whose exact-factor uniform lists all have
at least `q` entries. It contains a complete directed subgraph on all but
three vertices. The remaining three form a separate two-arc path of lengths
`1/q` and `1-1/q`. Its required cut forces a positive count on the first arc,
whose exact marginal cap is `1/q`. This lower bound concerns equal-probability
finite lists at the exact factor. Theorem 33 allows multiplicative slack.


The [weighted potential support](DirectedFlowCutGap/WeightedPotentialSupport.lean)
stores the exact shifted distribution in at most `n+1` rows, with positive
integer numerators summing to the period. Event probabilities are the
corresponding row masses divided by the period. The [checked finite-tape
draw](DirectedFlowCutGap/PotentialBandDraw.lean) constructs only the selected
cut, returns the exact unread suffix given sufficient tape, and flags the
use of shift zero after exhausting rejection trials. Its ideal arc marginal
is at most the original weight, and its finite-tape marginal at most twice
that weight. For `n ≥ 4` and original total `W > 1`, the finite-tape bound
meets the exact universal factor at `W`. Supplying a valid potential remains
a hypothesis.

The [typed dispatch with binary counters](DirectedFlowCutGap/UnmeteredDispatchBitCounters.lean)
keeps the binary allowance from the serialized fractional-machine operand.
It agrees with the earlier typed checked dispatch on the complete state,
stop, events and ticks while leaving the named per-phase ledger out of the
execution loop. The separate counter charge covers fuel testing and decrement,
tick increment and the exit decode. Its amortized bound uses 36 units per
allowed advance plus initial and terminal terms. This result covers the
internal dispatch counters. The surrounding original-input control and
structural bit time remain separate obligations.


The [computed potential entry](DirectedFlowCutGap/RationalComputedPotential.lean)
takes the original rational graph without a supplied certificate. It clears
the denominators, uses retained paths from the least vertex of each weak
component, and checks every actual arc exactly. Acceptance is equivalent
to the existence of a real potential whose increments are the actual arc
lengths. For accepted instances it computes the least integer instance
factor, supplies the short family and can draw directly from a finite tape.
The product denominator has bit width bounded by the sum of its input
denominator widths plus one. The separate path-search charge is polynomial
in the vertex count and leaves arithmetic and data access as separate
operations.

The [packed edge entry with binary counters](DirectedFlowCutGap/ReservedPackedEdge.lean)
uses the binary fuel and tick driver in the original-input packed solver.
It preserves the full optional binary frame on every original source and
tape, including the exact unread tape. The packed plan adds the separately
checked counter charge to the existing reservation. This proves the
recorded-charge bound through original framing, with whole structural
bit time as a separate obligation.


The [literal computed-potential wire](DirectedFlowCutGap/ComputedPotentialWire.lean)
accepts the original graph-only bitstring with rational lengths and no
explicit demands. It computes the exact integer instance factor for
conservative lengths and writes a cut frame with the exact unread tape.
The tape allowance is bounded by the square of one plus the cube of the
source length. The fair-tape arc marginal meets the original universal
factor when the lengths are conservative, `n ≥ 4`, and original `W > 1`.

The [typed dispatcher with a termination proof](DirectedFlowCutGap/TotalTypedDispatch.lean)
runs the original packed instruction table without testing or decrementing
a fuel counter in the loop. It preserves the final state, events, elapsed
ticks, optional cut frame and the earlier plan ledger. A checked bound on
the instruction count comes from the original serialized operand.

The [direct-demand-first packed edge solver](DirectedFlowCutGap/DirectDemandFirstPackedEdge.lean)
uses the packed binary-counter fallback on the complete original tape when
the direct-demand test declines. Lean proves the same complete frame,
tape bound and two-scale approximation guarantee under the prior
parse, feasible-comparator and positive-exponent-slack conditions.

The [multiple-potential certificate](DirectedFlowCutGap/MultiplePotentialCertificate.lean)
checks `k` supplied integral potentials with a common positive period `H`.
A reachable threshold pair must have a gap of at least `H` in one of them.
Each arc must pass the chosen marginal allowance on twice the sum of its
positive potential increments divided by `H`. It returns at most
`2(kn+1)` uniform valid cuts without enumerating the period. If the chosen
allowance is at most the original universal factor, the list meets that
factor at the original total weight. An allowance of two also certifies
an ideal factor of one by averaging the unrounded shifts. The exact
integer instance factor is then zero when the empty cut suffices and one
otherwise. The potentials are supplied and efficiency of the general
exact-factor oracle remains open.

The [measured computed-potential entry](DirectedFlowCutGap/MeasuredComputedPotentialWire.lean)
reads the same literal graph and forms the denominator product with
binary multiplication. It scales each stored length by binary long
division, multiplication and decode, and passes the actual scaled matrix
to the potential search. The full optional frame agrees with the previous
entry for every source and tape. A polynomial in source length bounds the
recorded parser and scaling work, including invalid inputs. The
subsequent signed coordinate arithmetic, certification and cut selection
retain their previous algorithms.

The [cached potential search](DirectedFlowCutGap/ComputedPotential.lean)
builds one retained backward path table per target. A binary comparison
scan chooses the same least weak-component origin and extracts the same
original path. The proof preserves every signed coordinate and adds the
reached search and extraction charges to the measured literal wire while
keeping the full optional frame. The search charge uses the retained
path routine’s word-operation model and includes binary minimum selection.
Signed arithmetic and subsequent certificate and sample work remain
separate from this fee.

The [automatic shortest-distance family](DirectedFlowCutGap/DistancePotentialCover.lean)
derives a common-period potential from the clipped shortest distances
from each source of a reachable threshold pair. If there are `k` such
sources, it gives at most `2(kn+1)` uniform valid cuts and deletion
marginals at most `2k` times each original arc weight. A single
reachable threshold source suffices for the exact instance factor one.
Zero such sources gives factor zero. With at most one such source,
`n ≥ 4` and original `W > 1`, the same family has at most `2(n+1)`
cuts and meets the exact original universal factor. The number of
sources can grow with the graph, so the original-factor vertex horizon
for unrestricted input remains open.

The [terminal-only typed dispatcher](DirectedFlowCutGap/TerminalTypedDispatch.lean)
uses the checked collector and the same fixed instructions. Its termination
argument erases the numerical allowance and it carries only the state
needed to determine the final state and stop reason. The original edge
entry still records the established external reservation. The
[heap-sized reader](DirectedFlowCutGap/HeapSizedPlanRead.lean) proves that
every successful plan read fits the live heap extent, using distinct
addresses along every successful list walk. The reached typed plan can
therefore use that extent as its traversal limit. The original edge
variant preserves the complete optional cut frame and the exact unread
tape with a polynomial bound on its recorded fee. Full addressed-machine
bit time still requires a structural bound for the surrounding work.

The [two-sided grouped shortest-distance family](DirectedFlowCutGap/TwoSidedGroupedDistanceCover.lean)
merges sources with the same nonempty reachable threshold target set.
It chooses the orientation with fewer groups and translates all cut
memberships and marginals back to the original arcs. With the chosen
group count `k`, the verified family has at most `2(kn+1)` entries
and deletion marginals at most `2k w(e)`. An arc-by-arc check of the
combined positive increments can certify a smaller allowance. If that
check passes at allowance one in either orientation, the executable
test gives the exact least integer instance factor, zero or one.
With one group, at least four vertices and original total weight above
one, the family has at most `2(n+1)` entries at the original universal
factor. The grouped horizon can grow when both orientations have many
distinct target sets. General exact-factor evaluation and the
unrestricted original-budget near-linear horizon remain open.

The [cached distance table](DirectedFlowCutGap/CachedDistanceTable.lean)
builds one retained bounded-walk table per destination and reads all source
distances from it. Nonnegative arc weights ensure the minimum stored walk
cost equals the minimum simple-path cost. Lean proves pointwise equality to
the witness-producing routine, including absent paths. The grouped family
now uses this cache. The measured table uses binary Euclid, long division
and bit decoding to produce the normalized rational fields directly. Its
recorded preparation work is polynomial in the dimension and bound on input
fraction width. The surrounding grouping, arc checks and uniform-cut
construction have separate runtime obligations.

The [measured grouped edge entry](DirectedFlowCutGap/DistancePotentialCover.lean)
uses the original graph-only parser, a binary common period, and a distance
cache to construct reachable threshold flags and clipped integer coordinates.
Its complete optional ordered family agrees with the earlier grouped entry.
It records polynomial work in source length through the coordinate table.
Grouping and emitting the cut list are outside this recorded preparation fee.

For fixed grouped potentials, the [computed increment allowance](DirectedFlowCutGap/TwoSidedGroupedDistanceCover.lean)
takes the maximum integer ceiling of the summed positive increments divided
by scaled arc length. Zero-length arcs have zero summed increment. The
smaller result from the two orientations bounds the ideal least integer
instance factor for the supplied graph and weights. A separate proof certifies
equality when the exact zero-or-one check succeeds.

The [factor-two price certificate](DirectedFlowCutGap/FactorTwoPriceCertificate.lean)
tries unit prices and each choice of one double-priced actual arc. For a
candidate price vector it checks closure after removing all free edges and
after adding each sole unit-price edge. If those cuts all fail and the
fractional comparator is below two, the least integer instance factor is at
least two. A grouped upper bound of two completes the exact certificate.
The combined search checks factors zero, one and two before invoking the
existing exhaustive positive-support routine. It returns the same exact
instance factor on all inputs.

The [grouped fair-tape draw](DirectedFlowCutGap/GroupedEdgeFairTape.lean)
uses the shorter orientation's ordered family. It preserves the literal
unread suffix with enough tape, returns only valid cuts, and proves the
bounded-rejection failure and marginal laws. The original-factor guarantee
requires that the exact original factor cover twice the chosen group count
or twice a checked allowance for the selected orientation. The fee covers
the draw from the already constructed list.

The [measured grouped family](DirectedFlowCutGap/MeasuredGroupedFamilyWire.lean)
accepts the original graph-only wire and returns the same ordered cut list
as the prior forward grouped entry, with the same refusal for malformed
input. Its polynomial recorded charge covers parsing, cached distances,
signature grouping, clipped minima, shift scheduling, and original-arc cut
scans. The schedule uses a retained coordinate bank and reuses the decoded
period from preparation. It sorts the actual breakpoints, takes adjacent
gaps, and computes floor quotas using binary arithmetic. Its length bound is
`2(kn+1)` for `k` groups. The charge uses fixed costs for retained-cell
access and bounded structural list operations. Tape sampling, output
serialization, and a full addressed-machine bound are separate.

The [measured two-sided sampler](DirectedFlowCutGap/MeasuredOrientedFamilyWire.lean)
uses one cached all-pairs distance table from the literal graph. Reversing the
paths transposes the exact distance entries, and swapping the denominator
positions preserves the common period. The sampler chooses the orientation with
fewer nonempty threshold groups, with a forward tie, and emits the same
ordered cuts as the two-sided reference. On the supplied fair tape it preserves
the full typed draw result, including cut or rejection, embedded draw fee, and
unread suffix. Malformed graph input is a separate refusal. The combined
recorded-work bound is polynomial in the source length and the numeric trial
count. The original-factor marginal guarantee retains the group-count or
checked-allowance hypothesis of the existing fair-tape theorem. Structural
address costs and output serialization remain separate.

The [literal grouped output writer](DirectedFlowCutGap/MeasuredGroupedSerializedWire.lean)
keeps ordered arc lists through the grouped sampler. Once a cut is selected,
it computes binary row-major addresses, writes its arcs into the payload
trie, and reads the original dense mask. The bit frame preserves the exact
selected cut, recorded draw fee, used-bit count, and unread suffix. Separate
frames represent bounded rejection and tape exhaustion, with malformed graph
input refused before writing a frame. Decoding gives the prior optional result
on every source and tape. The recorded-work bound includes mask addressing
and serialization and is polynomial in source length, numeric trial count,
and tape length. The preparation and traversal fees retain their stated
structural model.

The [actual grouped marginal check](DirectedFlowCutGap/ActualGroupedMarginal.lean)
counts all occurrences of each actual arc in the selected ordered family,
including repeated cuts. It computes the least integer allowance for this
uniform list and transfers that bound to the original fair-tape law. The
all-cost upper certificate supports exact factors zero, one, and two when
the corresponding lower bound is verified. A dense graph with a zero-length
arc and unit lengths elsewhere has two emitted cuts and exact factor one;
the summed-increment check declines its allowance-one certificate. The general
entry preserves the previous exact factor through the existing fallback.

The [compact grouped family](DirectedFlowCutGap/CompactGroupedSupport.lean)
reweights the distinct cuts by floored frequency quotas. It keeps at most
twice as many slots as there were distinct cuts and preserves validity.
Every event probability increases by at most a factor of two. The original
factor is therefore preserved when it covers twice the actual allowance.
In particular, at most `n` distinct cuts and actual allowance at most one
give at most `2n` slots at the original factor for `n ≥ 4` and original
`W > 1`. The distinct-support bound is a hypothesis.

The [serialized grouped law](DirectedFlowCutGap/SerializedGroupedOriginalFactor.lean)
proves that decoding the literal bit frame preserves the valid cut and the
original fair-tape marginal law whenever the actual allowance fits the
original factor. The graph and lengths are those decoded from the source,
and the rejection probability is exactly that of bounded bit rejection.

The [recorded grouped allowance check](DirectedFlowCutGap/MeasuredGroupedAllowanceWire.lean)
checks a supplied binary integer against the actual arc frequencies of
the grouped uniform family selected from the literal graph-only source.
It constructs addressed cut masks, scans checked matrix cells, counts
their flags in binary, and compares exact cross products using the original
numerators and denominators. This check requires no additional common
denominator. It accepts exactly when the actual grouped allowance is at
most the supplied integer, and refuses malformed sources. The polynomial
recorded-work bound includes the source reads, distance-family preparation,
and the allowance check under their stated structural cost models. General
exact instance-factor computation remains separate.

The [computed grouped allowance](DirectedFlowCutGap/ComputedGroupedAllowanceWire.lean)
returns the least integer allowance of the selected grouped uniform family
as a literal binary word. One graph-only parse retains the original weight
fields and the prepared distance table. The additional measured scan takes
each present arc's ratio from its exact frequency and original rational
weight, then uses binary long division to round up and binary comparisons to
keep the maximum. Zero-weight actual arcs have zero frequency by the earlier
marginal theorem. The result is exact for this family, with a polynomial
recorded-work bound and malformed graph refusal. Optimizing over all cut
families to find the general exact instance factor remains separate.

The [checked compact sampler](DirectedFlowCutGap/CheckedCompactFairTapeWire.lean)
checks the compressed family's actual arc frequencies against the supplied
integer allowance. A successful graph-only input and passing allowance
give a valid original cut and exact unread suffix on a successful draw.
The literal frame decodes to the same result. The finite fair-tape law gives
the exact bounded-rejection probability and original-factor marginals
when the supplied allowance fits the original factor. The optional linear
branch checks the distinct-support count before drawing and uses at most
`2n` uniform slots. It can decline when either check fails. The
[distinct-support counter](DirectedFlowCutGap/MeasuredDistinctCutSupport.lean)
counts canonical addressed mask signatures with recorded bounds. A full
runtime bound for the remaining compact construction stays separate.

The [measured compaction and marginal check](DirectedFlowCutGap/MeasuredCheckedCompaction.lean)
starts from the retained cut rows and original rational weights. It reads
canonical addressed mask signatures, deduplicates them, counts their
multiplicities in binary, computes their floor quotas by long division
and reconstructs the compact cut rows. The resulting multiset is exactly
the reference compact family, with the measured signature order. Every
accepted original grouped list retains cut validity and the supplied
arc marginal bound. Polynomial recorded work includes the measured
compaction, row reconstruction and actual marginal test. The literal
source, draw and frame composition and full structural machine bit time
remain separate from this typed bound.

The [composed measured compact entry](DirectedFlowCutGap/MeasuredCompactOriginalWire.lean)
runs from literal graph and allowance bits through one graph preparation,
measured compact rows and marginal checks, the bounded binary draw, and the
addressed frame writer. A successful decoded cut separates the original
threshold demands. For the complete fair-trial tape, the decoded law has
the exact bounded-rejection probability and original-factor marginals
when the supplied allowance fits the original factor and the checks pass.
The proof bounds recorded work on every literal graph bitstring and tape.
The [measured linear branch](DirectedFlowCutGap/MeasuredCompactLinearWire.lean)
also charges the distinct-support guard and certifies at most `2n` slots
when it returns a frame. It declines when support exceeds `n`.
Unrestricted dense support and full addressed-machine bit time remain open.

The [priced-cut oracle interface](verification/PRICED_CUT_ORACLE_FAMILY_20261211.md)
checks Theorem 33’s repeated-pricing construction for caller-supplied cut
choices. The oracle must cut the original demands, avoid the designated light
arcs, and meet the stated raised-weight price inequality. Under the light-mass
and original-factor hypotheses, all tied choices satisfy the same original
arc marginal upper bounds. The stored implementation preserves the ordered cut history
and charges the oracle calls separately using a supplied reached-price fee.

The [binary grid-index sampler](DirectedFlowCutGap/MeasuredChargedCompactWire.lean)
charges binary division and coordinate decoding for canonical mask reads,
compact row reconstruction, and the linear branch's distinct-support check.
Both entries give exactly the preceding optional serialized frame for every
input and tape, including embedded draw work and the unread suffix. Separate
bounds account for the increased recorded work of each entry. The linear
branch still requires at most `n` distinct masks before it produces a frame.
The original-factor law still uses a checked family, a supplied allowance
within the original factor, and the complete fair-trial tape. The marginal
check's existing grid traversal and host list and array operations remain
outside the new binary index charge.

The [tape-length bound for measured compact sampling](DirectedFlowCutGap/MeasuredChargedCompactWire.lean)
includes the binary grid traversal of the marginal check. Both entries
return the same optional serialized frame for every input and tape.
The recorded-work bounds depend on source and allowance lengths, trial
counter bit width, and the supplied tape length. Successful words have
positive width, so a reached rejection consumes at least one bit before
the next attempt. The bound therefore also covers short depleted tapes
with a very large requested trial count. The c70 pointwise transfer
preserves cut validity and the conditional original-factor laws.
Host structural operations, efficient general exact-factor computation,
and the unrestricted original-budget near-linear horizon remain open.

The [physical cut-mask reads](DirectedFlowCutGap/PhysicalCanonicalMask.lean)
build a sparse flag trie from retained arcs and pack it as an addressed
heap. The literal read program queries flat binary addresses, producing
the same canonical signature and per-arc hit counts. The
[physical compact wire](DirectedFlowCutGap/MeasuredChargedCompactWire.lean)
uses this storage for support screening, compaction and the marginal
check. Both entries preserve the entire previous optional frame for
every input and tape. Their recorded work still admits bounds in source
and allowance length, trial bit width, and tape length. The graph and
rational-weight table reads, the selected-row lookup, and remaining host
structural operations are separate from the physical mask proof.

The [addressed payload selector](DirectedFlowCutGap/PhysicalCutSelection.lean)
uses the same sampled bounded index and stores the cut frame prefixes as
literal words. The addressed read returns the selected word, including
an empty stored payload when present. The frame writer prepends the
original draw metadata and appends the unread tape. Both compact wire variants
preserve every previous optional frame bit across selection, rejection,
depletion and malformed or ineligible input. Work is bounded in source
length, allowance length, trial bit width and supplied tape length.
Graph and weight preparation and the remaining host structural
operations still require their own addressed-machine bounds.

The [original graph field store](DirectedFlowCutGap/PhysicalAllowanceFields.lean)
packs the adjacency flags and the supplied numerator and denominator words
once for the marginal test. Its addressed reads recover the original raw
records, including unreduced fields. Both literal compact routes can use
these reads and the physical mask and selected payload stores together.
The complete frames are unchanged, and the recorded-work bounds still
depend on source and allowance length, trial bit width and tape length.
Building the graph tables, the preceding distance and grouping computation,
and the remaining host structural operations require separate bounds.

The [sequential addressed vector packer](DirectedFlowCutGap/AddressedVectorSetup.lean)
consumes the vector's words in order and advances a little-endian binary
cursor. Lean's compiler equality preserves the exact ordered heap, extent,
source tape, and recorded charge for every input. The existing slot
allowance covers binary carry propagation and the cursor width scan.
Native checks cover carries across binary width boundaries, padded base
addresses, stored empty words, a wide word, and an empty bank. Vector-to-list
conversion and the other host layout operations retain separate machine
obligations.

The [retained flat graph sampler](DirectedFlowCutGap/MeasuredChargedCompactWire.lean)
keeps the validated row-major rational words through distance and family
preparation. The typed distance matrix is built by consuming successive
rows. The marginal checker packs the original flat words directly and
reads the same flags and fractions from addressed storage. Both literal
entries preserve every previous optional frame bit and spend at most the
previous recorded work. The same recorded envelopes and conditional laws
apply. Structural graph setup, distance walks, grouping, and host storage
layout still require complete addressed-machine bounds.

The [addressed shortest-walk reads](DirectedFlowCutGap/StoredGraphWalk.lean)
use one represented graph store across the targets of the distance table.
Each reached arc query charges its binary address, original adjacency
flag, and original rational fields for actual edges. The recurrence keeps
the same ordered candidates, tie-breaking, literal fraction words, and
threshold coordinates. Both [literal compact entries](DirectedFlowCutGap/MeasuredChargedCompactWire.lean)
preserve the entire previous optional serialized frame with a separate
recorded-work allowance in the graph source length. The marginal stage
still prepares its own graph store. Host list and array layout and complete
general addressed-machine bit time remain separate obligations.

The [shared graph store sampler](DirectedFlowCutGap/MeasuredChargedCompactWire.lean)
keeps the graph field bank installed for distance walks and uses it again
for the reached marginal check. Its retained record identifies the same
represented original flags and raw rational fields. Both compact entries
preserve every optional serialized bit and spend at most the previous
recorded work. This reuse covers graph fields. Threshold grouping and
other host structural operations retain separate machine-time obligations.

The [retained threshold-group sampler](DirectedFlowCutGap/MeasuredChargedCompactWire.lean)
keeps the threshold groups chosen during the orientation comparison for
cut preparation. The same ordered cuts and both optional output frames
are preserved, with no increase in recorded work. Period preparation
also reads the original row-major denominator words in sequence, yielding
exactly the same binary product and charge. The tests include a dense
case that selects the reversed orientation. Other host grouping and
layout operations still require full addressed-machine bounds.

The [stored-coordinate sampler](DirectedFlowCutGap/MeasuredChargedCompactWire.lean)
packs the retained threshold flags and clipped coordinates into an
addressed word bank. Orientation looks up the reached packed word and uses
its leading flag without decoding the coordinate. Each clipped-minimum
step decodes its reached coordinate. The existing ordered
families and entire optional output frames remain exact. The original
conditional validity and fair-tape claims apply by frame equality on each
tape. Recorded work charges the addressed table preparation and each
reached read, with an additional source-length bound. Host structural
operations and the general addressed-machine time claim retain separate
obligations.

The [native addressed-walk loops](DirectedFlowCutGap/StoredWalkRead.lean)
scan retained candidates, build each pass, and perform the rounds in tail
position. The native run reverses the vertex order once and reverses the
previous candidate list once per nonempty pass. Lean proves that sharing
these lists preserves the ordered paths, tie choices and recorded work.
The traversal bound includes the fuel, vertex and retained-candidate
lists. Native checks cover a tied ordered diamond, target-only passes,
50,000 rounds, and a pass retaining 50,000 rows. The visit bound covers
list traversal. Complete structural bit time, including host allocation
and layout, remains open.

The [addressed compact sampler contract](DirectedFlowCutGap/StoredCompactSamplerContract.lean)
states the decoded results for both stored-coordinate entries. A valid
parse and a returned cut certify the original demand cut. Every
decoded draw records the exact unread suffix, including early success
on a shorter tape and a decoded draw with no cut after bounded
rejection. A checked family and enough literal bits guarantee a decoded draw. The
fair-tape marginal bound assumes an allowance at most the original
factor. The linear branch also checks distinct support at most the
vertex count and bounds its accepted family by twice that count. The
unrestricted short-family and general runtime obligations remain open.

The [equal-outdegree relabeling screen](DirectedFlowCutGap/EdgeFactorTieOrder.lean)
prunes the exact rational universal edge-factor search. It discards a
labeling when swapping two equal-outdegree vertices gives a smaller
adjacency code. A minimum code among the degree-ordered relabelings
passes the screen, and relabeling transfers the original-weight
rounding bound. The surviving search therefore computes the same
universal factor for every rational budget. The four-vertex fixture
reduces the previously eligible support count from 564 to 151. The
remaining general exact factor search is exhaustive.

The [bounded integer price certificate](DirectedFlowCutGap/FactorTwoPriceCertificate.lean)
checks a proposed positive instance factor against a supplied price
vector and cut price cap. Each candidate adds only positive-price
actual arcs to the free cut, with the original demands computed once.
The number of candidate closure queries is bounded by a binomial sum,
and that bound is polynomial in the vertex count for a fixed cap.
Lean proves exact equality to the least instance factor when the
fractional comparison, closure checks and grouped upper allowance
all pass. It checks a bounded total cut price for supplied integer
prices. The executable traversal uses the finite candidate set directly.
The general exact-factor search remains exhaustive.

The [deferred cut-prefix entries](DirectedFlowCutGap/MeasuredChargedCompactWire.lean)
run the bounded index sampler before encoding cut prefixes. On a selected
index the same addressed payload lookup returns the identical frame and
selection fee. Bounded rejection and depleted tape skip preparing the
prefix table. Both compact entries preserve every optional output bit
and spend at most the earlier recorded work on every literal input and
tape. The directed triangle checks save 6,058 recorded units in each
entry on rejection or depletion, with exactly the previous accepted
frames and fees. The paired contracts apply by pointwise frame equality.

The [actual transformed budget entry](DirectedFlowCutGap/RationalTunableEdgeWire.lean)
checks the factor at the sum of the retained weights after scaling.
It retains every input accepted by the earlier worst-case budget guard
when the supplied profile is exact. A transformed total below one
skips the profile and gives a one-cut family containing the empty cut,
which meets all original threshold demands. For transformed totals of
at least one and original totals of at least one, the exact-profile
comparison retains the original-factor bound and the same vertex-count
horizon at a fixed precision. The original-frame code proves cut
validity, bounded fair-tape failure and marginals, and the exact unread
suffix with enough bits. General profile preprocessing and the
unrestricted near-linear family remain open.

The [demand-path light-arc bound](DirectedFlowCutGap/WeakDecompositionDemandLightCount.lean)
uses the original weight budget and exact factor. Let `W` be the original
total edge weight, `α = efg n W`, and `C` the total after clipping each
arc weight at one. For positive `α`, take the light cutoff
`d = 1 / (4 α k)`, where `n ≤ k`. If every simple path for an original
threshold demand contains at most `j ≤ k` arcs with positive clipped
weight at most `d`, and `j C ≤ k`, the uniform family has horizon at
most `smallMassHorizon n k W α` and marginal at most `16 α w(e)`.
At factor zero a one-cut empty family suffices. The path-count
hypothesis can be certified by vertex ranks. Every arc must preserve
or increase rank, every positive light arc must increase rank, and
the rank difference at each demanded pair must be at most `j`.
The theorem gives a conditional finite family. The unrestricted dense
case and certificate generation are separate obligations.

The [layered light-arc checker](DirectedFlowCutGap/WeakDecompositionDemandLightLayers.lean)
can also certify graphs with a directed cycle containing a positive light arc.
For each source it computes a row of integer labels at each of the first
`n` walk lengths. Every marked arc adds one to its predecessor label.
Each original demanded endpoint must have label at most `j` at every
checked length. Telescoping along each simple path proves the required
path-count bound. The checker passes one row at a time to its successor.

The [rational entry](DirectedFlowCutGap/RationalDemandLightLayerGuard.lean)
computes original threshold demands, clipped total weight and light bits
from the original input and a supplied factor. Acceptance certifies the
original-budget short-family theorem when the supplied factor is exact.
The [cyclic fixture](verification/LightLayerGuardSmoke.lean) exercises
both acceptance and rejection and proves the finite family for a directed
three-cycle with arc weights `1/64, 1, 1`. This entry checks a sufficient
condition for a short family. The constructor below uses the checked
condition to generate cuts on accepted rational inputs. Efficient general
exact-factor computation, unrestricted dense applicability and
addressed-machine bit time remain open.

The [checked rational cut constructor](DirectedFlowCutGap/RationalDemandLightFamily.lean)
builds a nonempty cut list whenever the light-count test accepts. It uses
clipped weights when their light mass is small. Otherwise the removed weight
pays for the rescaling within the original total, and the verified path-count
bound preserves every original demand. The output horizon and marginals use
the original budget and factor. A separate entry computes that factor with the
existing exact evaluator, which uses boundary formulas and finite enumeration
in the general case. The [executable fixture](verification/LightFamilySmoke.lean)
checks both weight branches, agreement of computed and supplied factors,
the zero-factor empty cut, and rejection for an insufficient light count.
The unrestricted dense short-family theorem and the full machine-time bound
remain open.

The [weighted certificate](DirectedFlowCutGap/RationalWeightedLightBudget.lean)
checks the sum of removed lengths on every demanded simple path by bounding
walks at each length below the vertex count. The allowed loss is the fraction
of the original total saved by clipping and removing light arcs, capped at
one quarter. Acceptance then proves that rescaling fits the original budget.
The [constructor](DirectedFlowCutGap/RationalDemandLightFamily.lean) produces
a valid nonempty list at the original horizon and marginal bound for an
accepted input with a supplied positive exact factor.
The [four-vertex fixture](verification/WeightedLightBudgetSmoke.lean) has
large light mass, rejects every count parameter at scale four, and returns
73 valid cuts under the weighted check at the same scale. Walks that repeat
vertices may make the weighted test stricter than the simple-path condition.

The [direct distance check](DirectedFlowCutGap/RationalDemandLightFamily.lean)
compares the threshold demands of the adjusted and original inputs in the
large-light-mass case. The adjusted input keeps the same original budget
and marginal bounds. Lean proves that each successful weighted test also
permits the direct construction. A [large-light-mass fixture](verification/DirectLightBudgetSmoke.lean)
declines the weighted test and returns 73 cuts under the direct check, each
valid for the original demands. The executable takes a positive exact
original factor, and acceptance still depends on the graph and horizon.

The [automatic capped rescaling constructor](DirectedFlowCutGap/RationalDemandLightFamily.lean)
zeros the same positive light arcs and uses the smallest capped retained
distance over all original threshold demands as the divisor. Unreachable
pairs contribute one. For divisors between one half and one, Lean proves that
the automatic entry succeeds exactly when some divisor with this fixed
cutoff preserves all original demands and fits the original total. Larger
admissible divisors only reduce the transformed total. The implementation
checks the budget at the computed divisor and skips a second threshold
distance check. With the supplied positive exact original factor, every
returned cut meets the original demands, and the list satisfies the
original horizon and marginal bound.
The [native fixtures](verification/AutomaticLightRescaleSmoke.lean) check
a case that needs the actual capped total and a shared-light-arc case in
which the best admissible rescaling exceeds the original budget. The
optimality is within common capped rescalings at the given cutoff. It
does not imply the unrestricted near-linear family or an addressed-machine
bit-time guarantee.

The [cached exact distance rows](DirectedFlowCutGap/RationalClippedThresholdDistance.lean)
compute one binary relaxation row per target when preparing the original
threshold demands and one per target for the retained distances. A lookup
reads the walk cost without reconstructing a simple path. Lean proves that
every capped distance and the entire ordered demand list match the earlier
queries. The automatic constructor therefore chooses the same divisor and
returns the same result for every input. Executable checks include a
subunit distance, a diagonal zero and the capped value one for an unreachable
pair. The constructor still computes its adjusted demands when building an
accepted family. The reuse result concerns divisor preparation.

The capped-distance entry uses the existing verified binary distance table.
The common-divisor entry adds its two recorded binary preparation charges.
With bounds on the original and retained stored widths, Lean proves a
polynomial bound on their sum using the existing column work theorem.
The executable keeps the earlier divisor and cut output. The new fixture
records 104,206 units for the two preparations, including the binary
comparisons inside relaxation and table lookup. The charge excludes
retained-weight encoding, later rational normalization and comparisons, and
cut construction.

The [retained width bound](DirectedFlowCutGap/RationalDemandLightFamily.lean)
removes the separate retained-width hypothesis on that preparation cost.
With original stored width bounded by B, every re-encoded retained fraction
has width at most B+1. Reducing an original fraction cannot increase either
field, and clipping or zeroing introduces only the constants one and zero.
This gives a polynomial bound for the two recorded table preparations in
the original input width and vertex count. It has the same work scope as
the two-table bound above.

The [binary divisor entry](DirectedFlowCutGap/RationalDemandLightFamily.lean)
tests threshold pairs and chooses the minimum retained distance using
binary fraction comparisons. It normalizes the chosen word once. Lean
proves that the divisor and complete optional cut result match the earlier
entry. The recorded-work bound includes both distance table preparations,
the threshold and minimum scans with their binary comparisons, and the
final decode. The four-vertex executable fixture records 112,531 units for
this scope and preserves all earlier observations. Retained-weight table
encoding, the final rescaling and budget comparison, cut construction, and
structural addressed-machine costs remain outside this ledger.

For a supplied binary word equal to the light cutoff, the
[charged retained-table entry](DirectedFlowCutGap/RationalDemandLightFamily.lean)
uses binary comparisons for clipping and removal, then normalizes and
re-encodes the kept word. Lean proves cell-by-cell equality with the
original retained table. The composed divisor entry adds that recorded
work to the previous binary table and scan bound and returns the same
divisor. The width premise covers the original words and the supplied
cutoff word. The sample observes 124,827 units, including the retained
table. Constructing the cutoff word, the final rescaling and budget test,
the cut-family builder and full structural addressed-machine work remain
outside this ledger.

The [computed cutoff entry](DirectedFlowCutGap/RationalDemandLightFamily.lean)
constructs and encodes the exact rational cutoff from the supplied scale
parameter and factor, including the zero-factor inversion convention.
Its work bound uses their binary sizes. Combining that charge with the
retained-table and divisor charges preserves the exact divisor and adds a
bound starting with the original stored input words. The fixture checks
both positive and zero cutoff values and reports 126,779 recorded units.
The final rescaling and budget test, cut construction and full structural
addressed-machine work remain outside the ledger. The exact factor is a
supplied integer.

The [binary rescaling and budget entry](DirectedFlowCutGap/RationalDemandLightFamily.lean)
adds measured capped division, normalization and re-encoding of the
retained weights. The adjusted table equals the existing rational table,
and its stored cell widths are at most twice the common input width plus
two. A measured comparison of the original and adjusted arc masses is
equivalent to the exact original-budget inequality. The combined bound
charges cutoff construction, retention, rescaling and the budget test.
The fixture observes 69,281 units on acceptance and 61,616 on refusal.
This entry takes the exact integer factor and its binary divisor as
inputs. It leaves cut output and structural addressed-machine work to
subsequent stages.

The [packed automatic preparation](DirectedFlowCutGap/RationalDemandLightFamily.lean)
shares the retained weight table between divisor selection and rescaling.
The two distance tables and original-demand scan select the exact maximal
divisor in binary form. Lean proves agreement with the earlier exact
divisor, exact adjusted table and budget inequality. The recorded bound
also covers the table preparations and both binary scans. Native fixtures
check both acceptance and refusal, including the adjusted fraction fields,
and record 176,751 and 86,724 units respectively. The supplied integer
factor, admissible-range test, cut construction and addressed-machine
structural operations are separate.

The [packed automatic cut entry](DirectedFlowCutGap/RationalDemandLightFamily.lean)
tests the binary divisor against one half and one, then uses the existing
cut builder when the static conditions and budget check hold. Its complete
optional cut list agrees with the earlier automatic entry on every input.
With the exact original factor, successful lists satisfy the original
demand, horizon and marginal theorems. The recorded bound adds both
binary comparisons to the preparation cost. The native fixtures preserve
all prior observations, emit 73 original-valid cuts on acceptance, and
check both budget refusal and a factor-zero early exit. The cost inside
the cut builder and addressed-machine structural operations remain separate.

The [counted cut builder](DirectedFlowCutGap/CountedLightFamilyBuilder.lean)
runs the exact corridor selector at each reached price vector. It
returns the same complete rational history as the existing builder.
Its bounds count tree visits, closure checks, and lower-bound calls.
The visit cap is exponential in the corridor's candidate count. The
price fields have a width bound in the number of rounds and the width
of the update multiplier. The packed entry preserves the complete
optional output and preparation fee, adding these counters only on
successful preparation. The fixture matches all 73 cuts and records
511 visits, 657 closure checks and 146 lower-bound calls, with zero
search work recorded on both refusals. Arithmetic inside each call,
corridor preparation, and addressed-machine structural time have
separate obligations.

The [stored price constructor](DirectedFlowCutGap/RationalDemandLightFamily.lean)
uses the same packed guard and preparation fee as the preceding entry.
On acceptance it constructs the binary cutoff, rate and step, raises the
stored adjusted weights, and keeps each updated price row as binary
fractions. Lean proves equality of the complete optional cut result and
preparation fee. The [corridor refinement](DirectedFlowCutGap/BinaryLightCorridorHistory.lean)
also preserves every terminal rational price. The separate price ledger
bounds parameter encoding, raised weight preparation, multiplier
preparation and updates using the input word widths and counted horizon.
The executable fixture preserves the earlier accepted cuts and checks
zero additional price work for both refusals. Search internals, oracle
price interpretation and structural addressed-machine bit time remain
outside this ledger.

The guarded stored-price search in
[RationalDemandLightFamily](DirectedFlowCutGap/RationalDemandLightFamily.lean)
also evaluates reached candidate sums, first-demand two-hop lower bounds and
price comparisons on stored binary fractions. Its history theorem preserves
the optional ordered cuts, earlier preparation fee and stored price-update fee.
[StoredCorridorTree](DirectedFlowCutGap/StoredCorridorTree.lean) proves that each
search returns the same cut and call counts as the original exact search, with
a width-dependent arithmetic charge per visited node.
[StoredPriceOracleHistory](DirectedFlowCutGap/StoredPriceOracleHistory.lean)
bounds accumulated price work by the total node visits and the maximum stored
price width. Both refusal branches have zero search activity. Feasibility
closure, corridor construction, horizon computation and addressed-machine
costs remain separate obligations.

The [prepared literal draw](DirectedFlowCutGap/StoredPreparedCutDraw.lean)
parses the original graph and takes a supplied factor. When the guard accepts,
the [prepared constructor](DirectedFlowCutGap/RationalDemandLightFamily.lean)
preserves the whole ordered cut list and earlier ledgers. It computes the
ordered threshold demands, candidate corridor in search order and binary
horizon once. Each reached feasibility call uses the existing addressed
residual and Boolean closure with a separate cumulative bound. Both guard
refusals have zero search and setup charges.

For an accepted input with the exact original-budget factor, Lean gives
original cut validity, the guarded horizon, the factor-16 marginal bound,
bounded rejection and the exact unread tape suffix when enough bits are
supplied. The parser and successful draw have their own bounds. The setup
ledger includes the measured demand calculation, addressed corridor scan
and reversal, and binary horizon arithmetic. The forbidden and direct arc
sets, host membership and copies, general exact-factor evaluation and a
complete addressed-machine bound remain separate.

The [mask-backed corridor search](DirectedFlowCutGap/StoredCorridorMaskedSearch.lean)
preserves the original candidate order, earliest minimum, optional cut and
call counts. The [mask-backed price history](DirectedFlowCutGap/StoredCorridorMaskedHistory.lean)
uses binary flags for selected and required arcs in each round and preserves
the ordered cuts and all terminal rational prices. The separate ledgers bound
recorded setup, price update, search price work, closure work and mask work.
The visit cap still grows exponentially with the candidate count.

The [mask-backed literal draw](DirectedFlowCutGap/StoredCorridorMaskedDraw.lean)
preserves the prior guarded result and tape consumption. With an accepted input
and the exact original factor, the same original cut validity, bounded
rejection and factor-16 marginal bound apply. The fixture checks both guard
refusals, malformed input, and all 73 accepted cuts in order. The forbidden-set
scan and final conversion to finite edge sets still use host operations.
The ledgers do not bound host indexing, allocation and copies or provide
an efficient general exact-factor computation.

The [flagged literal draw](DirectedFlowCutGap/StoredCorridorFlaggedWire.lean)
builds and reads the forbidden-arc flags using binary cutoff comparisons and
shares the stored price rounds with the earlier masked entry. It selects a mask
before converting that single mask to a finite cut. Lean proves the complete
draw, parser fee and unread tape agree with the earlier source entry after
projecting out the earlier cut list. The original cut and marginal guarantees
retain their acceptance and exact original-factor hypotheses.

The guarded ledger bounds the measured preparation, updates and reached
price, closure and mask costs from the original stored-field widths. Both
guard refusals skip those stages, and a depleted tape retains the preparation
and search fees already incurred. The final finite-set conversion, complete
addressed-machine bit time, and efficient general exact-factor evaluation
remain separate.

The [literal bit-output sampler](DirectedFlowCutGap/StoredCorridorBitOutputWire.lean)
writes only the selected mask through an addressed table, with one bit per
ordered pair. Decoding the returned bits gives the earlier guarded cut and
preserves the exact draw fee and unread input tape. Rejection spends no
output work, and a depleted tape returns no draw. The parser and addressed
output each have a bound on their recorded work. With guard acceptance and
the exact original factor, the decoded fair-tape output has the previous
rejection law and factor-16 marginal bound. The full host simulation and
efficient general factor evaluation remain open.

The [measured bit-output entry](DirectedFlowCutGap/StoredCorridorBitOutputWire.lean)
also returns the sampling work reached on a depleted tape. Its typed
preparation ledger agrees with the flagged draw. The sampling bound uses
the family length, the bit length of the trial count and the supplied tape
length. The supplied-factor entry retains its existing guard hypotheses.

The [computed-factor bit-output entry](DirectedFlowCutGap/ComputedCorridorBitOutput.lean)
evaluates the exact original universal factor after parsing. If the guard
returns no family, it uses the verified original-weight family. Tape
depletion preserves the chosen branch. Lean proves decoded cut validity,
the original-factor marginal and bounded-rejection laws, and the exact
unread suffix on a sufficiently long tape. The recorded bounds cover
parsing, reached sampling and output writing. General factor search,
fallback family construction and conversion of its cuts to masks have
separate costs. The accepted family keeps its guarded horizon.

The optimized computed-factor draw avoids a universal factor query when the
static dimension guard already refuses. Its fallback encodes only the selected
cut. Lean proves the earlier full draw, recorded fees and unread suffix agree.

The [certified bit-output entry](DirectedFlowCutGap/CertifiedCorridorBitOutput.lean)
tries a stored-mask family at a proved lower bound on the original universal
factor. It checks the supplied slot cap, original demand closures and exact
arc marginals before using that family. The measured certificate compares
stored binary weights and counts masks through modeled indexed reads. The
bounded recorded certificate charge is retained on tape depletion. A failed
certificate uses the original-weight fallback and encodes only its selected
cut. Lean proves original cut validity, the exact finite rejection law and
factor-16 marginals for either branch, and the unread suffix when the tape
suffices. The certificate itself skips universal factor evaluation. Fallback
construction, original demand construction and complete addressed-machine
bit time remain separate. A certificate may decline the requested slot cap.

The [deterministic paid-mask entry](DirectedFlowCutGap/CertifiedPaidCorridorWire.lean)
can bypass demand and marginal checks when the original total is below one or
when the path-length bound fits eight times the certified lower factor. The
second condition holds for every graph on at most 17 vertices with original
total above one. The general paid-mask certificate also accepts when every
reachable residual pair has a sufficiently short path.

The literal shortcut derives stored weight widths from the decoded source.
Its work bound covers the recorded parser, binary mass and factor comparisons,
paid-mask scan, indexed mask layout and output writer. The returned singleton
is a valid original cut with the factor-16 marginal allowance and leaves the
entire tape unread. The concrete dense witness certifies the cut in Lean.
The executable check writes all 16 bits and records 13,975 preparation units,
including 10,234 for binary classification. The fallback certificate and the
complete structural machine-time theorem have separate obligations.

### Certified small-dimension families and the literal shortcut bound

`CertifiedVertexHorizonEdgeFamily.cuts` spends the whole factor-sixteen
marginal allowance on a singleton when the certified factor bounds the simple
path length. Its fallback preserves the original graph and weights.
`cuts_spec` proves a positive family of valid cuts and original-factor
marginals. `cuts_short` gives size at most `max 1 (2*n)` through 33 vertices
for every original budget and any arc density. Above unit total the family is
a singleton in that range. At total weight at most one the size bound holds
for every dimension. The general unrestricted dense near-linear bound
remains open.

`CertifiedPaidCorridorWire.drawBinaryOnSource_polynomial_shortcut` bounds the
sum of recorded parser, preparation and writer work by a single polynomial
in the literal source length when the original paid-mask shortcut hypothesis
holds. The call emits every bit of the selected mask, consumes no randomness,
and retains the whole tape. The polynomial bounds the recorded work of the
proved branch. Full addressed-machine bit time and fallback runtime have
separate obligations.

### Residual labels and the paid singleton

`CertifiedResidualClusterGuard` checks that residual arcs stay inside
their label classes. Each class must fit the paid path-length allowance
or have in- and out-degrees strictly above half of its size at every
vertex. Lean proves a short path for every reachable residual pair.
The accepted singleton meets every original demand and has factor-eight
original marginals. The flag-based guard reads the retained paid flags
directly and returns the same option as the finite-set reference. It
constructs the returned cut only on acceptance.

`AutomaticCertifiedResidualCluster` offers the same test with labels
derived from the paid residual adjacency. The automatic label construction
uses one checked Boolean weak closure with a separate recorded cost.
The family is a singleton when the test accepts and otherwise uses the
verified original-factor horizon family. The native 41-vertex fixture
recovers two dense components and a residual singleton. It selects 880
original crossing arcs. No general bound on exact factor computation,
fallback construction, or complete addressed-machine time follows.

### Literal residual singleton work

`MeasuredResidualClusterCertificate` checks the same retained residual
flags using binary comparisons and paid binary class and degree counts.
`MeasuredResidualClusterWire.drawSource_accepted` covers literal parsing,
factor classification, paid-mask preparation, residual layout, checked
automatic labels, certification, and original-order mask layout and
writing. An accepted call produces a valid cut with factor-eight
marginals at the original total. It writes all bits, consumes no random
bits and keeps the entire tape. Refusal of the structural guard records
the reached setup and certificate work before output.

`ResidualClusterSourcePolynomial.drawSource_polynomial` bounds the sum
of recorded work for an accepted literal by one polynomial in its source
length. This is the recorded-work model for the structural shortcut.
A full addressed-machine bit-time bound, the cost of the general
fallback, and acceptance for unrestricted dense graphs remain separate.

### Residual singleton with the certified original-weight fallback

`ResidualClusterCertifiedSampler.drawSource` uses the literal residual
cut when its structural check succeeds. Otherwise it retains the reached
residual preparation fee and runs the certified original-weight fallback
on the unchanged tape. For a successfully decoded literal, Lean proves
validity for every decoded emitted cut and factor-sixteen original-weight
marginals for the branch-specific fair tape. The deterministic branch has
zero rejection even with zero trials. The fallback has its exact bounded
rejection law and preserves the unread suffix on sufficient tape.

`ResidualClusterSourcePolynomial.drawSource_total_polynomial` bounds all
recorded outcomes of the optional residual wire, including parser-only
failure and structural refusal. The sampler's shortcut has the same
polynomial budget and zero fallback work. General fallback runtime and
the unrestricted dense short-family theorem remain separate.

### Recorded dispatch work on every literal outcome

`ResidualClusterCertifiedSampler.drawSource_residual_polynomial` bounds
recorded parsing and residual preparation for every source and tape,
including structural refusal followed by the original-weight fallback.
`drawSource_recorded` bounds the sum of the recorded parser, certificate,
residual preparation, sampler and output writer fees after a valid parse,
including an exhausted tape. The bound uses the actual fallback family
length, supplied tape length, trial width and decoded certificate width.
`drawSource_invalid_recorded` bounds malformed input by the parser budget.

The bound counts each fee once. The original demands, masked and fallback
family construction, and physical addressed-machine time have separate
runtime obligations.

### Exact short paths in the paid residual graph

`CertifiedResidualHopGuard.check_iff` uses one reverse integer-distance
column per reached target and checks the actual shortest-hop condition for
every reachable residual pair. It accepts some instances with residual
arcs crossing the dense labels. `tryMaskWithWork_sound` gives the original
cut and factor-eight marginal bound on acceptance. The check uses only the paid residual graph.

`tryMaskWithWork_paid` bounds binary factor classification, the paid scan
and the recorded hop test. The hop counter is quartic in the number of
vertices and counts the reached primitive calls. `CertifiedResidualHopWire`
adds parsing and original-order bit output and leaves the tape untouched.
The accepted literal work theorem includes both charged bit preparation
and output. Refusal keeps the reached fee, and malformed input charges
only parsing. Full addressed-machine time and an unrestricted dense
short-family guarantee remain separate.

### Source polynomial for the optional hop wire

`CertifiedResidualHopWire.drawSource_total_polynomial` bounds the combined
recorded parser, preparation and writer fees by a polynomial of the literal
source length on acceptance, structural refusal and malformed input.
The native fixture also uses a graph with an original reverse threshold
demand and checks separation, all 324 output bits and the unread tape.

### Addressed hop check and literal original-weight sampler

The unit-residual route builds the verified addressed graph-field bank,
computes the exact distance table, and checks its stored distances against
the binary hop limit. The addressed preparation yields the same optional
paid flags as the integer guard. A zero certified factor stops after
classification, before scanning paid arcs or preparing the table.

The literal sampler emits the admitted singleton in original order and
keeps the full tape. On refusal it runs the earlier certified sampler on
the original graph from the same tape. Lean proves validity of decoded
outputs, factor-sixteen original marginals, exact branch rejection, and
exact unread suffix with sufficient tape. The additional recorded addressed
work is bounded by one source-length polynomial, and the fallback retains
its own recorded budget. General family construction and complete
addressed-machine bit time remain separate.

### Complete literal draw with a sufficient finite tape

`OriginalDemandPaidSingleton.select_exists_iff` characterizes when a
single valid cut fits the supplied edgewise allowance. Each eligible cut
is contained in the set of all affordable original arcs. One Boolean
residual closure checks whether that maximal set separates all original
threshold demands. The executable certified entry uses a proved lower
bound on the original factor and retains factor-eight marginals.

`AddressedResidualDefaultSampler` tries the addressed residual hop guard
first and checks actual demands on refusal. If both checks refuse, the
original family sampler returns its first admissible cut after exhausting
all rejection trials. Sufficient tape guarantees a valid cut and exact
unread suffix. The literal reader recovers exactly that cut from the
original-order mask. The induced finite fair-tape law has zero failure
probability, has only valid original cuts in its support, and meets
factor-sixteen original marginals. The input-specific tape guarantee, the
exact-factor computation complexity, and the full addressed-machine
runtime have separate bounds or obligations.

### Source-length tape budget and recorded default draw

`AddressedResidualDefaultTapeBudget.tapeBudget` allocates fair bits from
the literal input length before the cut family is built. Longer fair tapes
induce the same cut law. The measured literal draw preserves the optional
frame, default flag, original-order writer output and unread suffix on
every tape.

`MeasuredLiteralDefaultSourcePolynomial.drawSource_polynomial` bounds
the recorded parser, reached singleton checks, rejection sampling, mask
enumeration and writer by one source-length polynomial. Input rejection
keeps the reached fees. The mask proof charges membership queries as
primitive operations. Construction of the fallback family and complete
addressed-machine bit time remain separate obligations.

### Vertex-sized aligned distance-potential families

`AlignedPotentialBandFamily.family_valid` uses a common index with exactly
`n+1` entries. Each coordinate rounds its own breakpoint frequencies.
Every family member cuts all original reachable threshold demands when the
coordinates cover them. The count bound uses the sum of positive coordinate
increments on each arc.

`DistancePotentialCover.Grouped.edgeCheckedAlignedFamily_sound` uses
the minimum clipped distance over sources that share a reachable target
set. Its executable guard checks an original per-arc allowance before
constructing any cuts. On acceptance the uniform family has factor-eight
marginals at the original total weight. `GroupedAlignedDefaultDraw` gives
a valid finite-tape draw with factor-sixteen marginals, zero failure on
sufficient fair tape and an exact unread suffix. The acceptance hypothesis
and full machine runtime remain separate.

### Recorded construction and guard for grouped aligned cuts

`MeasuredGroupedAlignedFamily.checkedBuild_value` proves that the literal
original graph selects exactly the reference ordered family, including
structural refusal. A malformed source returns at parsing. The constructor
reuses the decoded natural period to group the retained distance coordinates
and to build their aligned shift schedules. It applies the binary quota
checks before constructing cut masks.

`checkedBuild_paid` bounds the recorded parser, distance table, rational
factor classification, grouping, quota calculation and checks, and reached
cut construction by an explicit budget in the literal source length.
The original per-arc acceptance condition and the full addressed-machine
time obligation remain separate.

### Compatible source groups and paid residual alignment

`DistancePotentialCover.Compatible.checkedAlignedAtOriginal_sound` allows
different reachable threshold target lists in a single group. Every group
member must be at clipped distance one from the other members' demand
targets. The resulting minimum potential covers all retained demands. On
arc-guard acceptance the uniform family has exactly `n+1` entries and its
factor-eight bound uses the original total edge weight.

`PaidResidualAlignedFamily.build_sound` checks the grouped guard after
removing arcs that the original allowance can pay in every cut. It unions
those arcs into each accepted retained cut and verifies every original
demand at that same factor. `GuardedAlignedEdgeFamily.cuts_spec` keeps an
admitted original grouped result, then tries the two additional guards,
and uses the existing total sampler family if all short guards refuse.
The uniform factor-eight bound applies to the whole dispatcher.
`GuardedAlignedEdgeFamily.cuts_short` gives `n+1` entries on short admission.
The unrestricted short-family and complete bit-time obligations remain open.

### Recorded work of compatible alignment

`MeasuredCompatibleAlignedFamily.build_value` verifies the compatible guard
on every literal source, including malformed frames and structural refusal.
On acceptance it emits the same ordered cuts as the reference constructor.
`build_paid` bounds the recorded parser, retained distance computation,
cross-target comparisons reached by greedy placement, clipped group minima,
and original-weight quota checks and cuts. The source polynomial uses
the declared retained-cell cost model. The general fallback construction and
complete addressed-machine time remain separate.

### Literal default draw through the aligned dispatcher

`GuardedAlignedDefaultDraw.sampleBits_le` bounds the tape required by either
an admitted short family or the existing general family using a budget fixed
by the literal source length. `drawBits_enough` gives a valid original cut,
the exact unread suffix, and bounded recorded mask writing on every
sufficient tape. `literalLaw_spec` proves zero failure on the fixed fair
tape and a factor-sixteen marginal bound at the original total weight.
This proof still uses the selected family constructor and leaves its complete
bit time separate.

### Recorded execution of the literal aligned draw

`MeasuredPaidResidualAlignedFamily` classifies the paid arcs at the original
weight budget, builds the retained distance table at the original period,
checks the original arc allowance and lifts each successful cut.
`MeasuredGuardedAlignedDispatch` uses one original preparation for all
three short-family checks. Its literal result agrees with the reference
dispatcher on malformed frames, structural refusal and accepted families.

`MeasuredGuardedAlignedDraw.drawSource_value` preserves the complete
literal frame and unread suffix. The successful-input theorem uses the
original rational threshold frame, which must decode with an empty explicit
demand list. The demands are recovered from the original graph and weights.
`drawSource_paid` bounds the recorded work of the parser, reached short
checks, default draw, cut-mask assembly and writer. The default draw uses
the existing general family when all short checks refuse. Construction of
that family and complete bit-cost bounds for the retained-cell primitives
remain open.

### Exact-factor work on the literal fallback

`leastSupportedWithEliminationWork` preserves the exact instance factor and
trial count. It records rational elimination after each trial system is
prepared, with a finite bound in the vertex count. The support-filtered
minimal constraints use single-arc restoration tests and preserve the
reference list and its order. Separate magnitude bounds cover the normalized
components of a price vector returned by an individual feasible trial.

`MeasuredGuardedAlignedDraw.drawSourceWithEliminationWork` preserves the
previous literal output and work counters. It adds the elimination fees from
either reached exact-factor branch. Its source-length bound uses the
exponential candidate-count cap and repeated squaring of the projected row
count. This checkpoint leaves the full cost of
forming the candidate constraints and family, and the conversion of rational
work to complete addressed-machine bit time, open. See the
[exact fallback work record](verification/RATIONAL_ELIMINATION_WORK_20261210.md).

### Binary arithmetic in the literal fallback

The measured signed binary feasibility solver preserves the exact optional
price vector, and the binary factor bisection preserves the exact integer
factor and trial count. `drawSourceWithBinaryWork` preserves the literal
frame and prior work counters. `drawSourceWithBinaryWork_source_paid` bounds
its additional fee using only the literal source length. The additional fee
covers conversion and scalar binary operations on prepared trial rows.
Work to form those rows, find priced cuts, build the full cut history and
run the entire addressed machine remains separate. See the
[binary fallback obligations](verification/BINARY_FALLBACK_ELIMINATION_20261210.md).

### Stored fallback histories and measured cut enumeration

`MeasuredFallbackFamilyDispatch.drawSource_value` preserves the literal
output and previous fees while recording components of storage-based history preparation,
price updates, priced search and closure work in the reached fallback.
The typed history bounds use explicit stored widths and the reached horizon.
The exact instance factor supplies the processed-history premise for
excluding zero adjusted weight. Separate checked entry points preserve the
normalized drop-and-double table and the ordered minimal-cut inventory.
The ledger for that inventory covers threshold demands and closure checks.
The draw ledger omits adjusted-table construction, zero-support computation
and host calculation of the rational floor, rate and step before encoding.
Subset materialization, trial coefficient construction and full addressed bit time
remain open. See the [fallback history scope](verification/MEASURED_FALLBACK_HISTORY_20261210.md).

### Measured fallback construction from literal input

`MeasuredFallbackConstruction` connects stored table conversion, the shared
support scan, measured mask enumeration and restoration, signed trial-row
construction and the two fallback histories. The factor and bisection count
agree with the exact reference. `drawSource_value` preserves the literal
output and `drawSource_paid` uses widths derived from the decoded source to
bound the added recorded work. The bound retains the instance horizon and
cut inventory size. Host preparation and full addressed bit time remain
open. See the [measured construction scope](verification/MEASURED_FALLBACK_CONSTRUCTION_20261210.md).

[Source-length fallback work](verification/MEASURED_FALLBACK_SOURCE_BUDGET_20261211.md) bounds the sum of the literal draw and reached fallback construction counters by the input source length alone. The envelope allows exhaustive exact-factor search and exponential corridor visits. It covers recorded operations, with complete addressed-machine bit time still open.

[Linear positive-nonloop uniform horizon](verification/SHORT_UNIFORM_MARGINAL_20261211.md) gives at most one more slot than the number of positive nonloop arcs, with marginal coefficient two at the original universal factor. It applies to all finite directed inputs and is an existence theorem. The count can be quadratic in the vertex count.

[Exhaustive short uniform sampler](verification/RATIONAL_SHORT_UNIFORM_SEARCH_20261211.md) realizes this linear-in-arc horizon on literal rational inputs. It minimizes the maximum marginal-to-weight ratio over all eligible families of the permitted lengths, and the exact law supplies a feasible comparison. The implementation uses bounded rejection to draw from the family and preserves the unread tape. The finite search is exponential.

[Constrained-arc uniform horizon](verification/SHORT_UNIFORM_CONSTRAINED_MARGINAL_20261211.md) only counts positive nonloop arcs whose target marginal at coefficient two is below one. The proof lifts each projected cut to a valid original cut. Dense instances may still have quadratically many constrained arcs.

[Certified constrained search](verification/RATIONAL_CERTIFIED_SHORT_UNIFORM_SEARCH_20261211.md) computes a sound horizon from a lower factor certificate and realizes it for rational graph inputs. When the certified constraint set is empty, the eligible cut is returned directly in one slot. The other route uses exact exhaustive search within the computed horizon.

[Certified short uniform literal sampler](verification/RATIONAL_CERTIFIED_SHORT_UNIFORM_WIRE_20261211.md) realizes the smaller certified horizon on the existing literal source. An all-paid graph returns one cut with zero random reads even at zero trials. The other route proves exact finite rejection, original validity and marginal bound, and the unread suffix under the stated tape budget.

[Measured binary all-paid literal cut](verification/MEASURED_CERTIFIED_ALL_PAID_WIRE_20261211.md) verifies a sufficient binary certificate for a deterministic one-cut answer. Lean bounds recorded parsing, certificate, mask and writer work by the source length and proves zero random reads on success. The certified exhaustive sampler remains a separate entry point.

[Certified original-demand residual horizon](verification/SHORT_UNIFORM_RESIDUAL_MARGINAL_20261211.md) counts only constrained arcs on surviving original demand paths after paying all unconstrained arcs. A literal rational graph provides a computable upper bound through one residual reachability corridor at a certified lower factor. An empty bound yields the certified paid cut in one slot. The nonempty route searches exact families within the smaller horizon.

[Residual inventory literal sampler](verification/RATIONAL_RESIDUAL_INVENTORY_WIRE_20261211.md) generates candidate cuts only from subsets of certified residual coordinates plus the paid cut. Lean bounds the candidate count and ordered family count in the number of residual coordinates, and verifies the original-factor marginal law and unread tape of the resulting literal sampler.

[Uniform family from residual components](verification/SHORT_UNIFORM_RESIDUAL_COMPONENTS_20261211.md) aligns each residual path block at the same length while preserving the original factor-two marginals. For disjoint residual components, the horizon is one more than the largest component coordinate count. The rational implementation computes a safe maximum and uses the certified residual inventory with this shorter slot cap.

[Independent residual component inventories](verification/RATIONAL_DISJOINT_RESIDUAL_INVENTORIES_20261211.md) minimizes separately within each component at the common horizon, then aligns the cuts with the paid set. The sum of ordered family counts is bounded in terms of the largest residual coordinate count. The original-weight factor-two marginals and demand validity are preserved.

[Residual marginal-count search](verification/RESIDUAL_SIGNATURE_SEARCH_20261211.md) adds an optimizer that keeps one reachable ordered family per marginal-count vector. Lean verifies exact minimization, original-weight marginals and cut validity, and bounds states and candidate extensions. The previous exhaustive entry remains available.

[Binary marginal-count work](verification/MEASURED_RESIDUAL_COUNT_STATES_20261211.md) makes the component count-state optimizer charge canonical binary increments and comparisons between retained keys. It verifies original-demand aligned cuts and factor-two marginals, with separate terms still needed for other work.

[Cached binary marginal counts](verification/CACHED_RESIDUAL_COUNT_STATES_20261211.md) preserve the exact ordered measured output while charging one incremental update per newly extended coordinate. The state comparisons remain separately charged.

[Trie lookup of binary marginal counts](verification/TRIE_RESIDUAL_COUNT_STATES_20261211.md) keeps the cached optimizer's exact ordered cuts and replaces its quadratic comparison bound with one encoded-key path per generated extension.

[Binary controls and checked exclusions](verification/MEASURED_FALLBACK_BINARY_CONTROLS_20261211.md) carry the original-weight fallback through measured cutoff, rate and step construction and checked exclusion-mask reads. The new literal entry returns the same complete result and retains a source-length bound on recorded fees.

[Checked factor support and endpoint counts](verification/MEASURED_FALLBACK_CHECKED_SUPPORT_20261211.md) extend both literal fallback branches with charged index checks and binary endpoint counting. Lean proves the same exact factor, trial count, trial work and ordered results, with a source-length bound on recorded fees.

[Shared trial coordinates](verification/MEASURED_FALLBACK_COORDINATES_20261211.md) materialize positive support in the same order once for a reached bisection. Both literal fallback branches preserve the exact outputs, and the bound in source length includes the added coordinate preparation.

[Checked trial coordinate reads](verification/MEASURED_FALLBACK_COORDINATE_READS_20261211.md) charge the reached binary index checks in both fallback paths. Lean preserves the exact rows, factor decisions and full literal output and bounds the combined recorded fees in the source length.

[Binary factor bisection control](verification/MEASURED_FALLBACK_BISECTION_CONTROL_20261211.md) charges the reached iterations' fuel calculation, comparisons, midpoint arithmetic and rejection increment. The same factor, oracle calls, trial work and literal result hold in both fallback paths, with a bound in source length on the recorded fees.

[Measured fallback budget dispatch](verification/MEASURED_FALLBACK_BUDGET_DISPATCH_20261211.md) records the reached vertex check and unit and near-unit preparation. The exact ordered cuts and complete literal result are preserved, including when the previous fallback is reached.

[Measured residual-budget fallback dispatch](verification/MEASURED_FALLBACK_RESIDUAL_DISPATCH_20261211.md) measures the original and processed residual masses, paid mask, and singleton and residual-budget decisions. Lean preserves the complete literal result and bounds the combined recorded counters.

[Measured large-budget fallback decision](verification/MEASURED_FALLBACK_LARGE_BUDGET_20261211.md) reuses the stored original mass and certified lower factor for the last fallback budget comparison. Lean preserves the reached branch, ordered result, and complete literal frame with a combined source-length bound on recorded work.

[Checked fallback mass coordinates](verification/MEASURED_FALLBACK_CHECKED_MASS_20261211.md) measure the reached adjacency and weight index checks in the original and residual mass scans. The same stored fractions, guard decisions and complete literal result hold, with a combined source-length bound on recorded fees.

[Shared checked short-family mass](verification/MEASURED_FALLBACK_CHECKED_SHORT_MASS_20261211.md) checks one stored mass for the ordered unit and near-unit decisions. Only the chosen short construction runs, with the same checked downstream fallback on refusal and the same complete literal output.

[Binary-addressed fallback mass](verification/MEASURED_FALLBACK_BIT_ADDRESSED_DRAW_20261211.md) replaces checked host shortcuts for the measured mass reads with binary row and column walks. The same literal output and ordered cuts are preserved, with a source-length bound for the recorded work. That bound still leaves host bank materialization and other structural costs open.

[Positive residual arc count](verification/RATIONAL_RESIDUAL_GUARD_DOMINANCE_20261211.md) gives a sufficient condition for the original-factor vertex-count horizon. Large-budget acceptance already implies residual acceptance when the surviving positive residual arcs are loopless. When the count condition fails, the exact residual mass can still certify the family.

[Measured record-bank construction](verification/MEASURED_FALLBACK_PACKED_BANKS_20261211.md) accounts for the row and cell layout in every reached mass scan, including the source-length bound for the literal entry. Host array access and the overall addressed-machine bit bound remain open.

[Sequential fallback mass traversal](verification/MEASURED_FALLBACK_SEQUENTIAL_MASS_20261211.md) scans the two record banks together and retains the exact row-major fractions. The layout and traversal together have a quadratic recorded-work bound with unchanged literal output.

[Residual budget without self-loops](verification/RATIONAL_LOOPLESS_RESIDUAL_BUDGET_20261211.md) extends the original-factor compact family certificate while retaining the original total weight. The same checkpoint gives an exponential measured lower bound on the exhaustive inventory stage when reached.

[Literal off-diagonal residual sampler](verification/RATIONAL_LOOPLESS_RESIDUAL_SAMPLER_20261211.md) selects the newly certified compact family on the original graph. It proves exact behavior on earlier budget routes and the finite-tape law at the original universal factor.

[Measured off-diagonal residual singleton](verification/MEASURED_OFF_DIAGONAL_RESIDUAL_SINGLETON_20261211.md) returns the original-valid paid cut with the entire tape when the off-diagonal residual is subunit. The stored binary certificate and measured parser share the original mass bound.

[Off-diagonal residual quotas](verification/RATIONAL_OFF_DIAGONAL_RESIDUAL_QUOTAS_20261211.md) handles unit and near-unit residuals with a positive certified lower factor by direct quota construction. It also reduces the unrestricted compact-family statement to graphs without self-loops.

In the off-diagonal quota fixtures, the positive self-loop is decisive for the earlier budget refusal only in the exact-unit example. The near-unit example would still fail that earlier guard after loop removal.

[Off-diagonal literal source work](verification/MEASURED_LOOPLESS_LITERAL_BUDGET_20261211.md) bounds the measured parser and certificate from the source length alone, including decoded refusals and malformed inputs.

[Serialized off-diagonal singleton](verification/MEASURED_LOOPLESS_SINGLETON_WIRE_20261211.md) writes and recovers the original-order mask of an accepted deterministic cut. It reads no random bits and bounds the combined recorded work from the source length.

[Paid singleton closure check](verification/MEASURED_PAID_SINGLETON_CLOSURE_20261211.md) checks the maximal paid nonloop cut against the original threshold demand list when the subunit test fails. It characterizes exactly when a subset of that certified paid set can solve every original demand and preserves the literal mask and unread tape. The proof bounds recorded validation and output charges by literal source length.

[Paid closure priority and sequential fallback](verification/MEASURED_PAID_CLOSURE_SEQUENTIAL_DRAW_20261211.md) composes the checked paid mask with the prior full fallback frame, preserving the entire prior optional output on refusal and recording both reached fees.

[Minimal residual cut inventories](verification/MINIMAL_RESIDUAL_COUNT_STATES_20261211.md) preserve the exact fixed-length optimum when dominated admissible cuts are removed. The measured trie bound applies to the retained candidates.

[Measured residual cut pruning](verification/MEASURED_MINIMAL_PRUNING_20261211.md) keeps the complete ordered output and trie key charge while recording proper-subset comparisons and visits over the candidate lists.

[Retained residual cut antichains](verification/MINIMAL_RESIDUAL_CUT_ANTICHAIN_20261211.md) bound the component candidate count and recorded trie key budget using the middle binomial in the actual residual coordinate count.

[Paid-first fair-tape contract](verification/PAID_CLOSURE_SEQUENTIAL_FAIR_TAPE_20261211.md) verifies cut validity, exact suffix and the existing source-length tape budget for the concrete literal dispatcher. Approval gives a point mass with coefficient two and refusal preserves the earlier law.

[Exact rational factor by weak components](verification/WEAK_COMPONENT_EXACT_FACTOR_20261211.md) computes the original instance factor as the maximum of the factors of the represented components, retaining zero-weight connectors in the full graph. The per-block exhaustive solver and its remaining runtime obligations are unchanged.

[Checked small weak components](verification/CHECKED_SMALL_COMPONENT_FACTOR_20261211.md) give the exact integer factor with no feasibility trials when each component has at most two positive nonloop tails or at most two such heads. The optional route has a polynomial budget for its recorded fees and refuses any component beyond that guard.

[Measured small-component preparation](verification/MEASURED_COMPONENT_PREPARATION_20261211.md) preserves the checked optional factor and additionally meters representative selection, indexed matrix and label reads, label comparisons, and the addressed restriction-table construction.

[One threshold query in the checked sequential fallback](verification/SHARED_DEMAND_COMPONENT_SEQUENTIAL_20261211.md) uses one reached global empty-cut check after all represented blocks pass the endpoint guard. The paid-first sequential entry preserves its literal frame, unread tape and fair-tape distribution.

[Checked two-side factor certificates](verification/CHECKED_TWO_SIDE_FACTOR_20261211.md) validate each representative cut against one shared original demand list. A supplied side assignment can certify exact factor one even when both positive endpoint counts exceed two. The optional query returns zero exactly when the empty cut suffices on an accepted instance.

[Pricing from checked two-side levels](verification/CHECKED_TWO_SIDE_PRICED_FAMILY_20261211.md) reuses the certified finite inventory for every reached price. Under the light-mass bound it finds an affordable cut that avoids the designated light arcs and verifies original-weight marginals for the resulting family.

[Retained masks and sequential price copies](verification/RETAINED_CHECKED_LEVEL_PRICES_20261211.md)
materialize the eligible cut masks and their count before the stored price
updates. Each score preserves the complete raw fraction and the ordered cut
history agrees with the previous oracle. The recorded bound accounts for the
one-time layout and reached field copies under the stated width bounds.

[Literal graph and label draw](verification/RETAINED_CHECKED_LEVEL_DRAW_20261211.md)
checks the supplied row-major side labels and the light-mass condition before
sampling the retained pricing history. On accepted inputs, Lean verifies the
exact finite rejection law, validity and original-factor marginals. The
retained history has a recorded bound in source length and stored width.

[Half-weight conflicts across zero-weight connectors](verification/ZERO_CONNECTOR_FACTOR_20261211.md)
give exact factors zero, one and two on a checked class. Each consecutive
half-arc conflict, including pairs joined by zero-weight walks, must have
original threshold endpoints. On that class the verifier computes the
factor, produces a two-slot family and proves the one-bit draw's exact
original instance marginals and preservation of the unread tape.

[Literal zero-connector entry](verification/ZERO_CONNECTOR_WIRE_20261211.md)
checks the usual original threshold graph encoding and uses one fair bit on
acceptable inputs. The result satisfies the exact prepared law, separates
the original threshold demands and preserves the unread suffix. Each
marginal is bounded by the arc's weight times the original universal factor.

[Addressed solver width clamp](verification/MACHINE_CLAMPED_SOURCE_CONTROLS_20261211.md)
runs the setup's lower bound on dimension width through a fixed-address
maximum program. It preserves the old draw bound, exponent and confidence
count and adds the reached clamp fee. Charged original-source parsing
retains the parsed graph and returns the clamped controls within a
polynomial in source length and numerical confidence.

[Selective weak-component factor](verification/SELECTIVE_WEAK_COMPONENT_FACTOR_20261211.md)
computes the original exact rational instance factor for mixed components.
The evaluator searches only represented components with endpoint cap
above two. If their maximum is zero, one query on the original threshold
demands decides between factors zero and one.

[Compact weak-component factors](verification/COMPACT_WEAK_COMPONENT_FACTOR_20261211.md)
evaluate each represented component in its own vertex space. The exact
factor is unchanged under the embedding that restores isolated labels.
The local solver remains exhaustive where its shortcuts fail.

[Clamped setup in the original paired solvers](verification/CLAMPED_PAIRED_ORIGINAL_WIRES_20261211.md)
runs the fixed addressed clamp inside the charged vertex plan and the
projected edge plan. Both original paired entries preserve the complete
optional result and unread tape. The proof bounds recorded work and
transports the fair-tape laws under their original parsing hypotheses.

[Addressed midpoint shifts in the exact fallback](verification/ADDRESSED_FALLBACK_MIDPOINT_20261211.md)
run the shift inside the reached factor search on the original and processed
weight branches. The literal sampler returns the earlier frame and exact
unread tape, and the added recorded fallback work has a source-length
envelope that retains the exhaustive search terms.

[Addressed arithmetic in the literal fallback](verification/ADDRESSED_FALLBACK_ARITHMETIC_20261211.md)
uses addressed initial width, interval comparison, subtraction, shift,
addition, and the successor on a rejected trial. The exact typed factor,
oracle trial ledger, literal frame and unread tape are preserved. The
bound accounts for reached scalar control and retains the indexed
fallback's exhaustive trial and cut-family terms.

[Single-frame bisection and ranked compact factors](verification/SINGLE_FRAME_AND_RANKED_FACTORS_20261211.md)
combine the interval decision and reached midpoint in one addressed run
with the exact tape suffix. A separate guarded evaluator uses the rank
certificate on compact weak components before invoking the general local
factor routine. The general exact oracle and complete addressed-machine
runtime remain separate.

[Retained bisection endpoint words](verification/RETAINED_BISECTION_ENDPOINTS_20261211.md)
preserve the exact oracle trials, factor and literal tape contract. The
addressed size, midpoint and successor reuse the endpoint words, and
the positive-width control allowance is bounded by the typed
single-frame allowance.

[Retained addressed state in exact bisection](verification/ADDRESSED_STATE_BISECTION_20261211.md)
preserves both endpoint references across the checked midpoint and
oracle answer. It keeps the exact factor, oracle trial ledger and
literal unread tape. A degree-six polynomial bounds the recorded
scalar control, including the reached readback and the growing
addressed heap. The general feasibility oracle remains exhaustive.

[Raw factor words in the exact fallback](verification/RAW_FACTOR_WORDS_20261211.md)
feed each emitted midpoint directly to its signed binary trial rows.
The oracle decision, exact factor, call count and literal frame are
preserved. The raw trial ledger has a separately proved bound.

[Decision-only trials and certified compact factors](verification/DECISION_ONLY_AND_CERTIFIED_COMPACT_20261211.md)
skip restoring a feasible point when the factor search needs a Boolean
answer. The compact evaluator checks endpoint, rank and conservative
potential certificates before running general local trials.

[Addressed caps and cached potentials](verification/ADDRESSED_CAP_AND_CACHED_POTENTIAL_20261211.md)
retain the binary cap and normalize it in the addressed machine before
the exact local oracle. The conservative-potential path reuses the
retained searches, and the compact dispatcher keeps the exact factor.

For uniformly weighted directed cycles with length \(k+1\) and actual arc
weights \(1/k\), \(k\ge 2\), `UniformCycleEdgeFactor` verifies the exact
instance factor two and a uniformly indexed family of \(k+1\) cuts with
original-budget marginals. `UniformCycleOrbitFactor` certifies the factor under
relabeling. `UniformCycleWire` checks the ordered table and writes a standard
cut frame with the unread tape. The bounded fair-bit law has twice the
original-factor coefficient because rejection exhaustion uses the first cut.

`WeakDecompositionBudgetVolume` bounds the length of the explicit exceptional
budget cover in \([0,B]\) by \(2B/m\) for positive horizon multiplier \(m\),
uniformly in the vertex count. Its original-budget family theorem applies
outside that cover with the stated factor slack.

`UniformCycleOrbitFactor.build_sound` transports the short ordered family to
the original labels and retains its original-budget marginals.
`UniformCycleWire.drawOrbit_enough` and `drawOrbit_fair_factor` verify the
literal relabeled sampler under the same parser and fair-tape hypotheses.

`ExactEdgeFactorRightStability.lean` establishes local right stability within
one integer unit at fixed vertex count and budget, with an existential radius.
`WeakDecompositionOpenBudgetWindows` uses strict dyadic factor thresholds to
obtain right-open windows with the same volume bound and a family outside that
cover under the stated hypotheses.

`PeriodicCycleEdgeFactor` gives the exact integer factor and the original-budget
rotations for directed cycles with reciprocal weights. `UniformRationalCycleFactor`
checks the ordered cycle with any positive uniform rational arc weight. For
threshold length \(d<n\) and arc weight \(q\), a nonnegative factor \(a\) is
valid exactly when \(\lceil n/d\rceil \le n a q\).
`UniformCycleFactorWire` checks the literal input and returns the exact factor
and scalar binary arithmetic charge. Its polynomial bound covers the reached
scalar computations after parsing and graph certification.

`MachineRationalCrossCompare` and `MachineSignedRationalCompare` compose
the addressed product and word comparison tables and prove exact ordering,
including signed zero. `MachineTerminalElimination` uses an addressed numerator
check at the end of the stored-row projection. `MachineTerminalFactorSearch`
verifies the exact reference bisection result and trial count for the supplied
coordinate vector, cut inventory and positive cap. Its control and trial fees
have separate bounds. Projection and initial row construction retain their
existing ledgers.

`MachineNaturalDivision` performs each binary long-division comparison and
subtraction with addressed word tables and verifies quotient and remainder
for padded operands, including a zero divisor. Host recursion sequences the
calls. `MachineUniformCycleFactorWire` returns the exact instance factor for
a checked ordered cycle with a positive uniform rational arc weight. Its
degree-six work bound covers the addressed scalar calls after host parsing
and graph certification.

`UniformRationalCycleFactor.build` verifies the one-cut-per-rotation family
at the exact instance factor for checked ordered cycles with any positive
uniform rational weight. `UniformRationalCycleOrbit.build` lifts the family
to the original labels and retains the original-total factor bound.
`UniformCycleWire.drawRationalOrbit` samples that family and preserves the
exact unread tape. The bounded fair-tape law has a factor of two for fallback
to the first rotation.

`MachineGraphFactorWire` verifies the least exact instance factor from a
well-formed original graph frame. The reached program derives its support,
cap, demands and cut inventory before invoking addressed bisection and
terminal sign checks. The trial allowance keeps the exhaustive inventory
length. The setup allowance uses the earlier indexed setup bound and the
addressed search allowance. Parsing and the host-ledger operations retain
their existing cost models.

`MachineNaturalGcd` preserves the literal binary Euclidean output even on
padded words. `MachineRationalNormalize` reduces a stored positive-denominator
fraction with addressed GCD and exact division. The unsigned and signed
results agree with the previous normalized words and preserve the stored sign
of zero. A degree-five bound covers the recorded addressed calls. The host
still sequences the word calls and prepares their inputs.

`MachinePivotElimination` checks the sign of each elimination pivot and final
constant through addressed word tables. The projected rows have the reference
decoding, with explicit row-count, width and recorded work bounds. Endpoint
division and row differences retain their existing scalar ledger.
`MachineGraphFactorFallback` calls the addressed terminal factor query on both
the original and processed graph, preserves the ordered fallback cuts, and
returns the original optional literal frame and unread tape. Its recorded
work bound retains the exhaustive inventory in each reached factor query.

`MachineNormalizedProjectionRows` preserves the exact stored endpoint and
row-difference words while using addressed rational normalization. The
pivot solver accepts a kernel with proved row semantics and work bounds.
`MachinePivotFactorSearch` uses the normalized kernel inside addressed
bisection over supplied coordinates, a cut inventory and a positive cap.
The bound retains the actual inventory and projected width growth. The
unreduced products, sums and host row construction retain their ledgers.

`MachineProjectedGraphFallback` instantiates the graph-derived factor and
literal fallback with addressed bisection, pivot and terminal signs, and
addressed rational normalization of projected rows. Lean verifies the least
factor for accepted original graph frames and the complete unchanged
literal cut result on every source and tape. The recorded work bound still
uses the actual exhaustive inventory, projected field widths and the
existing host ledgers for the unreduced arithmetic and row layout.

`MachineAddressedGraphFallback` uses addressed word operations for raw
projection products, sums, reciprocal cross-products, signed normalization,
pivots and terminal signs. It preserves the least exact factor of every
accepted original graph, and the earlier complete literal cut result for
all sources and tapes. Its work bound retains the exhaustive inventory and
projected widths. Trial row assembly and host orchestration retain their
prior recorded models.

### Addressed scalar arithmetic through the complete factor trial

`MachineAddressedFactorTrial.trial_value` identifies the exact feasibility decision after addressed scalar row construction, projection, normalization and sign classification. `trial_paid` bounds the recorded arithmetic and coordinate work in terms of the actual supplied cut inventory and the stored field widths. `MachineAddressedTrialGraphFallback` runs this trial on the graph derived from the literal input. Lean proves the least exact factor, the reference trial count, the full optional draw including the unread suffix, and the corresponding recorded fallback bound. Exhaustive cut enumeration and host structural preparation remain in the implementation.

### Checked graph-field and cut-mask reads in factor trials

`MachineRowMajorMaskRead` computes the reference flat mask position with addressed binary product and sum, and bounds the charged index work in its bit width. `MachineTrialAccess` reads the original adjacency and, for an actual arc, its stored weight using checked binary indices. These reads construct the exact same trial rows. `MachineCheckedTrialGraphFallback.trial_frame_uses_checked` derives the read-width condition from the well-formed graph frame. Its literal draw preserves the full optional result and unread suffix and bounds the recorded work of the reached fallback. Mask inventory enumeration, preparation and the remaining host structural operations are still outside a complete addressed-machine bound.

### Short uniform families for aligned unequal cycle weights

`WeightedCycleThresholdCut.short_valid` covers a directed cycle whose nonnegative integer lengths are divided by a positive common denominator that divides their total. Prefix bucket transitions hit every original threshold demand, including paths that cross the wraparound arc. The full phase law counts each arc exactly its integer length capped at the denominator. The breakpoint construction avoids scanning the full phase space and returns a positive uniform list of at most `2(n+1)` valid cuts with deletion probability at most twice the original arc weight. The checked scope uses the divisibility hypothesis and has no complete addressed-machine runtime claim.

### Rational cycle families from the original graph frame

`RationalWeightedCycleFamily` covers any nonnegative rational weights on a nonempty directed cycle. Below total weight one it returns the empty cut. Otherwise it multiplies by the ceiling of the total divided by the original total, clears denominators and uses the aligned prefix construction. All of the at most `2(n+1)` slots hit the original threshold demands, and the ideal uniform marginal is at most four times the original arc weight. `RationalWeightedCycleWire` checks the ordered cycle in the original graph-only frame. The bounded fair-tape draw preserves the exact unread suffix and gives an unconditional marginal at most eight times the original arc weight, with the extra factor covering the fallback draw. The constructor and the literal entry have no complete addressed-machine bit-time bound.

### Recorded work for the aligned cycle family

`MeasuredWeightedCycleFamily.family_value` identifies the full ordered list emitted from supplied binary integer cycle weights and a positive period with the reference short list. Its retained prefix table supplies both the remainder schedule and the quotient-based bucket transitions. `family_paid` bounds the recorded prefix sum, division, scheduling, shifted bucket and edge comparison work in terms of the cycle size and input word width. Divisibility of the total integer weight by the period supplies the cut validity and ideal marginal theorems for the aligned case. Rational normalization and the remaining host structural operations require their separate ledgers.

### Recorded compact packing and construction for rational cycles

`RationalCycleIntegerPacking.pack_sound` proves that summing the cleared lengths yields a common period for all normalized arc weights. The compact pack preserves the rational scaling and alignment exactly. `MachineRationalCyclePacking.pack_value` uses addressed word product, natural division, prefix sum and comparison to produce precisely the compact pack from the decoded rational fields. `pack_bounds` bounds the recorded operations and the sizes of the emitted words by the number of arcs and the maximum stored field width. `AddressedRationalCycleFamily.family_paid` composes that ledger with addressed phase scheduling and emission. `family_sound` gives a positive list of at most `2(n+1)` cuts that hit the original demands on a nonempty ordered cycle and give an ideal marginal at most four times the original edge weight. The cost begins at the supplied binary rational fields. Graph framing, the literal tape draw and host layout are outside this bound.

### Recorded compact sampler from the literal cycle frame

`AddressedRationalCycleWire.draw` reads the original graph-only frame, admits a nonempty cycle in cyclic vertex order, and constructs its compact uniform family from the original nonnegative rational fields. It uses the measured default sampler and writes the literal selected cut and unread bits. `draw_enough` proves the exact suffix and original-demand cut guarantee for tape at least as long as the specified budget. `draw_fair_marginal` bounds the unconditional edge probability on fair tapes of that budget by eight times the original edge weight, including the default draw. `draw_paid` composes the recorded parser, arithmetic, preparation, sampling and frame costs from the literal input. Shape scanning and layout retain the stated host operation charges. This bound does not assert a single addressed-machine execution or an unrestricted graph result.

### Checked mask reads in the general exact fallback inventory

`MachineCheckedCorridorMask` checks addressed reads of the packed mask in feasibility, single-arc restoration and construction of the restored mask. `MachineCheckedFallbackInventory.build_masks` returns exactly the prior ordered positive-support minimal masks for the original demands. `MachineCheckedInventoryFactorSearch.run_same` preserves the factor, number of trials and trial work. `run_setup_paid` bounds the added inventory work. Both original fallback construction branches use this inventory in `MachineCheckedInventoryFallback.drawSource`. Lean proves the full optional frame and unread tape match the original guarded literal result. The recorded work bound includes the exhaustive inventory and the prior host preparation and history bounds. It does not assert efficient general factor computation or complete addressed-machine bit time.

### Checked original arc and zero-support reads before mask materialization

`MachineCheckedInventoryArcScan.scan_value` checks the actual adjacency and saved zero flags through binary matrix reads and preserves the ordered eligible arcs. `buildUsingFlags` passes that same list to the exhaustive cut inventory. Under the original saved flag invariant, the mask list, factor, trial work, cut order and complete literal output agree with the prior reference. The recorded bound includes the checked scan and reached mask work. The fixture checks a direct excluded arc that blocks every allowed cut, and the factor-path fixtures retain their earlier 43 and 31 ordered cuts. Structural layout and the exponential inventory bound remain explicit.

### One addressed position for mask updates

`MachineCheckedMaskEnumeration.enumerate_value` preserves the exact ordered packed subset list while reusing a single checked address per inclusion level. The addressed restoration branch uses its one checked position to test and clear the selected arc. The ledger bounds that position computation and reserves a complete vector copy for each stored update. Address computation, copying and mask feasibility remain distinct charges. The ordinary routed fixture retains 43 ordered cuts and the processed route retains 31. The exhaustive inventory and host layout obligations remain explicit.

The [checked pruned inventory](verification/CHECKED_PRUNED_INVENTORY_20261211.md)
skips an entire candidate branch when its largest completion fails the
monotone original demand test. Inclusion reuses an already accepted
completion. The addressed implementation and restoration filter preserve
the exact ordered minimal inventory and therefore the typed and literal
reference results. The recorded bound remains exponential in general.

[Feasible prefix pruning](verification/MINIMAL_PREFIX_INVENTORY_20261211.md)
also skips strict supersets of an already feasible selected prefix. The last
edge reuses both known check values. The checker certifies the same ordered
minimal mask inventory and a recorded-work bound with exponential worst case.

[Price-dependent deletion at the original factor](verification/TUNED_THINNING_FAMILY_20261211.md)
proves a uniform family at the tuned horizon and marginal `40 a w(e)`
when `2M+aW ≤ a²mW` for the actual arc count `M`, original factor `a`
and positive multiplier `m`. The adaptive multiplier is bounded by
`2+2M/(a²W)` when `W ≥ 1`. The proof also gives an explicit
radius for an additive increase in `efg`. The unrestricted dense
vertex-near-linear horizon and complete machine obligations remain open.

[The checked cycle-first factor route](verification/CHECKED_UNIFORM_CYCLE_FIRST_FACTOR_20261211.md)
uses addressed graph and fraction checks before applying the exact
uniform-cycle scalar formula. Other literal graphs keep the checked
exact inventory search. The ordinary sampler fallback uses the same
dispatch and preserves the full reference result and unread tape.

[Weighted-cycle routing](verification/WEIGHTED_CYCLE_ROUTING_20261211.md)
checks an exact factor on rational cycles with a certified hop-count band
and provides a cycle-first literal sampler for every ordered rational
cycle. Both paths return the paired wire.
On noncycles the decoded cut and suffix match the original sampler.
The recorded clock and remaining unrestricted obligations are distinguished.

[Positive-weight thinning support](verification/POSITIVE_THINNING_FAMILY_20261211.md)
strengthens the tuned family at marginal `40 a w(e)`. The adaptive multiplier
uses only the number of positively weighted actual arcs. A sharper fixed
multiplier test counts only arcs that survive reweighting. Both results keep
the original total, marginal factor, and demands.

[Cardinality LP for rational cycles](verification/CYCLE_CARDINALITY_LP_20261211.md)
gives a quadratic-variable, cubic-row exact factor system for every ordered
weighted directed cycle. The literal decision is equivalent to the least
integer instance factor. The checked elimination can still have
superpolynomial runtime.

[Shortest demanded cycle intervals](verification/CYCLE_CARDINALITY_LP_20261211.md#shortest-demand-rows)
give a quadratic-row LP at the literal exact-factor entry. Only the shortest
threshold-reaching cyclic interval at each start is needed in each cut
cardinality class. Lean checks the equivalence to the full reference system.

[Tuned thinning after retaining demand paths](verification/TUNED_RETAINED_DEMANDS_20261211.md)
uses the positive support of the residual demand-path graph to set the
multiplier. The precision, horizon parameter and marginal factor use the
original total. All cuts meet the original demands.

[Supplied cycle factor certificates](verification/CYCLE_FACTOR_CERTIFICATES_20261211.md)
check a feasible table and an infeasibility combination at the preceding
integer. A successful check returns the exact least factor for the
recognized ordered rational directed cycle.

[Cycle factor certificate completeness](verification/CYCLE_CERTIFICATE_COMPLETENESS_20261211.md)
proves that the exact least factor on every recognized ordered rational cycle
has witnesses accepted by the checker. Its underlying infeasibility
certificate theorem applies to any finite rational affine system.

[General rational upper factor certificates](verification/GENERAL_UPPER_FACTOR_CERTIFICATE_20261212.md)
give a supplied and checked rational distribution on at most `n²+1`
original-demand cuts. All marginals retain the exact proposed upper
factor. Lean proves soundness and certificate existence on any rational
digraph.

[Bounded draw from a compact rational witness](verification/COMPACT_WEIGHTED_UPPER_DRAW_20261212.md)
proves that each valid upper factor has an accepted certificate with at
most one more cut than the number of actual arcs. The bounded draw samples
a supplied accepted certificate. Each event has probability equal to its
witness mass times the ticket acceptance probability, with explicit finite
failure and random-bit bounds.

[Measured binary weighted ticket drawing](verification/BINARY_WEIGHTED_TICKET_DRAW_20261212.md)
packs supplied stored rational masses with explicit binary arithmetic and
uses one record per supplied label–mass pair. It refines the integer weighted selection on the
checked literal ticket, preserves the unread tape suffix and bounds the
recorded work. The input certification and full host bit-time scopes
remain separate.

[The guarded binary certificate law](verification/BINARY_WEIGHTED_CERTIFICATE_LAW_20261212.md)
checks the supplied upper-factor certificate and the exact stored data under
its label interpretation. For a sufficiently long uniform literal tape,
the resulting cut law equals the certified rational cut law, including the
no-cut outcome. The work bound still covers the stored-ticket components.

[General rational least-factor certificates](verification/GENERAL_FACTOR_REFUTATION_20261212.md)
check an upper-factor witness and a branching rational refutation of the
predecessor on the original graph. Lean proves soundness and existence of
an accepted certificate for every rational instance. The refutation depth
is bounded by the actual arc count, with potentially exponentially many
nodes. Efficient general witness construction and complete bit time remain
open.

[Executable lower-factor witness generation](verification/FACTOR_REFUTATION_GENERATOR_20261212.md)
builds a checked original-demand branching proof from a violating rational
price vector. The complete entry uses the existing exhaustive price solver
and returns no refutation exactly when the factor is valid. Its worst-case
computation and proof size remain potentially exponential.

[Executable rational least-factor certificates](verification/RATIONAL_LEAST_FACTOR_BUILDER_20261212.md)
start with the original rational graph and weights, compute the least
integer factor and construct checked upper and lower witnesses. The exact
upper witness uses at most one plus the actual arc count. The construction
remains exhaustive in general.

[Literal drawing from a computed least-factor certificate](verification/RATIONAL_LEAST_FACTOR_LITERAL_DRAW_20261212.md)
starts from the original rational graph and weights. Every returned cut
meets the original demands on any literal tape. On a sufficiently long fair
tape the cut and no-cut law agrees with the certified rational law at the
computed factor and obeys the original-total marginal bound. The
construction is exhaustive in general and realizes a nonuniform law.

[Positive minimal supports and incremental search](verification/POSITIVE_UPPER_SUPPORT_20261212.md)
retain the exact original-demand and marginal guarantees while checking
only positive-arc minimal cuts in the upper certificate. The executable
traverses support tuples depth first. The complete search remains
exhaustive in general.

[Finite tape and rejection bounds](verification/LITERAL_CERTIFICATE_LIMITS_20261212.md)
show that the original-input exact sampler returns a valid cut with
probability at least one minus two to the negative trial count on the
sufficient uniform tape. The bit bound is in terms of the number of actual
arcs, the stored certificate mass widths and the trial count.

[Recorded binary certificate and ticket work](verification/BINARY_CERTIFICATE_GUARD_20261212.md)
gives an equivalent scalar checker for stored masses with an explicit
arithmetic budget. The original-demand checks and host structures have
separate costs. The ticket proof bounds recorded packing, rejection and
selection using certificate support and stored bit widths.

[The recorded original-input certificate draw](verification/RECORDED_ORIGINAL_CERTIFICATE_DRAW_20261212.md)
uses the equivalent binary scalar gate and the stored ticket sampler.
Lean proves equality with the original executable cut/no-cut result on
every tape, preserves the unread suffix, and bounds the recorded work of
the two included stages. Certificate generation and full structural
machine costs remain open as efficiency obligations.

[Constrained marginal supports](verification/CONSTRAINING_SUPPORT_20261212.md)
bound an exact rational certificate by the number of constraining positive
arcs plus one. The separate uniform search uses doubled caps at a supplied
valid factor or the computed least instance factor. A vertex-sized
constraining count suffices for a vertex-sized uniform list. General
computation and the unrestricted dense uniform horizon remain open.

[Inclusion-minimal uniform search](verification/PRUNED_CONSTRAINING_UNIFORM_20261212.md)
restricts the positive-constraint search to minimal eligible original-demand
cuts. It preserves the earlier horizon and marginal upper bounds and
specializes to the universal factor at the original total weight.

[Uniform search by constraining counts](verification/COUNTED_CONSTRAINING_UNIFORM_20261212.md)
merges histories with the same counts on constraining arcs. At a supplied
valid factor it verifies the same uniform horizon, original demands and
marginal upper bounds, with a bound on candidate extensions.

[Original-input uniform draw](verification/COUNTED_UNIFORM_WIRE_20261212.md)
decodes the rational graph, computes the least instance factor and samples
the constraining-count uniform family from literal bits. It verifies the
exact unread tape, rejection law and doubled marginal caps at the paper's
original total-weight factor. The encoded explicit-demand list is empty.

[Recorded count-state compression](verification/RECORDED_CONSTRAINING_COUNTS_20261212.md)
bounds the binary key-count and key-comparison fee at reached horizons.
The search retains the supplied-factor uniform horizon and original marginal
upper bounds. The broader machine-runtime obligations remain open.

[Recorded upper-certificate checks](verification/MEASURED_UPPER_CERTIFICATE_GUARD_20261212.md)
combine original-demand preparation, incidence reads and packed residual
reachability with scalar caps and the literal sampler. The certificate
check is equivalent to the rational checker, and Lean proves the same cut
outcome and exact unread tape on the original-input entry.

[Recorded least-factor verification](verification/MEASURED_FACTOR_REFUTATION_20261212.md)
joins the stored upper certificate to a charged checker for its supplied
predecessor tree. Lean verifies the exact instance factor on acceptance and
bounds recorded work in the size of the explicit certificate.

[Literal predecessor trees](verification/REFUTATION_TREE_WIRE_20261212.md)
provide a canonical prefix parser for the checked lower proof. The
combined verifier retains the exact suffix and bounds its recorded
certificate fee by the supplied dimensions, widths, and tree input size.

[Literal least-factor certificates](verification/LEAST_FACTOR_CERTIFICATE_WIRE_20261212.md)
generate a binary upper certificate for every decoded original rational
graph and a predecessor refutation for every positive least factor. For a
zero factor, the wire carries a placeholder tree. The binary verifier
certifies the least factor, retains the unread suffix, and records framing
and verification costs in their stated models. General certificate synthesis
still uses exhaustive search.

[Recorded predecessor-tree parsing](verification/PAID_REFUTATION_TREE_PARSER_20261212.md)
bounds reached syntax reads and binary label comparisons, including on
malformed inputs. The measured certificate entry combines graph and table
framing with those parser charges and preserves the existing result.

[Certificate source-bit bounds](verification/CERTIFICATE_SOURCE_BOUNDS_20261212.md)
derive scalar widths and record and node counts from actual wire lengths.
They bound the sum of recorded framing and checker fees for either outcome
of a well-framed supplied certificate.

[Recorded certificate assembly](verification/CERTIFICATE_ASSEMBLY_FEES_20261212.md)
pays the declared factor decode, cut-mask and rational-field reads, and
packet assembly. It composes these fees with the previous framing and
checker bounds, and preserves the current outcome and unread suffix.

[Certificate fee polynomial](verification/CERTIFICATE_RECORDED_POLYNOMIAL_20261212.md)
bounds the recorded costs for arbitrary graph and certificate bit lists
with one polynomial in their total input size. This includes the fees
reached before syntax rejection as well as complete verification.

[Direct upper mask verification](verification/PACKED_UPPER_CERTIFICATE_20261212.md)
reads decoded packed upper masks for cut incidence, demand checking and
marginal selection. It preserves decisions and unread suffixes and
extends the uniform polynomial bound on modeled verification fees.

[Packed predecessor certificate verification](verification/PACKED_PREDECESSOR_CERTIFICATE_20261212.md)
replaces lower-tree edge-set operations with recorded scans and mask edits.
It preserves the verification result and suffix and bounds the new
modeled fees together with the earlier framing and checking fees.

[Checked upper mask addresses](verification/CHECKED_UPPER_MASK_ADDRESSES_20261212.md)
uses machine-computed row-major addresses to read stored upper masks.
Lean proves the same decision and suffix with a polynomial for the
combined recorded costs, including the new address arithmetic.

[Concentrated-weight uniform families](verification/CONCENTRATED_WEIGHT_CORE_20261212.md)
use a core of actual arcs carrying at least three quarters of the
original budget. At the original factor and marginal allowance 72,
the tuned horizon is controlled by the size of that core. A core of
size at most the squared factor times budget gives multiplier at
most seven.

[Physical certificate mask reads](verification/PHYSICAL_CERTIFICATE_MASK_READS_20261212.md)
verify the trie installation and addressed gather for a decoded mask,
including its literal unread input and a polynomial bound on the
subroutine's recorded operations.

[Reusable addressed mask storage](verification/PREPARED_CERTIFICATE_MASK_READS_20261212.md)
separates one mask installation from the addressed reads on the
prepared heap and pays for each phase.

[Native cache reuse](verification/CACHED_CERTIFICATE_MASK_READS_20261212.md)
keeps one native cache between addressed reads on a prepared mask and
proves equality to the prepared reference path.

[Recorded certificate cache installation](verification/METERED_CERTIFICATE_CACHE_20261212.md)
charges one cache build by the reference append costs. The cached state
and subsequent addressed reads agree with the earlier cache route.

[Physical upper checks on the literal certificate](verification/PHYSICAL_UPPER_CERTIFICATE_WIRE_20261212.md)
install each supplied upper mask once, read the flags from the addressed
heap and use them in the ordinary upper checks. The complete wire has
the same decision and unread suffix and retains a polynomial modeled bound.

[Addressed predecessor prices on the literal certificate](verification/ADDRESSED_REFUTATION_PRICES_20261212.md)
prepare two retained caches only when the predecessor check runs. The actual
price limit and reached expense tests read the original binary words, and
the entire input route retains the decision, suffix and polynomial modeled bound.

[Physical predecessor masks](verification/PHYSICAL_REFUTATION_MASKS_20261212.md)
reuses addressed stores for the required and allowed masks, charges reached
edits and preserves the full literal verifier decision and unread suffix.


[Addressed original graph lengths](verification/ADDRESSED_CERTIFICATE_WEIGHTS_20261212.md)
reuses the same addressed cache in both certificate phases and preserves
the literal verifier result and suffix with a source-length fee polynomial.


[Shared addressed distances](verification/ADDRESSED_CERTIFICATE_DISTANCES_20261212.md)
uses actual addressed length reads in reached weighted distance extensions and
shares the verified threshold demands between the two certificate phases.


[Direct graph weight installation](verification/FLAT_CERTIFICATE_GRAPH_20261212.md)
uses the decoder's original flat rational fields and preserves the entire
shared-distance verifier outcome with no increase in recorded fees.


[Addressed certificate masses](verification/ADDRESSED_CERTIFICATE_MASSES_20261212.md)
reads the original fraction fields for normalization and reached upper
marginals, with preserved literal outcomes and a source polynomial for recorded work.


[Addressed original arc tests](verification/ADDRESSED_GRAPH_RELAXATION_20261212.md)
uses the cached graph mask for reached distance relaxations, with unchanged
binary distance rows and literal certificate outcomes.


[Shared original graph mask](verification/SHARED_ADJACENCY_CERTIFICATE_20261212.md)
reuses one addressed graph mask between distance relaxation and the
reached predecessor price selection and initial allowed state.


[Direct upper graph and support flags](verification/CACHED_UPPER_CLOSURE_20261212.md)
uses the existing addressed stores for incidence and residual construction
while preserving the addressed closure and the literal verifier outcome.


[Direct predecessor closure](verification/DIRECT_PREDECESSOR_CLOSURE_20261212.md)
feeds the original and current allowed addressed flags directly to reached
impossibility leaves, with the same literal verdict and recorded-work bound.


[Capped weight condition](verification/CAPPED_WEIGHT_THINNING_20261212.md)
gives the original-budget tuned edge family when the weighted sum of
capped shares covers the budget excess and the possible expensive-edge loss.


[Capped weight test on retained paths](verification/CAPPED_RESIDUAL_THINNING_20261212.md)
applies the test to the graph remaining after paid heavy arcs and
original-demand path restriction. Both the tuned horizon and the factor
use the original total.


[Threshold path quota example](verification/CAPPED_WEIGHT_PATH_EXAMPLE_20261212.md)
realizes the capped condition and failure of the older sufficient
quota test at the original unit budget, with a nonempty original demand
path and all arcs retained.


[Retained final closure reads](verification/RETAINED_FINAL_CERTIFICATE_CLOSURE_20261212.md)
reuse the prepared closure matrix in the ordered certificate demand
checks while preserving the Boolean decision and recorded fee exactly.


[Early upper incidence refusal](verification/LAZY_UPPER_INCIDENCE_20261212.md)
skips residual closure on a foreign arc, preserving the literal factor,
decision and suffix and the existing recorded-work bound.


[Streamed upper incidence](verification/STREAMED_UPPER_INCIDENCE_20261212.md)
accumulates the same row-major incidence decision and recorded fee
without constructing the intermediate lists of observations.


[Tail ordered demand checks](verification/TAIL_ORDERED_CERTIFICATE_DEMANDS_20261212.md)
accumulate the fees of the reached demands and return at the same
first failure with the exact same result and charge.


[Quadratic retained weight test](verification/QUADRATIC_RESIDUAL_THINNING_20261212.md)
uses the sum, maximum, and square sum of the reweighted retained arcs
to certify the original-budget uniform family.


[Rational corridor guard](verification/RATIONAL_QUADRATIC_CORRIDOR_20261212.md)
computes a safe residual corridor from the original demands and checks
its quadratic weight condition at a supplied exact factor.


[Literal rational quadratic draw](verification/RATIONAL_QUADRATIC_WIRE_20261212.md)
computes the exact original factor, verifies the retained rational
condition, constructs the finite cut family and draws from its
literal fair-tape distribution when the guard admits the input.


[Clipped quadratic corridor](verification/CLIPPED_QUADRATIC_CORRIDOR_20261212.md)
extends the rational original-budget guard to a retained clipping
threshold. The graph wire returns the verified cut list on acceptance,
and a threshold optimality lemma characterizes an upper-tail crossing.


[Sorted clipped weight test](verification/SORTED_CLIPPED_QUADRATIC_20261212.md)
proves the same guard decision with a single exact rational scan
after sorting, and bounds the counted threshold comparisons.


[Path mass for clipped thinning](verification/PATH_MASS_CLIPPED_THINNING_20261212.md)
proves an original-budget family under a scalar budget and factor
condition without a restriction on the number of arcs.


[Positive support on a retained demand path](verification/POSITIVE_PATH_MASS_20261212.md)
uses the positive reweighted arcs of one surviving path in the scalar
condition for the original-budget uniform family.


[Completeness of retained clipping thresholds](verification/CLIPPED_THRESHOLD_COMPLETENESS_20261212.md)
shows that any valid rational threshold admits a witness among the
retained weights under the unit-budget and positive-factor premises.


[Positive path support and literal guard acceptance](verification/POSITIVE_PATH_WIRE_ACCEPTANCE_20261212.md)
connects the scalar path condition to the conservative rational
corridor and the existing graph-only cut-list wire.


[Executable positive-support condition](verification/POSITIVE_SUPPORT_SEARCH_20261212.md)
checks the path premise by minimum integer distance with zero or one
charge per reweighted arc and connects successful inputs to the
canonical clipped cut list.


[Automatic support span](verification/AUTOMATIC_POSITIVE_SUPPORT_20261212.md)
computes the exact maximal admissible span and proves that its
single check covers all admissible supplied spans.


[Optimized positive-support condition](verification/OPTIMAL_POSITIVE_SUPPORT_20261212.md)
improves the sufficient scalar bound, checks an actual unit-budget
path with the optimized guard, and proves acceptance of the clipped guard.


[Cached positive-support flags](verification/CACHED_POSITIVE_SUPPORT_20261212.md)
uses one raw numerator scan per stored arc cost and proves equality
to the existing positive-support search.


[Charged positive-support search](verification/ADDRESSED_POSITIVE_SUPPORT_20261212.md)
proves Boolean agreement and a component instruction budget for
supplied original and reweighted corridor weights.


[Charged optimized support span](verification/ADDRESSED_OPTIMAL_SPAN_20261212.md)
verifies the binary evaluation, output width and scalar charge of
the optimized path allowance from the supplied total and factor.


[Charged optimized support search](verification/ADDRESSED_OPTIMAL_SUPPORT_SEARCH_20261212.md)
connects the binary cap to the stored-distance search and proves the
modeled combined charge for supplied weights.


[Charged tunable support mask](verification/ADDRESSED_TUNABLE_SUPPORT_SEARCH_20261212.md)
uses the original encoded weights to derive the positive support and
proves the same guarded decision without constructing the scaled fractions.


[Charged light graph](verification/ADDRESSED_QUADRATIC_LIGHT_GRAPH_20261212.md)
verifies the paid-arc threshold and modeled preparation charge
for the quadratic corridor.


[Charged Boolean corridor products](verification/ADDRESSED_DEMAND_CORRIDOR_PRODUCT_20261212.md)
prove equality and the modeled charge of the corridor from supplied
reachability and threshold demand tables.


[Charged quadratic corridor preparation](verification/ADDRESSED_QUADRATIC_CORRIDOR_20261212.md)
derives both masks from stored distance columns and verifies the combined
corridor preparation and optimized support-search charge.


[Charged optimized graph guard](verification/ADDRESSED_QUADRATIC_GRAPH_SEARCH_20261212.md)
derives the exact original total from graph fields, discharges the scalar
conditions and verifies the recorded cost of the full Boolean guard.


[Charged literal optimized guard](verification/ADDRESSED_QUADRATIC_GUARD_WIRE_20261212.md)
accounts for parsing and the optimized Boolean guard, with a conditional
agreement theorem for the existing verified cut list.


[Charged Boolean light closure](verification/ADDRESSED_REFLEXIVE_CORRIDOR_20261212.md)
verifies an alternative light-reachability stage in the quadratic corridor
and preserves the full optimized support-search decision.

[Shared addressed distance reads](verification/STORED_DISTANCE_READ_CACHE_20261212.md)
preserve the exact distance table and ledger while sharing compiled reads.
The full charged guard is exercised by the 41-arc unit-budget fixture.


[Boolean reachability in the charged literal graph guard](verification/ADDRESSED_REFLEXIVE_GUARD_WIRE_20261212.md)
preserves the complete optional decision on every source frame. The
recorded guard budget uses separate addressed rows to compute Boolean
light-graph closure.


[Source-length polynomial for the recorded literal guard](verification/ADDRESSED_QUADRATIC_GUARD_SOURCE_POLYNOMIAL_20261212.md)
bounds the reached model fees on every input by a fixed polynomial
in the combined graph-frame, factor and multiplier lengths.


[Clipped corridor rounding at a supplied upper factor](verification/CLIPPED_CORRIDOR_SUPPLIED_UPPER_FACTOR_20261212.md)
retains the verified cut-list horizon and marginal 40a times the original
edge weight on acceptance under efg(n, W) ≤ a ≤ n.


[Clipped corridor rounding with a supplied priced-cut oracle](verification/CLIPPED_CORRIDOR_SUPPLIED_PRICED_ORACLE_20261212.md)
preserves the same horizon and marginal bound under the displayed
oracle contract. The fee-tracking variant preserves the list for
the supplied choices and bounds the total oracle fees.


[Checked priced-cut oracle on the literal corridor](verification/CHECKED_CORRIDOR_PRICED_ORACLE_WIRE_20261212.md)
composes the literal guard with validation of every reached proposal.
Accepted families satisfy the original-demand guarantee under the
supplied upper bound, and the recorded fee includes reached refusals.


[Widths of the reached priced-cut queries](verification/CHECKED_CORRIDOR_QUERY_WIDTH_20261212.md)
bounds the rational oracle input fields before pricing, including
the penalty on zero-weight coordinates. The recorded fee proof
uses a cap on those bounded vectors.


[Query widths derived from the literal frame](verification/CHECKED_LITERAL_QUERY_WIDTH_20261212.md)
carry the parsed widths through the reweighting and the checked
rounds. The reported oracle fee bound only needs the resulting
range of reached query words.

[Searching for a validated family without the universal factor](verification/CHECKED_FACTOR_SCAN_20261212.md)
proves correctness on success from the reached proposal checks. The scan
tries positive parameters in order and retains fees for rejected trials.
The exhaustive version returns a family for positive dimension.
Soundness on return uses a positive multiplier. Its original-factor
guarantee requires n ≥ 2, positive multiplier, original total W ≥ 1,
and acceptance by the clipped guard at efg(n,W).

[Charging reached corridor proposals](verification/MEASURED_CHECKED_CORRIDOR_20261212.md)
combines shared demand preparation, a stored proposal mask, incidence
and residual checks, and a binary price comparison. The fee proof
includes the first refusal and uses bounded reached query words.

[A total scan on the literal graph frame](verification/MEASURED_CHECKED_FACTOR_WIRE_20261212.md)
returns a family on every parsed positive dimension and positive multiplier,
even if every supplied suggestion fails. A threshold cut guarantees success
by max(1, ceil((n−1)/5)). The original-factor guarantee requires n ≥ 2,
m > 0, W ≥ 1, the clipped test at efg(n,W) and the priced-cut contract.

[A polynomial for the checked scan](verification/MEASURED_FACTOR_BUDGET_20261212.md) bounds the recorded ledger in graph frame length, numeric multiplier and proposal fee cap. With the empty proposal and multiplier one this gives a bound in frame length alone. Full addressed bit time and an original-factor guarantee for arbitrary proposals remain separate.

[Automatic checked family](verification/AUTOMATIC_CHECKED_FAMILY_20261212.md) takes the graph frame alone. Every parsed graph yields a nonempty family with original-demand validity and marginal at most 40 efg(n,W) w(e). The automatic multiplier uses total weight and positive support. Its recorded charges are polynomial in frame length. Exhaustive search may take exponential time and the general horizon can exceed vertex-near-linear size.

[The graph-only bit sampler](verification/AUTOMATIC_CHECKED_DRAW_20261212.md) decodes every sufficiently long tape to a valid original cut and the exact unread suffix. For a fair tape of the prescribed length the marginal is at most 80 efg(n,W) w(e), including the default. The recorded charge polynomial now includes the sampler and mask writer. The exhaustive solver and the dense horizon limitations remain.

[Retained binary prices](verification/MEASURED_BINARY_CORRIDOR_TRIAL_20261212.md) compute gains, penalties and adaptive updates for the checked trial. They preserve the full optional cut list and prior fees, while charging the new price work through a successful or refused run. This is a measured arithmetic bound. Host operations and actual proposal costs still need a complete machine analysis.

[The automatic sampler with binary prices](verification/AUTOMATIC_BINARY_DRAW_20261212.md) shares the graph after one parse and computes measured price rows throughout the scan. Every source and tape yields exactly the prior optional output. The recorded charge polynomial includes price updates. Exhaustive search, host conversions, full machine time and the general dense horizon remain separate.

[Binary parameter selection](verification/MEASURED_AUTOMATIC_PARAMETERS_20261212.md) charges the mass and support computation and the automatic multiplier in the fair-tape sampler. Every source and tape preserves the exact optional output. The charge increases by precisely one parameter pass per parsed frame. The polynomial bounds modeled charges and leaves exhaustive search and full machine time open.

[A measured search inside the graph-only sampler](verification/MEASURED_SEARCH_DRAW_20261212.md) replaces the unit fee for the exact solver with a shared plan, binary price rows and charged masked tree traversals. The entire optional result is unchanged. The bound stops at the first successful parameter and includes an exponential allowance in the number of allowed corridor arcs. Full machine bit time remains separate.

[The reached search bound](verification/MEASURED_SEARCH_BUDGET_20261212.md) gives P(L) + 2^h Q(L) for fixed polynomials and literal input length L. On active inputs h is one plus the largest reached corridor candidate count, and h ≤ L. The recorded bound is polynomial for logarithmic reached corridors. Unrestricted efficient search and complete physical time remain open.

[Pruning the adaptive search](verification/POSITIVE_PRICE_PRUNING_20261212.md) removes zero-weight residual arcs before branching. Validation and all accepted cuts agree with full search even when refused suggestions differ. The charged sampler keeps the exact optional output and fair-tape marginal. Its tree allowance is still exponential in the remaining candidate count.

[An input bound for the pruned draw](verification/POSITIVE_SEARCH_BOUND_20261212.md) gives P(L) + 2^(S+1) Q(L) where S counts actual arcs with original weight strictly between 0 and 1/40. Logarithmic S suffices for a polynomial recorded bound even on dense graphs. General bit time remains open.

The active pruned scan shares one tail-recursive frame-length counter. Its result provides both the stored field bound and the recorded length charge. [Proof and fixture scope](verification/POSITIVE_PRICE_PRUNING_20261212.md).

[Preparing the pruned search graph](verification/ROW_PREPARED_SEARCH_20261212.md) measures the original threshold flags, light graph, reflexive closure and Boolean products once per reached trial. The new draw keeps the exact optional result and adds a source-polynomial preparation fee. Its general search allowance remains exponential.

[Binary trial controls and horizon](verification/MEASURED_FACTOR_ROUNDS_20261212.md) compute the precision, normalized clipped weight table, residual mass and exact round count in each reached trial. Their recorded charges have a source-polynomial bound. Full physical time and an efficient unrestricted search remain open.

[Deferred mask construction](verification/SELECTED_RESIDUAL_MASK_20261212.md) keeps the paid mask alongside the residual family through first success. DeferredLiftDraw.draw merges the selected entry only. Its encoded result agrees on every frame and tape, including the default and every short prefix. It retains the original-demand marginal bound and adds a polynomial allowance to the recorded fees.

[Forward binary scan](verification/FORWARD_FACTOR_SCAN_20261212.md) preserves the first accepted family, emitted mask and tape suffix. The control fee uses the width of the upper limit and the actual count of attempted trials, with an explicit formula even on complete refusal.

[Vertex discounts](verification/VERTEX_DISCOUNTS_20261212.md) preserve all original threshold demands. When the adjusted total fits the original budget, the vertex-near-linear uniform family has marginal at most 8 efg(n,W) w(e). The uniform discount test weakly improves ordinary capped doubling and has an exact rational decision procedure. The unrestricted mass condition remains open.

[Directional allowances](verification/POTENTIAL_DISCOUNTS_20261212.md) use endpoint potentials to certify the same original-budget near-linear family. A rational check accepts a denser-weight example that fails the uniform discount. The theorem is conditional on the potential inequalities and total adjusted mass.

[Automatic directional search](verification/DISTANCE_DISCOUNTS_20261212.md) tests the flat discount, then tries each root of one auxiliary distance table. Each rooted height satisfies the local and endpoint inequalities and is pointwise greatest in the unit interval for that root. The original-factor near-linear conclusion requires a successful adjusted-mass check.

[Factor-free construction after a successful discount search](verification/DISCOUNT_FAMILY_20261212.md) gives a computable list for positive n with at most edgeRounds(2n,W) entries and marginals at most 8 efg(n,W) w(e). The original budget is used throughout. Exact pricing can take exponential work and the automatic discount test can decline.

[Comparing against all short lists](verification/SHORT_COMPETITOR_20261212.md) gives a single factor-free rational program. At T ≥ n and T > 0 it approximates any feasible integer loss at length T within factor four, with O(T log(2T)) output slots and at most bitLength(n) trials. It gives coefficient 8 at the original budget for T covering the constrained arc count plus one, always for T = n²+1. A trial may still use exponential pricing.

[Joint short list and finite fair draw](verification/JOINT_SHORT_LIST_20261212.md) constructs one uniform list with O(n log(2n)) entries for n > 0. The clipped preprocessed budget gives coefficient 8 for uniform entries and 16 for finite fair tapes. A successful discount, a verified observed score, or fewer than 2n constrained arcs gives those same coefficients at the original total. Unrestricted dense original-budget length and full bit time remain open.

[Binary list access for both graph samplers](verification/BIT_LIST_ACCESS_20261212.md) preserves the selected result and exact suffix. Its count and seek use explicit bit operations. The recorded forward-solver cost grows by at most a factor of five.

[The reported search level and forbidden mass](verification/PRICE_OBSTRUCTION_20261212.md) give a lower bound on the original factor and an explicit multiplier for a vertex-near-linear uniform family. The multiplier can grow on unrestricted dense inputs.

[Reachability reduction](verification/FORBIDDEN_REACH_20261212.md) certifies the original 8 f edge bound for the joint short list on positive-dimensional rational inputs when every forbidden arc has a return walk through forbidden arcs. This includes arbitrary density with equal-weight reverse arcs. The finite fair-tape bound is 16 f. One-way crossings can still prevent the certificate.

[Real weights and local width](verification/REAL_PRICE_FAMILY_20261212.md) give an original-budget uniform family of ceil(d n log(d n³)) + 1 cuts with loss 8 efg(n,W) for n > 0 and d ≥ 2, if strict successors under arcs with 2 efg(n,W) w(e) < 1/(d n) have width at most d at each source. Equal-weight bidirected graphs satisfy this with d = 2. Rational search needs no factor input.

[Addressed family selection](verification/STORED_FAMILY_SEEK_20261212.md) imports literal cut frames, executes a fixed 64-slot binary-index lookup and reads the selected frame from the physical heap. The resulting draw agrees on every source and tape with the forward solver, retaining validity, the original-total 80 f marginal and polynomial recorded work for logarithmic support. Search, frame preparation, counting, rejection and suffix copying remain separate from this instruction table.

[Addressed counting and draw](verification/STORED_FAMILY_COUNT_20261212.md) reads the family size and rejection fuel from a 48-slot machine. Two scans use at most 21 m + 19 b + 9 successful instructions for m rows and b binary digits of m. The rational solver uses these outputs and the addressed lookup, retaining the original 80 f fair marginal with a polynomial additive work bound. The instruction count is distinct from addressed cost.

[Single-import sampler](verification/FUSED_FAMILY_DRAW_20261212.md) uses one 169-slot program and a single packed family. The canonical count doubles as the trial spine. The addressed result preserves the chosen payload and unused tape on every successful draw and rejects exactly the same short tapes. Graph outputs retain the original 80 f fair marginal. The polynomial sampler charge is separate from general graph search and final assembly.

[From family bits to cut bytes](verification/EMITTED_FAMILY_DRAW_20261212.md) starts the 208-slot sampler with an empty logical heap. The machine reads the marked family, counts it once, draws and selects, then emits the chosen payload. One guarded event traversal joins the physical suffix. The rational graph solver keeps exact optional bytes, the original 80 f fair marginal and the recorded-work bound with a general exponential search term. Preparing the family and constructing its prefix are separate from the sampler.


### Joint bound and final output conversion

`ExactFlowCutGap.main_gaps` proves Theorems 1 and 2 together in the
least-integer convention. For every positive ε, a single constant bounds
both gaps by the smaller of n^(1/3 + ε) and n^ε √W, up to that constant.
The statement includes n = 0 and W < 1. It is a mathematical bound.

[The output program](verification/PAIRED_FRAME_20261219.md) reads the
marked result fields from an empty heap and emits the exact existing
vertex or edge frame. The addressed entry includes startup and guarded
suffix collection. The list writer has a separate measured bound.
The [compact writer](DirectedFlowCutGap/CompactTypedFrame.lean) charges
the typed field traversal and the output interpreter. The complete
bit-time bound, including physical storage, remains open.
