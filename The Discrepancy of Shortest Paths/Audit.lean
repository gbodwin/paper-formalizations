import PathDiscrepancy
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut found : NameSet := {}
  for (n, _) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let some m := mods[i.toNat]? | continue
    if !(#[`PrivacyAtOne,`TreeArcs,`CandidateMetric,`CandidateScale,`CandidateGraph,`CandidateFamily,`CandidateResult].contains m || (`PathDiscrepancy).isPrefixOf m) then continue
    count := count + 1
    found := found.insert m
    for a in ← collectAxioms n do
      unless allowed.contains a do throwError "Unapproved axiom {a} in {n}"
  for m in #[`PathDiscrepancy.Alternation,
             `PathDiscrepancy.Diagnostics,
             `PathDiscrepancy.Planar,
             `PathDiscrepancy.Shatter,
             `PathDiscrepancy.Trace,
             `PathDiscrepancy.Routes,
             `PathDiscrepancy.Upper,
             `PathDiscrepancy.Layered,
             `PathDiscrepancy.Lower,
             `PathDiscrepancy.Cover,
             `PathDiscrepancy.Coins,
             `PathDiscrepancy.Vertex,
             `PathDiscrepancy.Retained,
             `PathDiscrepancy.Ordered,
             `PathDiscrepancy.Partial,
             `PathDiscrepancy.Privacy,
             `PathDiscrepancy.Maximum,
             `PathDiscrepancy.Counting,
             `PathDiscrepancy.Projection,
             `PathDiscrepancy.SplitCost,
             `PathDiscrepancy.Erase,
             `PathDiscrepancy.Scale,
             `PathDiscrepancy.Queries,
             `PathDiscrepancy.DirectedSide,
             `PathDiscrepancy.Pulse,
             `PathDiscrepancy.Refine,
             `PathDiscrepancy.Connected,
             `PathDiscrepancy.Complete,
             `PathDiscrepancy.Both,
             `PathDiscrepancy.Events,
             `PathDiscrepancy.Post,
             `PathDiscrepancy.Pad,
             `PathDiscrepancy.Mechanism,
             `PathDiscrepancy.DPLower,
             `PathDiscrepancy.Prefixes,
             `PathDiscrepancy.Cross,
             `PathDiscrepancy.Budget,
             `PathDiscrepancy.Keys,
             `PathDiscrepancy.EdgeProof,
             `PathDiscrepancy.Hops,
             `PathDiscrepancy.Energy,
             `PathDiscrepancy.Crossings,
             `PathDiscrepancy.Cuts,
             `PathDiscrepancy.Ranks,
             `PathDiscrepancy.StripGraph,
             `PathDiscrepancy.Join,
             `PathDiscrepancy.Traverse,
             `PathDiscrepancy.Splice,
             `PathDiscrepancy.Suppress,
             `PathDiscrepancy.Preferred,
             `PathDiscrepancy.Subdivide,
             `PathDiscrepancy.Transfer,
             `PathDiscrepancy.Straight,
             `PathDiscrepancy.Place,
             `PathDiscrepancy.PlanarLower,
             `PathDiscrepancy.PlanarRate,
             `PathDiscrepancy.Spectrum,
             `PathDiscrepancy.Normalized,
             `PathDiscrepancy.Lattice,
             `PathDiscrepancy.Rooted,
             `PathDiscrepancy.TreeColor,
             `PathDiscrepancy.Geodesic,
             `PathDiscrepancy.Intervals,
             `PathDiscrepancy.Graphs,
             `PathDiscrepancy.Acyclic,
             `PathDiscrepancy.GridFamily,
             `PathDiscrepancy.GridConnect,
             `PathDiscrepancy.CrossConnect,
             `PathDiscrepancy.Domain,
             `PathDiscrepancy.Dyadic,
             `PathDiscrepancy.Alignment,
             `PathDiscrepancy.Tables,
             `PathDiscrepancy.Board,
             `PathDiscrepancy.Slabs,
             `PathDiscrepancy.Seams,
             `PathDiscrepancy.SplitPlane,
             `PathDiscrepancy.PlanarTables,
             `PathDiscrepancy.Raw,
             `PathDiscrepancy.Shortcuts,
             `PathDiscrepancy.Deletion,
             `PathDiscrepancy.DeletingRate,
             `PathDiscrepancy.OrdinaryBound,
             `PathDiscrepancy.Ladder,
             `PathDiscrepancy.LadderRows,
             `PathDiscrepancy.Hadamard,
             `PathDiscrepancy.Stretch,
             `PathDiscrepancy.TreeLower,
             `PathDiscrepancy.Sylvester,
             `PathDiscrepancy.LadderRate,
             `PathDiscrepancy.Junction,
             `PathDiscrepancy.Bypass,
             `PathDiscrepancy.Contract,
             `PathDiscrepancy.CutScope,
             `PathDiscrepancy.FullLayers,
             `PathDiscrepancy.WitnessLayers,
             `PathDiscrepancy.FairSigns,
             `PathDiscrepancy.Paint,
             `PathDiscrepancy.PrefixRun,
             `PathDiscrepancy.RunCover,
             `PathDiscrepancy.IntervalGap,
             `PathDiscrepancy.NoRepeats,
             `PathDiscrepancy.Palette,
             `PathDiscrepancy.PaletteSum,
             `PathDiscrepancy.ColorTrials,
             `PathDiscrepancy.Trials,
             `PathDiscrepancy.ClassRows,
             `PathDiscrepancy.Gamma,
             `PathDiscrepancy.ThreeClasses,
             `PathDiscrepancy.Obstruction,
             `PathDiscrepancy.PrivacyGrid,
             `PathDiscrepancy.PrivateRate,
             `PathDiscrepancy.PrivateFamily,
             `PathDiscrepancy.Pieces,
             `PathDiscrepancy.EdgeEvents,
             `PathDiscrepancy.ExactRows,
             `PathDiscrepancy.PathCounts,
             `PathDiscrepancy.PairedGraphs,
             `PathDiscrepancy.SelectRows,
             `PathDiscrepancy.Induced,
             `PathDiscrepancy.SixTen,
             `PathDiscrepancy.BinaryWalks,
             `PathDiscrepancy.BinaryMass,
             `PathDiscrepancy.SelectedMass,
             `PathDiscrepancy.Rails,
             `PathDiscrepancy.LineLayout,
             `PathDiscrepancy.Slots,
             `PathDiscrepancy.FiniteDrawings,
             `PathDiscrepancy.ScanWork,
             `PathDiscrepancy.ColorWork,
             `PathDiscrepancy.BoxMetric,
             `PathDiscrepancy.BoxColor,
             `PathDiscrepancy.Dilution,
             `PathDiscrepancy.Minimax,
             `PathDiscrepancy.SelectedMax,
             `PathDiscrepancy.Primal,
             `PathDiscrepancy.TableWork,
             `PathDiscrepancy.ChoosePath,
             `PathDiscrepancy.LayersValid,
             `PathDiscrepancy.Relax,
             `PathDiscrepancy.Cycles,
             `PathDiscrepancy.TieMetric,
             `PathDiscrepancy.TiedPaths,
             `PathDiscrepancy.Consistency,
             `PathDiscrepancy.GreedyMass,
             `PathDiscrepancy.ResiduePairs,
             `PathDiscrepancy.Chunks,
             `PathDiscrepancy.Progression,
             `PathDiscrepancy.PointLines,
             `PathDiscrepancy.Clean,
             `PathDiscrepancy.Preprocess,
             `PathDiscrepancy.GraphTrials,
             `PathDiscrepancy.SquareRMS,
             `PathDiscrepancy.Windows,
             `PathDiscrepancy.CenterTrace,
             `PathDiscrepancy.TagMass,
             `PathDiscrepancy.Middle,
             `PathDiscrepancy.CopyMass,
             `PathDiscrepancy.RawPaths,
             `PathDiscrepancy.TableRMS,
             `PathDiscrepancy.Fringe,
             `PathDiscrepancy.Certificates,
             `PathDiscrepancy.PackingBound,
             `PathDiscrepancy.Separation,
             `PathDiscrepancy.SearchWork,
             `PathDiscrepancy.PreCost,
             `PathDiscrepancy.ActiveTips,
             `PathDiscrepancy.SparseBound,
             `PathDiscrepancy.EntropyRule,
             `PathDiscrepancy.PathNets,
             `PathDiscrepancy.Changes,
             `PathDiscrepancy.Chaining,
             `PathDiscrepancy.Pay,
             `PathDiscrepancy.OneRound,
             `PathDiscrepancy.Batch,
             `PathDiscrepancy.SparseRound,
             `PathDiscrepancy.DenseRound,
             `PathDiscrepancy.LogFree,
             `PathDiscrepancy.EntropyInput,
             `PathDiscrepancy.EdgeCell,
             `PathDiscrepancy.TaggedMass,
             `PathDiscrepancy.Slices,
             `PathDiscrepancy.SplitMass,
             `PathDiscrepancy.AttachSites,
             `PathDiscrepancy.DilateMass,
             `PathDiscrepancy.PlanarMass,
             `PathDiscrepancy.DrawnRate,
             `PathDiscrepancy.BothRMS,
             `PathDiscrepancy.IntegerRows,
             `PathDiscrepancy.BitRange,
             `PathDiscrepancy.Leaves,
             `PathDiscrepancy.Terminals,
             `PathDiscrepancy.LeafRate,
             `PathDiscrepancy.LeafScores,
             `PathDiscrepancy.OrdinaryRMS,
             `PathDiscrepancy.ArcPaths,
             `PathDiscrepancy.ArcSigns,
             `PathDiscrepancy.ArcMass,
             `PathDiscrepancy.ArcRate,
             `PathDiscrepancy.ArcGraph,
             `PathDiscrepancy.ArcDrawing,
             `PathDiscrepancy.ArcRMS,
             `PathDiscrepancy.MachineWord,
             `PathDiscrepancy.WordLayer,
             `PathDiscrepancy.WordRows,
             `PathDiscrepancy.WordTrials,
             `PathDiscrepancy.EntropyCurve,
             `PathDiscrepancy.BookBudget,
             `PathDiscrepancy.BookEdge,
             `PathDiscrepancy.ArcUpper,
             `PathDiscrepancy.RankInput,
             `PathDiscrepancy.BlockList,
             `PathDiscrepancy.PaletteList,
             `PathDiscrepancy.TrialList,
             `PathDiscrepancy.WordCost,
             `PathDiscrepancy.Executable,
             `PathDiscrepancy.LineTrace,
             `PathDiscrepancy.LineRatio,
             `PathDiscrepancy.LineRestriction,
             `PathDiscrepancy.AffineLines,
             `PathDiscrepancy.ErdosRMS,
             `PathDiscrepancy.ErdosGrid,
             `PathDiscrepancy.PrimitiveCount,
             `PathDiscrepancy.SquareRows,
             `PathDiscrepancy.SquareSpan,
             `PathDiscrepancy.RichRay,
             `PathDiscrepancy.Pencils,
             `PathDiscrepancy.PoolCount,
             `PathDiscrepancy.StraightGrid,
             `PathDiscrepancy.SquareSelect,
             `PathDiscrepancy.SquarePrimes,
             `PathDiscrepancy.SquareColor,
             `PathDiscrepancy.GridObstruction,
             `PathDiscrepancy.SquareBoth,
             `PathDiscrepancy.SeedSupport,
             `PathDiscrepancy.Fused,
             `PathDiscrepancy.HistoricalTrace,`CandidateMetric,`CandidateScale,`CandidateGraph,`CandidateFamily,`CandidateResult,`PrivacyAtOne,`TreeArcs] do
    unless found.contains m do throwError "No declarations in {m}"
  logInfo m!"Audited {count} declarations. Allowlist {allowed}"

#print axioms PathDiscrepancy.weightedSquares
#print axioms PathDiscrepancy.restrictedShatter
#print axioms PathDiscrepancy.bipartiteVertex
#print axioms PathDiscrepancy.trace_square
#print axioms PathDiscrepancy.Diagnostics.privateCoin
#print axioms PathDiscrepancy.Diagnostics.coverGap
#print axioms PathDiscrepancy.directed_one_six
#print axioms PathDiscrepancy.layered_five_one
#print axioms PathDiscrepancy.vertex_five_two
#print axioms PathDiscrepancy.retained_five_eight
#print axioms PathDiscrepancy.greedy
#print axioms PathDiscrepancy.Undirected.edge
#print axioms PathDiscrepancy.Ordered.edge_witness
#print axioms PathDiscrepancy.Ordered.lifted_walk
#print axioms PathDiscrepancy.complete_partial
#print axioms PathDiscrepancy.decode_close
#print axioms PathDiscrepancy.privacy_constants
#print axioms PathDiscrepancy.class_maximum
#print axioms PathDiscrepancy.Reconstruction.no_decoder
#print axioms PathDiscrepancy.Ordered.forced
#print axioms PathDiscrepancy.Ordered.split_unique
#print axioms PathDiscrepancy.Ordered.erase
#print axioms PathDiscrepancy.Ordered.ordered_split
#print axioms PathDiscrepancy.Ordered.apsd
#print axioms PathDiscrepancy.Ordered.asrq
#print axioms PathDiscrepancy.Ordered.adjacent
#print axioms PathDiscrepancy.directed_bipartite_edges
#print axioms PathDiscrepancy.Ordered.distinguish
#print axioms PathDiscrepancy.Ordered.tie_break
#print axioms PathDiscrepancy.Ordered.all_split
#print axioms PathDiscrepancy.Ordered.completion
#print axioms PathDiscrepancy.Ordered.layered_bipartite
#print axioms PathDiscrepancy.Reconstruction.Prob.fibers
#print axioms PathDiscrepancy.Reconstruction.reconstruction
#print axioms PathDiscrepancy.Reconstruction.no_linear
#print axioms PathDiscrepancy.Ordered.impossible
#print axioms PathDiscrepancy.Ordered.layered_privacy
#print axioms PathDiscrepancy.residual_segment
#print axioms PathDiscrepancy.two_ends
#print axioms PathDiscrepancy.charge_two
#print axioms PathDiscrepancy.prefix_cover
#print axioms PathDiscrepancy.Edges.bundle_interval
#print axioms PathDiscrepancy.Edges.outside
#print axioms PathDiscrepancy.Edges.edge_five_six
#print axioms PathDiscrepancy.Drawing.step_count
#print axioms PathDiscrepancy.Drawing.shift_unique
#print axioms PathDiscrepancy.Drawing.drawing_unique
#print axioms PathDiscrepancy.Grid.crossing_count
#print axioms PathDiscrepancy.Grid.no_vertex
#print axioms PathDiscrepancy.Grid.subdivision
#print axioms PathDiscrepancy.Grid.rank_next
#print axioms PathDiscrepancy.Grid.strips
#print axioms PathDiscrepancy.Grid.itinerary
#print axioms PathDiscrepancy.Ordered.Substitution.transfer
#print axioms PathDiscrepancy.Grid.suppression
#print axioms PathDiscrepancy.Grid.favored.closest
#print axioms PathDiscrepancy.Grid.source_refines
#print axioms PathDiscrepancy.Grid.compressed_unique
#print axioms PathDiscrepancy.Grid.plane
#print axioms PathDiscrepancy.Grid.make_drawing
#print axioms PathDiscrepancy.Grid.planar_six_one
#print axioms PathDiscrepancy.Grid.planar_rate
#print axioms PathDiscrepancy.RMS.spectrum
#print axioms PathDiscrepancy.RMS.rms_trace
#print axioms PathDiscrepancy.RMS.layered
#print axioms PathDiscrepancy.Grid.first_half
#print axioms PathDiscrepancy.Tree.rooted
#print axioms PathDiscrepancy.Tree.uniform
#print axioms PathDiscrepancy.Tree.vertex
#print axioms PathDiscrepancy.Tree.edge
#print axioms PathDiscrepancy.Ordered.Geodesic.infix
#print axioms PathDiscrepancy.Ordered.shared
#print axioms PathDiscrepancy.Ordered.undirected_graph
#print axioms PathDiscrepancy.Ordered.dag_graph
#print axioms PathDiscrepancy.Grid.walk_stats
#print axioms PathDiscrepancy.Grid.Input.routes
#print axioms PathDiscrepancy.Grid.Input.layered
#print axioms PathDiscrepancy.Grid.unbounded_planar
#print axioms PathDiscrepancy.Grid.placed.originals
#print axioms PathDiscrepancy.Grid.lattice_drawing
#print axioms PathDiscrepancy.Domain.included
#print axioms PathDiscrepancy.Domain.restriction
#print axioms PathDiscrepancy.Grid.picks.widen
#print axioms PathDiscrepancy.Grid.Dyadic.logs
#print axioms PathDiscrepancy.Grid.Dyadic.plentiful
#print axioms PathDiscrepancy.Grid.Dyadic.sample_input
#print axioms PathDiscrepancy.Ordered.connected_tables
#print axioms PathDiscrepancy.Grid.board_bound
#print axioms PathDiscrepancy.Grid.between
#print axioms PathDiscrepancy.Grid.seam_iff
#print axioms PathDiscrepancy.Grid.Plane.split
#print axioms PathDiscrepancy.Grid.planar_all_pairs
#print axioms PathDiscrepancy.Grid.raw_family
#print axioms PathDiscrepancy.Shortcuts.System.suppress
#print axioms PathDiscrepancy.Shortcuts.System.deleted
#print axioms PathDiscrepancy.Shortcuts.ordinary
#print axioms PathDiscrepancy.Shortcuts.size_scale
#print axioms PathDiscrepancy.Shortcuts.appendix_b
#print axioms PathDiscrepancy.Tree.edge_lower
#print axioms PathDiscrepancy.Tree.vertex_lower
#print axioms PathDiscrepancy.Ladder.walk
#print axioms PathDiscrepancy.Ladder.twins
#print axioms PathDiscrepancy.Ladder.embed
#print axioms PathDiscrepancy.Ladder.exponential
#print axioms PathDiscrepancy.Hadamard.Normal.mass
#print axioms PathDiscrepancy.Hadamard.powers
#print axioms PathDiscrepancy.Ladder.linear
#print axioms PathDiscrepancy.Diagnostics.eight_switches
#print axioms PathDiscrepancy.Grid.Protected.unique
#print axioms PathDiscrepancy.Grid.Protected.bypass
#print axioms PathDiscrepancy.Grid.Protected.contract
#print axioms PathDiscrepancy.Grid.Protected.threshold
#print axioms PathDiscrepancy.Grid.lattice_cuts
#print axioms PathDiscrepancy.Grid.full_layers
#print axioms PathDiscrepancy.Grid.Input.all_layers
#print axioms PathDiscrepancy.seed_count
#print axioms PathDiscrepancy.uniform_union
#print axioms PathDiscrepancy.high_probability
#print axioms PathDiscrepancy.Cover.vertex_paint
#print axioms PathDiscrepancy.Edges.edge_paint
#print axioms PathDiscrepancy.scan_spec
#print axioms PathDiscrepancy.Extraction.valid
#print axioms PathDiscrepancy.interval_gap
#print axioms PathDiscrepancy.Extraction.no_repeats
#print axioms PathDiscrepancy.phase_alternates
#print axioms PathDiscrepancy.palette_spec
#print axioms PathDiscrepancy.Cover.palette_sum
#print axioms PathDiscrepancy.Edges.palette_sum
#print axioms PathDiscrepancy.Cover.vertex_trial
#print axioms PathDiscrepancy.Edges.edge_trial
#print axioms PathDiscrepancy.vertex_algorithm
#print axioms PathDiscrepancy.edge_algorithm
#print axioms PathDiscrepancy.Extrema.attained
#print axioms PathDiscrepancy.Extrema.realized.upper
#print axioms PathDiscrepancy.Extrema.maximum
#print axioms PathDiscrepancy.Extrema.three_classes
#print axioms PathDiscrepancy.Domain.obstruction
#print axioms PathDiscrepancy.Grid.privacy_family
#print axioms PathDiscrepancy.Ordered.private_rate
#print axioms PathDiscrepancy.Grid.private_family
#print axioms PathDiscrepancy.Grid.private_constants
#print axioms PathDiscrepancy.Edges.piece
#print axioms PathDiscrepancy.Edges.cover_edges
#print axioms PathDiscrepancy.Edges.separate_events

open Lean in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let targets : Array (Name × Array Name × Array Name) := #[
    (`PathDiscrepancy.Grid.Dyadic.six_ten,
      #[`PathDiscrepancy.Grid.Dyadic.DyadicSampling,`PathDiscrepancy.Grid.Dyadic.Induced],
      #[`PathDiscrepancy.Grid.Dyadic.exact_log,`PathDiscrepancy.Grid.Dyadic.select_rows,`PathDiscrepancy.Grid.paired,`PathDiscrepancy.LayeredInput.distinct]),
    (`PathDiscrepancy.Grid.Dyadic.six_ten_floor,
      #[`PathDiscrepancy.Grid.Sampling,`PathDiscrepancy.Grid.Dyadic.Induced],
      #[`PathDiscrepancy.Grid.Dyadic.induce,`PathDiscrepancy.Grid.pad_sites,`PathDiscrepancy.Grid.Dyadic.enough_rows]),
    (`PathDiscrepancy.Grid.Dyadic.Induced.selected_max,
      #[`PathDiscrepancy.LarsenTrace,`PathDiscrepancy.lowerWitness],
      #[`PathDiscrepancy.layered_five_one,`PathDiscrepancy.Grid.Dyadic.Induced.columns]),
    (`PathDiscrepancy.Grid.Dyadic.Induced.selected_rms,
      #[`PathDiscrepancy.RMS.LarsenSpectral,`PathDiscrepancy.RMS.Lower],
      #[`PathDiscrepancy.RMS.layered,`PathDiscrepancy.Grid.Dyadic.Induced.columns]),
    (`PathDiscrepancy.Hadamard.example_family,
      #[`PathDiscrepancy.Hadamard.keep,`PathDiscrepancy.Hadamard.graphNodes,`PathDiscrepancy.RMS.squares],
      #[`PathDiscrepancy.Hadamard.graph_mass,`PathDiscrepancy.Hadamard.distinct_paths,`PathDiscrepancy.Hadamard.equal_hops]),
    (`PathDiscrepancy.Ladder.finite_drawings,
      #[`PathDiscrepancy.Extrema.planeGraphs,`PathDiscrepancy.Ladder.grid,`PathDiscrepancy.Ladder.line],
      #[`PathDiscrepancy.Ladder.grid_layout,`PathDiscrepancy.Ladder.line_layout,`PathDiscrepancy.Diagram.Layout.plane]),
    (`PathDiscrepancy.Box.grid_bound,
      #[`PathDiscrepancy.Box.color,`PathDiscrepancy.Box.adj,`PathDiscrepancy.Ordered.cost],
      #[`PathDiscrepancy.Box.achieve,`PathDiscrepancy.Box.sum_eq,`PathDiscrepancy.Box.one_axis]),
    (`PathDiscrepancy.FiniteMatrix.lower_iff,
      #[`PathDiscrepancy.RMS.Lower,`PathDiscrepancy.FiniteMatrix.hereditary,`PathDiscrepancy.FiniteMatrix.mass],
      #[`PathDiscrepancy.FiniteMatrix.minimum_le,`PathDiscrepancy.FiniteMatrix.minimizer,`PathDiscrepancy.FiniteMatrix.worst]),
    (`PathDiscrepancy.Work.table_work,
      #[`PathDiscrepancy.Work.filtering,`PathDiscrepancy.Work.fullPass,`PathDiscrepancy.Ordered.Geodesic,`PathDiscrepancy.blocks],
      #[`PathDiscrepancy.Work.scan_probes,`PathDiscrepancy.Work.edge_universe,`PathDiscrepancy.Work.edge_pass_le,`PathDiscrepancy.Ordered.symmetric_match]),
    (`PathDiscrepancy.Ordered.consistent_choices,
      #[`PathDiscrepancy.Ordered.NoNegative,`PathDiscrepancy.Ordered.Shortest,`PathDiscrepancy.consistent,`PathDiscrepancy.Undirected],
      #[`PathDiscrepancy.Ordered.resolve,`PathDiscrepancy.Ordered.simplify_walk,`PathDiscrepancy.Ordered.selector,`PathDiscrepancy.Ordered.symmetric_match]),
    (`PathDiscrepancy.Search.graph_trials,
      #[`PathDiscrepancy.UniformTail,`PathDiscrepancy.Search.rows,`PathDiscrepancy.Search.path,`PathDiscrepancy.Ordered.NoNegative,`PathDiscrepancy.Ordered.uniqueSimple],
      #[`PathDiscrepancy.Search.correct,`PathDiscrepancy.Search.compete,`PathDiscrepancy.Search.clean_spec,`PathDiscrepancy.vertex_algorithm,`PathDiscrepancy.edge_algorithm]),
    (`PathDiscrepancy.Residue.square,
      #[`PathDiscrepancy.RMS.squares],
      #[`PathDiscrepancy.Residue.point_lines,`PathDiscrepancy.Residue.greedy,`PathDiscrepancy.Residue.visits,`PathDiscrepancy.Residue.period]),
    (`PathDiscrepancy.Grid.full_rms_family,
      #[`PathDiscrepancy.Grid.Sampling,`PathDiscrepancy.RMS.LarsenSpectral,`PathDiscrepancy.Shortcuts.System,`PathDiscrepancy.RMS.Lower,`PathDiscrepancy.Grid.rmsLoss],
      #[`PathDiscrepancy.Grid.Input.raw_paths,`PathDiscrepancy.Window.system,`PathDiscrepancy.Window.central_mass,`PathDiscrepancy.Window.tag_unique,`PathDiscrepancy.Grid.full_rate]),
    (`PathDiscrepancy.Packing.packing_bound,
      #[`PathDiscrepancy.Ordered.Compatible,`PathDiscrepancy.Packing.dist],
      #[`PathDiscrepancy.Packing.nearby,`PathDiscrepancy.Packing.ticket_count,`PathDiscrepancy.Packing.fringe]),
    (`PathDiscrepancy.Separation.separate,
      #[`PathDiscrepancy.Separation.columns,`PathDiscrepancy.Ladder.family,`PathDiscrepancy.Edges.row],
      #[`PathDiscrepancy.Ladder.linear,`PathDiscrepancy.Separation.factor,`PathDiscrepancy.Ladder.support]),
    (`PathDiscrepancy.Separation.unique_bound,
      #[`PathDiscrepancy.SignTail,`PathDiscrepancy.Ordered.Geodesic,`PathDiscrepancy.Edges.row],
      #[`PathDiscrepancy.Ordered.undirected_graph,`PathDiscrepancy.Separation.parameters]),
    (`PathDiscrepancy.Search.all_le,
      #[`PathDiscrepancy.Search.allWork,`PathDiscrepancy.Search.perPair],
      #[`PathDiscrepancy.Search.one_le,`PathDiscrepancy.Search.build_le,`PathDiscrepancy.Search.round_le,`PathDiscrepancy.Search.clean_size]),
    (`PathDiscrepancy.Entropy.general_edge,
      #[`PathDiscrepancy.Entropy.Quantitative,`PathDiscrepancy.Ordered.NoNegative,`PathDiscrepancy.Ordered.uniqueSimple,`PathDiscrepancy.Edges.row,`PathDiscrepancy.Entropy.coefficient],
      #[`PathDiscrepancy.Entropy.table_one,`PathDiscrepancy.Entropy.discrete,`PathDiscrepancy.Entropy.price,`PathDiscrepancy.Entropy.chain,`PathDiscrepancy.Entropy.batch,`PathDiscrepancy.Entropy.dense_cost,`PathDiscrepancy.Entropy.small_rows,`PathDiscrepancy.Entropy.big_rows,`PathDiscrepancy.Packing.separated_bound,`PathDiscrepancy.Packing.sparse_bound,`PathDiscrepancy.Packing.maximal,`PathDiscrepancy.Ordered.resolve,`PathDiscrepancy.Ordered.symmetric_match]),
    (`PathDiscrepancy.Entropy.color_step,
      #[`PathDiscrepancy.Entropy.Rule,`PathDiscrepancy.Packing.volume,`PathDiscrepancy.Ordered.Compatible],
      #[`PathDiscrepancy.Packing.nets,`PathDiscrepancy.Entropy.chain,`PathDiscrepancy.Entropy.pay,`PathDiscrepancy.Entropy.budget,`PathDiscrepancy.Entropy.differences,`PathDiscrepancy.Entropy.near_zero]),
    (`PathDiscrepancy.Grid.both_rms,
      #[`PathDiscrepancy.RMS.LarsenSpectral,`PathDiscrepancy.Grid.Sampling,`PathDiscrepancy.Grid.SplitExample,`PathDiscrepancy.Grid.enlargement],
      #[`PathDiscrepancy.Grid.Input.drawn,`PathDiscrepancy.Grid.Input.graph_rate,`PathDiscrepancy.Grid.Input.graph_mass,`PathDiscrepancy.Grid.through,`PathDiscrepancy.Grid.Plane.split,`PathDiscrepancy.Window.split_mass,`PathDiscrepancy.Window.finish_split,`PathDiscrepancy.Window.Placed.slice,`PathDiscrepancy.Window.tagged,`PathDiscrepancy.Window.compare_mass,`PathDiscrepancy.Window.central_mass,`PathDiscrepancy.Ordered.all_split,`PathDiscrepancy.Ordered.lift_incidence]),
    (`PathDiscrepancy.Window.split_mass,
      #[`PathDiscrepancy.RMS.LarsenSpectral,`PathDiscrepancy.LayeredInput,`PathDiscrepancy.Window.Placed,`PathDiscrepancy.Window.splitMass],
      #[`PathDiscrepancy.Window.tagged,`PathDiscrepancy.Window.Placed.slice,`PathDiscrepancy.Ordered.all_split,`PathDiscrepancy.Ordered.internal_row,`PathDiscrepancy.Window.tag_unique]),
    (`PathDiscrepancy.Search.same_rows,
      #[`PathDiscrepancy.Search.integerRows,`PathDiscrepancy.Search.rows],
      #[`PathDiscrepancy.Search.scaled_pick,`PathDiscrepancy.Search.scaled_walk]),
    (`PathDiscrepancy.Search.incumbent_fits,
      #[`PathDiscrepancy.Search.pick,`PathDiscrepancy.Search.choices,`PathDiscrepancy.Search.layer,`PathDiscrepancy.Ordered.cost],
      #[`PathDiscrepancy.Search.fits,`PathDiscrepancy.Search.cost_limit,`PathDiscrepancy.Search.choices_valid,`PathDiscrepancy.Search.layer_valid]),
    (`PathDiscrepancy.Leaves.all_pairs_ordinary,
      #[`PathDiscrepancy.RMS.LarsenSpectral,`PathDiscrepancy.Grid.Sampling,`PathDiscrepancy.Leaves.AllSigns],
      #[`PathDiscrepancy.Leaves.transfer,`PathDiscrepancy.Leaves.recover,`PathDiscrepancy.Leaves.attach,`PathDiscrepancy.Leaves.protect,`PathDiscrepancy.Shortcuts.System.deleted,`PathDiscrepancy.Leaves.energy,`PathDiscrepancy.Leaves.room,`PathDiscrepancy.Leaves.amortize,`PathDiscrepancy.Grid.Input.full_rms]),
    (`PathDiscrepancy.Leaves.recover,
      #[`PathDiscrepancy.Shortcuts.System,`PathDiscrepancy.Leaves.keep,`PathDiscrepancy.Leaves.port,`PathDiscrepancy.linearAnswer],
      #[`PathDiscrepancy.Leaves.attach,`PathDiscrepancy.Leaves.peel,`PathDiscrepancy.Leaves.error,`PathDiscrepancy.Shortcuts.retained_answer]),
    (`PathDiscrepancy.Directed.ordinary_directed,
      #[`PathDiscrepancy.RMS.LarsenSpectral,`PathDiscrepancy.Grid.Sampling,`PathDiscrepancy.Directed.AllSigns],
      #[`PathDiscrepancy.Directed.transfer_signs,`PathDiscrepancy.Directed.to_arcs,`PathDiscrepancy.Directed.from_arcs,`PathDiscrepancy.Directed.shortest_arcs,`PathDiscrepancy.Directed.pair_cost,`PathDiscrepancy.Leaves.all_pairs_ordinary,`PathDiscrepancy.Leaves.energy]),
    (`PathDiscrepancy.Grid.both_directed_rms,
      #[`PathDiscrepancy.RMS.LarsenSpectral,`PathDiscrepancy.Grid.Sampling,`PathDiscrepancy.Grid.ArcExample,`PathDiscrepancy.Grid.enlargement],
      #[`PathDiscrepancy.Grid.Input.drawnArcs,`PathDiscrepancy.Grid.Input.arc_rate,`PathDiscrepancy.Grid.Input.graph_arcs,`PathDiscrepancy.Grid.through,`PathDiscrepancy.Grid.Plane.split,`PathDiscrepancy.Window.arc_mass,`PathDiscrepancy.Window.finish_arcs,`PathDiscrepancy.Window.forward_iff,`PathDiscrepancy.Window.Placed.slice,`PathDiscrepancy.Window.tagged,`PathDiscrepancy.Directed.shortest_arcs]),
    (`PathDiscrepancy.RMS.directed_upper,
      #[`PathDiscrepancy.MatousekTwo,`PathDiscrepancy.Directed.UniqueShortest,`PathDiscrepancy.RMS.Upper,`PathDiscrepancy.Directed.vertices],
      #[`PathDiscrepancy.RMS.upper_fourth,`PathDiscrepancy.directed_one_six,`PathDiscrepancy.Directed.edge_consistent,`PathDiscrepancy.Directed.vertex_consistent]),
    (`PathDiscrepancy.RMS.ordered_larsen,
      #[`PathDiscrepancy.RMS.OrderedRanks,`PathDiscrepancy.RMS.LarsenSpectral],
      #[`PathDiscrepancy.RMS.select_rank,`PathDiscrepancy.RMS.coefficient_bound]),
    (`PathDiscrepancy.Entropy.book_edge,
      #[`PathDiscrepancy.Entropy.Book,`PathDiscrepancy.Ordered.NoNegative,`PathDiscrepancy.Ordered.uniqueSimple,`PathDiscrepancy.Edges.row,`PathDiscrepancy.Entropy.coefficient],
      #[`PathDiscrepancy.Entropy.from_book,`PathDiscrepancy.Entropy.fee_le,`PathDiscrepancy.Entropy.curve_le,`PathDiscrepancy.Entropy.decay,`PathDiscrepancy.Entropy.general_edge,`PathDiscrepancy.Entropy.discrete,`PathDiscrepancy.Packing.sparse_bound]),
    (`PathDiscrepancy.Search.Word.run_limit,
      #[`PathDiscrepancy.Search.Word.run,`PathDiscrepancy.Search.Word.width,`PathDiscrepancy.Search.Word.encode,`PathDiscrepancy.Search.perPair,`PathDiscrepancy.Search.rows],
      #[`PathDiscrepancy.Search.Word.run_eq,`PathDiscrepancy.Search.Word.pair_eq,`PathDiscrepancy.Search.Word.build_eq,`PathDiscrepancy.Search.Word.step_eq,`PathDiscrepancy.Search.Word.select,`PathDiscrepancy.Search.Word.modular,`PathDiscrepancy.Search.Word.exact_score,`PathDiscrepancy.Search.cost_limit,`PathDiscrepancy.Search.all_le]),
    (`PathDiscrepancy.Search.Word.list_trials,
      #[`PathDiscrepancy.UniformTail,`PathDiscrepancy.Ordered.NoNegative,`PathDiscrepancy.Ordered.uniqueSimple,`PathDiscrepancy.Search.Word.run,`PathDiscrepancy.Search.Word.pair,`PathDiscrepancy.Work.vertexBit,`PathDiscrepancy.Work.edgeBit,`PathDiscrepancy.failures],
      #[`PathDiscrepancy.Search.Word.word_trials,`PathDiscrepancy.Search.graph_trials,`PathDiscrepancy.Search.Word.run_eq,`PathDiscrepancy.Work.vertex_bit,`PathDiscrepancy.Work.edge_bit,`PathDiscrepancy.Work.read_eq,`PathDiscrepancy.Work.visit_spec,`PathDiscrepancy.Work.emit_eq]),
    (`PathDiscrepancy.Search.Word.list_runtime,
      #[`PathDiscrepancy.Ordered.NoNegative,`PathDiscrepancy.Ordered.uniqueSimple,`PathDiscrepancy.Search.Word.run,`PathDiscrepancy.Work.extractBill,`PathDiscrepancy.Work.vertexBit,`PathDiscrepancy.Work.edgeBit,`PathDiscrepancy.Work.trialCap],
      #[`PathDiscrepancy.Work.vertex_limit,`PathDiscrepancy.Work.edge_limit,`PathDiscrepancy.Work.vertex_charge,`PathDiscrepancy.Work.edge_charge,`PathDiscrepancy.Work.visit_bound,`PathDiscrepancy.Work.extract_limit,`PathDiscrepancy.Work.scan_probes,`PathDiscrepancy.Search.all_le,`PathDiscrepancy.Search.correct]),
    (`PathDiscrepancy.PointLine.erdos,
      #[`PathDiscrepancy.RMS.OrderedRanks,`PathDiscrepancy.PointLine.Line,`PathDiscrepancy.PointLine.points,`PathDiscrepancy.PointLine.through,`PathDiscrepancy.PointLine.restrict,`PathDiscrepancy.PointLine.loss,`PathDiscrepancy.RMS.squares],
      #[`PathDiscrepancy.PointLine.Regular.both,`PathDiscrepancy.PointLine.Regular.hereditary,`PathDiscrepancy.PointLine.restricted_mass,`PathDiscrepancy.PointLine.Regular.second,`PathDiscrepancy.PointLine.rate,`PathDiscrepancy.RMS.select_rank,`PathDiscrepancy.RMS.ordered_larsen,`PathDiscrepancy.RMS.rms_trace,`PathDiscrepancy.PointLine.two_points,`PathDiscrepancy.PointLine.multiplicity,`PathDiscrepancy.PointLine.regular_lines]),
    (`PathDiscrepancy.PointLine.full_columns,
      #[`PathDiscrepancy.RMS.squares],
      #[`PathDiscrepancy.PointLine.obstruction,`PathDiscrepancy.Residue.square,`PathDiscrepancy.Residue.point_lines,`PathDiscrepancy.Residue.greedy]),
    (`PathDiscrepancy.Grid.privacy_at_one,
      #[`PathDiscrepancy.LarsenTrace,`PathDiscrepancy.Grid.Sampling,`PathDiscrepancy.Ordered.PrivateLower],
      #[`PathDiscrepancy.Grid.private_familyThree,`PathDiscrepancy.Grid.privacy_familyThree,`PathDiscrepancy.Grid.Input.obstructionThree,`PathDiscrepancy.Grid.original_obstructionThree,`PathDiscrepancy.Domain.obstructionThree,`PathDiscrepancy.Ordered.privacy_transferThree,`PathDiscrepancy.Ordered.impossibleThree,`PathDiscrepancy.Reconstruction.no_linearThree,`PathDiscrepancy.Reconstruction.reconstructionThree,`PathDiscrepancy.privacy_constantsThree,`PathDiscrepancy.Reconstruction.no_release,`PathDiscrepancy.Grid.Dyadic.sample_input,`PathDiscrepancy.layered_five_one]),
    (`PathDiscrepancy.Tree.arc,
      #[`PathDiscrepancy.Tree.Rooted,`PathDiscrepancy.linearAnswer,`PathDiscrepancy.pairs],
      #[`PathDiscrepancy.Tree.two_legs,`PathDiscrepancy.Tree.Rooted.orient,`PathDiscrepancy.Tree.parity_step,`PathDiscrepancy.Tree.answer,`PathDiscrepancy.pairs_nodup]),
    (`PathDiscrepancy.Ladder.Candidate.candidate,
      #[`PathDiscrepancy.Ladder.Candidate.Result,`PathDiscrepancy.Ladder.Candidate.thinKeys],
      #[`PathDiscrepancy.Ladder.Candidate.Certificate,
                  `PathDiscrepancy.Ladder.Candidate.key_count,
                  `PathDiscrepancy.Ladder.Candidate.positions_eq,
                  `PathDiscrepancy.Ladder.Candidate.count_bounds,
                  `PathDiscrepancy.Ladder.Candidate.real_stretch,
                  `PathDiscrepancy.Ladder.Candidate.path_claim,
                  `PathDiscrepancy.Ladder.Candidate.stretch,
                  `PathDiscrepancy.Ladder.Candidate.last_grid,
                  `PathDiscrepancy.Ladder.Candidate.last_line,
                  `PathDiscrepancy.Ladder.Candidate.first_line,
                  `PathDiscrepancy.Ladder.Candidate.line_step,
                  `PathDiscrepancy.Ladder.Candidate.span,
                  `PathDiscrepancy.Ladder.Candidate.size_path,
                  `PathDiscrepancy.Ladder.Candidate.switches,
                  `PathDiscrepancy.Ladder.Candidate.thin_support,
                  `PathDiscrepancy.Ladder.Candidate.thin_walk,
                  `PathDiscrepancy.Ladder.Candidate.transfer,
                  `PathDiscrepancy.Ladder.Candidate.drawings,
                  `PathDiscrepancy.Ladder.Candidate.realize,
                  `PathDiscrepancy.Ladder.Candidate.certify,
                  `PathDiscrepancy.Ladder.Candidate.all_subsets,
                  `PathDiscrepancy.Ladder.Candidate.small_family,
                  `PathDiscrepancy.Ladder.exponential,`PathDiscrepancy.Ladder.hadamard_rows,
                  `PathDiscrepancy.Ladder.twins,`PathDiscrepancy.Ladder.embed,
                  `PathDiscrepancy.Hadamard.powers,`PathDiscrepancy.Ladder.companion]),
    (`PathDiscrepancy.Ladder.Candidate.one_column,
      #[`PathDiscrepancy.Ladder.Candidate.Result,`PathDiscrepancy.Ladder.Candidate.thinKeys],
      #[`PathDiscrepancy.Ladder.Candidate.Certificate,
                  `PathDiscrepancy.Ladder.Candidate.key_count,
                  `PathDiscrepancy.Ladder.Candidate.positions_eq,
                  `PathDiscrepancy.Ladder.Candidate.count_bounds,
                  `PathDiscrepancy.Ladder.Candidate.real_stretch,
                  `PathDiscrepancy.Ladder.Candidate.path_claim,
                  `PathDiscrepancy.Ladder.Candidate.stretch,
                  `PathDiscrepancy.Ladder.Candidate.last_grid,
                  `PathDiscrepancy.Ladder.Candidate.last_line,
                  `PathDiscrepancy.Ladder.Candidate.first_line,
                  `PathDiscrepancy.Ladder.Candidate.line_step,
                  `PathDiscrepancy.Ladder.Candidate.span,
                  `PathDiscrepancy.Ladder.Candidate.size_path,
                  `PathDiscrepancy.Ladder.Candidate.switches,
                  `PathDiscrepancy.Ladder.Candidate.thin_support,
                  `PathDiscrepancy.Ladder.Candidate.thin_walk,
                  `PathDiscrepancy.Ladder.Candidate.transfer,
                  `PathDiscrepancy.Ladder.Candidate.drawings,
                  `PathDiscrepancy.Ladder.Candidate.realize,
                  `PathDiscrepancy.Ladder.Candidate.certify,
                  `PathDiscrepancy.Ladder.Candidate.all_subsets,
                  `PathDiscrepancy.Ladder.Candidate.small_family,
                  `PathDiscrepancy.Ladder.exponential,`PathDiscrepancy.Ladder.hadamard_rows,
                  `PathDiscrepancy.Ladder.twins,`PathDiscrepancy.Ladder.embed,
                  `PathDiscrepancy.Hadamard.powers,`PathDiscrepancy.Ladder.companion]),
    (`PathDiscrepancy.Historical.lemma_three_seven,
      #[`PathDiscrepancy.Historical.ChazelleLvov,`PathDiscrepancy.Historical.threshold,`PathDiscrepancy.traceOne,`PathDiscrepancy.traceTwo,`PathDiscrepancy.FiniteMatrix.hereditary,`PathDiscrepancy.FiniteMatrix.disc],
      #[`PathDiscrepancy.Historical.denominators,`PathDiscrepancy.Historical.witness_iff,`PathDiscrepancy.FiniteMatrix.worst,`PathDiscrepancy.FiniteMatrix.minimizer,`PathDiscrepancy.FiniteMatrix.minimum_le,`PathDiscrepancy.gram,`PathDiscrepancy.bitMatrix]),
    (`PathDiscrepancy.Square.obstruction,
      #[`PathDiscrepancy.Square.Example,`PathDiscrepancy.Square.Tag,`PathDiscrepancy.Square.row,`PathDiscrepancy.Square.side,`PathDiscrepancy.Square.sites,`PathDiscrepancy.RMS.squares],
      #[`PathDiscrepancy.Square.scales,`PathDiscrepancy.Square.select,`PathDiscrepancy.Square.construct,`PathDiscrepancy.Square.color,`PathDiscrepancy.Square.row_info,`PathDiscrepancy.Square.span,`PathDiscrepancy.Square.move,`PathDiscrepancy.Square.loads,`PathDiscrepancy.Square.straight_inj,`PathDiscrepancy.Square.incident,`PathDiscrepancy.Square.sizes,`PathDiscrepancy.Square.telescope,`PathDiscrepancy.Square.rich,`PathDiscrepancy.Square.double_count,`PathDiscrepancy.PointLine.full_columns,`PathDiscrepancy.Residue.square,`PathDiscrepancy.Residue.greedy]),
    (`PathDiscrepancy.Square.contrast,
      #[`PathDiscrepancy.RMS.OrderedRanks,`PathDiscrepancy.Square.Example,`PathDiscrepancy.PointLine.loss,`PathDiscrepancy.PointLine.restrict],
      #[`PathDiscrepancy.Square.obstruction,`PathDiscrepancy.Square.Example.regular,`PathDiscrepancy.RMS.ordered_larsen,`PathDiscrepancy.PointLine.Regular.both,`PathDiscrepancy.PointLine.two_points]),
    (`PathDiscrepancy.Square.sizes,
      #[`PathDiscrepancy.Square.first,`PathDiscrepancy.Square.second,`PathDiscrepancy.Square.side],
      #[`PathDiscrepancy.Square.band_count,`PathDiscrepancy.Square.primitive_bound,`PathDiscrepancy.Square.lower_count,`PathDiscrepancy.Square.upper_count,`PathDiscrepancy.Square.geometry,`PathDiscrepancy.Square.max_len,`PathDiscrepancy.Square.back,`PathDiscrepancy.Square.fill]),
    (`PathDiscrepancy.uniform_support,
      #[`PathDiscrepancy.UniformTail,`PathDiscrepancy.SignTail],
      #[`PathDiscrepancy.seed_injective,`PathDiscrepancy.seed_count]),
    (`PathDiscrepancy.Search.Word.fused_eq,
      #[`PathDiscrepancy.Search.Word.fused,`PathDiscrepancy.Search.Word.run],
      #[`PathDiscrepancy.Search.Word.tidy_eq,`PathDiscrepancy.Search.Word.fusedPair,`PathDiscrepancy.Search.Word.pair]),
    (`PathDiscrepancy.Grid.Protected.threshold,
      #[`PathDiscrepancy.Grid.Protected,`PathDiscrepancy.Grid.expanded,`PathDiscrepancy.Grid.compressed,`PathDiscrepancy.Grid.tariff],
      #[`PathDiscrepancy.Grid.Protected.bypass,`PathDiscrepancy.Grid.suppression,`PathDiscrepancy.Ordered.erase]),
    (`PathDiscrepancy.Grid.Input.all_layers,
      #[`PathDiscrepancy.Grid.Input,`PathDiscrepancy.Grid.level,`PathDiscrepancy.Grid.expanded],
      #[`PathDiscrepancy.Grid.source_refines,`PathDiscrepancy.Grid.full_layers]),
    (`PathDiscrepancy.vertex_algorithm,
      #[`PathDiscrepancy.UniformTail,`PathDiscrepancy.vertexColor,`PathDiscrepancy.failures,`PathDiscrepancy.scan],
      #[`PathDiscrepancy.Cover.vertex_trial,`PathDiscrepancy.Extraction.valid,`PathDiscrepancy.uniform_union]),
    (`PathDiscrepancy.edge_algorithm,
      #[`PathDiscrepancy.UniformTail,`PathDiscrepancy.Edges.edgeColor,`PathDiscrepancy.failures,`PathDiscrepancy.scan],
      #[`PathDiscrepancy.Edges.edge_trial,`PathDiscrepancy.scan_spec,`PathDiscrepancy.Edges.bundle_interval]),
    (`PathDiscrepancy.Extraction.no_repeats,
      #[`PathDiscrepancy.Extraction,`PathDiscrepancy.Undirected],
      #[`PathDiscrepancy.block_gap,`PathDiscrepancy.residual_segment]),
    (`PathDiscrepancy.Grid.planar_all_pairs,
      #[`PathDiscrepancy.LarsenTrace,`PathDiscrepancy.Grid.Sampling,`PathDiscrepancy.Grid.AllPairs],
      #[`PathDiscrepancy.Grid.Plane.split,`PathDiscrepancy.Grid.Dyadic.sample_input,`PathDiscrepancy.Ordered.connected_tables]),
    (`PathDiscrepancy.Grid.raw_family,
      #[`PathDiscrepancy.LarsenTrace,`PathDiscrepancy.Grid.Sampling,`PathDiscrepancy.Ordered.BaseTable,`PathDiscrepancy.Ordered.SplitTable],
      #[`PathDiscrepancy.Grid.Input.raw,`PathDiscrepancy.Ordered.connected_tables]),
    (`PathDiscrepancy.Shortcuts.appendix_b,
      #[`PathDiscrepancy.LarsenTrace,`PathDiscrepancy.Grid.Sampling,`PathDiscrepancy.Shortcuts.Ordinary],
      #[`PathDiscrepancy.Shortcuts.ordinary,`PathDiscrepancy.Grid.raw_family]),
    (`PathDiscrepancy.Extrema.three_classes,
      #[`PathDiscrepancy.SignTail,`PathDiscrepancy.LarsenTrace,`PathDiscrepancy.Grid.Sampling,`PathDiscrepancy.Extrema.benchmark],
      #[`PathDiscrepancy.Extrema.maximum,`PathDiscrepancy.Grid.planar_all_pairs,`PathDiscrepancy.Extrema.realized.upper]),
    (`PathDiscrepancy.Grid.private_constants,
      #[`PathDiscrepancy.Grid.Sampling,`PathDiscrepancy.LarsenTrace,`PathDiscrepancy.Ordered.PrivateLower],
      #[`PathDiscrepancy.Ordered.privacy_transfer,`PathDiscrepancy.Ordered.impossible,`PathDiscrepancy.Grid.privacy_family,`PathDiscrepancy.Ordered.private_rate])]
  for (root,direct,required) in targets do
    let some decl := env.find? root | throwError "Missing root {root}"
    unless decl.isTheorem do throwError "Expected a theorem {root}"
    let params := decl.type.getUsedConstantsAsSet
    for need in direct do
      unless params.contains need do throwError "{root} missing type reference {need}"
    let mut seen : NameSet := {}
    let mut todo := #[root]
    let mut cursor := 0
    let mut count : Nat := 0
    while cursor < todo.size do
      let name := todo[cursor]!
      cursor := cursor + 1
      if seen.contains name then continue
      seen := seen.insert name
      count := count + 1
      let some c := env.find? name | throwError "Unresolved dependency {name}"
      for ref in c.getUsedConstantsAsSet do
        if seen.contains ref then continue
        let some idx := env.getModuleIdxFor? ref | continue
        let some m := mods[idx.toNat]? | continue
        if !(#[`PrivacyAtOne,`TreeArcs,`CandidateMetric,`CandidateScale,`CandidateGraph,`CandidateFamily,`CandidateResult].contains m || (`PathDiscrepancy).isPrefixOf m) then continue
        if #[`CandidateMetric,`CandidateScale,`CandidateGraph,`CandidateFamily,`CandidateResult].contains m && !(`PathDiscrepancy.Ladder.Candidate).isPrefixOf root then
          throwError "Unexpected Appendix A correction dependency {ref} in {root}"
        if m == `PathDiscrepancy.HistoricalTrace && root != `PathDiscrepancy.Historical.lemma_three_seven then
          throwError "Unexpected historical comparison dependency {ref} in {root}"
        if (`PathDiscrepancy.Diagnostics).isPrefixOf ref then
          throwError "Diagnostic dependency {ref} in {root}"
        todo := todo.push ref
    for need in required do
      unless seen.contains need do throwError "{root} missing proof dependency {need}"
    logInfo m!"Verified scope {root}. Project closure {count}. Type references {direct}. Proof references {required}."

#print axioms PathDiscrepancy.Grid.Dyadic.six_ten
#print axioms PathDiscrepancy.Grid.Dyadic.six_ten_floor
#print axioms PathDiscrepancy.Grid.Dyadic.Induced.selected_max
#print axioms PathDiscrepancy.Grid.Dyadic.Induced.selected_rms
#print axioms PathDiscrepancy.Hadamard.example_family
#print axioms PathDiscrepancy.Ladder.finite_drawings
#print axioms PathDiscrepancy.Box.grid_bound
#print axioms PathDiscrepancy.FiniteMatrix.lower_iff
#print axioms PathDiscrepancy.Work.table_work
#print axioms PathDiscrepancy.FiniteMatrix.normalized_le
#print axioms PathDiscrepancy.FiniteMatrix.columns
#print axioms PathDiscrepancy.FiniteMatrix.growth
#print axioms PathDiscrepancy.Ladder.finite_embed
#print axioms PathDiscrepancy.RMS.dilution
#print axioms PathDiscrepancy.Ordered.consistent_choices
#print axioms PathDiscrepancy.Search.graph_trials
#print axioms PathDiscrepancy.Residue.square
#print axioms PathDiscrepancy.Grid.full_rms_family
#print axioms PathDiscrepancy.Packing.packing_bound
#print axioms PathDiscrepancy.Separation.separate
#print axioms PathDiscrepancy.Separation.unique_bound
#print axioms PathDiscrepancy.Search.all_le
#print axioms PathDiscrepancy.Ordered.resolve
#print axioms PathDiscrepancy.Search.shortest
#print axioms PathDiscrepancy.Window.central_mass
#print axioms PathDiscrepancy.Residue.point_lines
#print axioms PathDiscrepancy.Packing.ticket_count
#print axioms PathDiscrepancy.Entropy.general_edge
#print axioms PathDiscrepancy.Entropy.color_step
#print axioms PathDiscrepancy.Grid.both_rms
#print axioms PathDiscrepancy.Window.split_mass
#print axioms PathDiscrepancy.Search.same_rows
#print axioms PathDiscrepancy.Search.incumbent_fits
#print axioms PathDiscrepancy.Leaves.all_pairs_ordinary
#print axioms PathDiscrepancy.Leaves.recover
#print axioms PathDiscrepancy.Entropy.fourth
#print axioms PathDiscrepancy.Entropy.discrete
#print axioms PathDiscrepancy.Grid.Input.graph_rate
#print axioms PathDiscrepancy.Leaves.amortize
#print axioms PathDiscrepancy.Leaves.attach
#print axioms PathDiscrepancy.Directed.ordinary_directed
#print axioms PathDiscrepancy.Grid.both_directed_rms
#print axioms PathDiscrepancy.RMS.directed_upper
#print axioms PathDiscrepancy.RMS.ordered_larsen
#print axioms PathDiscrepancy.Entropy.book_edge
#print axioms PathDiscrepancy.Search.Word.run_limit
#print axioms PathDiscrepancy.Search.Word.list_trials
#print axioms PathDiscrepancy.Search.Word.list_runtime
#print axioms PathDiscrepancy.PointLine.erdos
#print axioms PathDiscrepancy.PointLine.full_columns
#print axioms PathDiscrepancy.Entropy.from_book
#print axioms PathDiscrepancy.Entropy.curve_le
#print axioms PathDiscrepancy.Entropy.decay
#print axioms PathDiscrepancy.Window.arc_mass
#print axioms PathDiscrepancy.Search.Word.select
#print axioms PathDiscrepancy.Directed.shortest_arcs
#print axioms PathDiscrepancy.Work.visit_bound
#print axioms PathDiscrepancy.Square.obstruction
#print axioms PathDiscrepancy.Square.contrast
#print axioms PathDiscrepancy.Square.sizes
#print axioms PathDiscrepancy.uniform_support
#print axioms PathDiscrepancy.Search.Word.fused_eq
#print axioms PathDiscrepancy.Square.scales
#print axioms PathDiscrepancy.Square.color
#print axioms PathDiscrepancy.Square.construct
#print axioms PathDiscrepancy.Square.primitive_bound
#print axioms PathDiscrepancy.Square.rich
#print axioms PathDiscrepancy.Square.sizes

#print PathDiscrepancy.Historical.threshold
#print PathDiscrepancy.Historical.ChazelleLvov
#check PathDiscrepancy.Historical.lemma_three_seven
#print axioms PathDiscrepancy.Historical.denominators
#print axioms PathDiscrepancy.Historical.witness_iff
#print axioms PathDiscrepancy.Historical.lemma_three_seven

#print PathDiscrepancy.Ladder.Candidate.Result
#check PathDiscrepancy.Ladder.Candidate.candidate
#check PathDiscrepancy.Ladder.Candidate.one_column
#print axioms PathDiscrepancy.Ladder.Candidate.candidate
#print axioms PathDiscrepancy.Ladder.Candidate.one_column
#print axioms PathDiscrepancy.Ladder.Candidate.stretch
#print axioms PathDiscrepancy.Ladder.Candidate.transfer
#check PathDiscrepancy.Grid.privacy_at_one
#print axioms PathDiscrepancy.Grid.privacy_at_one
#check PathDiscrepancy.Tree.arc
#print axioms PathDiscrepancy.Tree.arc
