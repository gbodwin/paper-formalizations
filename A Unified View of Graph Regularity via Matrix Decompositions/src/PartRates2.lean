import PartRates1
namespace GraphRegularity.Gate.Trial.Growth
theorem g_Addr_resTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.resTime (x0 p) (x1 p)) :=
  (g_Addr_binTime (g_Addr_cap h0 h1) (g_Addr_binTime (g_Addr_wt h0 h1) (g_Addr_binTime (g_Addr_sums h0 h1 (g_Addr_cap
    h0 h1)) (g_Addr_sums h0 h1 (g_Addr_wt h0 h1)))))
theorem g_GraphOut_edgeTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.GraphOut.edgeTime (x0 p) (x1 p)) :=
  (g_Addr_binTime (g_Addr_sums h0 h1 (g_Addr_cap h0 h1)) (g_Addr_sums h0 h1 (g_Addr_wt h0 h1)))
theorem g_Calib_width {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Calib.width (x0 p) (x1 p)) :=
  (g_Addr_Weak_width h0 (g_Calib_bits h0 h1))
theorem g_GraphOut_charge {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.GraphOut.charge (x0 p) (x1 p)) :=
  (add (g_Addr_cap h0 h1) (g_GraphOut_edgeTime h0 h1))
theorem g_Addr_Weak_scoreTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.Weak.scoreTime (x0 p) (x1 p)) :=
  (add (add (add (add (g_Addr_cutTime h0 (g_Addr_resWidth h0 h1)) (g_Addr_saveTime (g_Addr_resWidth h0 h1)
    (g_Occ_Word_residualOps h0))) (constant 1)) (add (add (add (g_Addr_Weak_memSize h0 (g_Addr_resWidth h0 h1))
    (constant 1)) (add (add (g_Addr_resWidth h0 h1) (constant 1)) (add (g_Addr_resWidth h0 h1) (constant 1))))
    (constant 1))) (constant 1))
theorem g_Addr_matrixTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.matrixTime (x0 p) (x1 p)) :=
  (g_Addr_eachTime h0 (g_Addr_eachTime h0 (add (add (g_Addr_resTime h0 (g_Addr_resWidth h0 h1)) (g_Addr_saveTime
    (g_Addr_resWidth h0 h1) (g_Occ_Word_residualOps h0))) (constant 1))))
theorem g_Addr_weightsTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.weightsTime (x0 p) (x1 p)) :=
  (g_Addr_eachTime h0 (add (add (g_Addr_binTime (g_Addr_sumTime h0 (g_Addr_cap h0 (g_Addr_resWidth h0 h1)) (g_Addr_cap
    h0 (g_Addr_resWidth h0 h1))) (g_Addr_cap h0 (g_Addr_resWidth h0 h1))) (g_Addr_saveTime (g_Addr_resWidth h0 h1)
    (g_Occ_Word_residualOps h0))) (constant 1)))
theorem g_GraphOut_nodeTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.GraphOut.nodeTime (x0 p) (x1 p)) :=
  (g_Addr_eachTime h0 (add (add (g_Addr_cap h0 h1) (g_Addr_saveTime h1 (g_Occ_Word_residualOps h0))) (constant 1)))
theorem g_GraphOut_edgesTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.GraphOut.edgesTime (x0 p) (x1 p)) :=
  (g_Addr_eachTime h0 (g_Addr_eachTime h0 (add (add (g_GraphOut_charge h0 h1) (g_Addr_saveTime h1
    (g_Occ_Word_residualOps h0))) (constant 1))))
theorem g_Blocks_Sum_cost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Blocks.Sum.cost (x0 p) (x1 p) (x2 p)) :=
  (add (add (g_Addr_sumTime h1 (g_Addr_readTime (g_Addr_resWidth h0 h2) (constant 0)) (g_Blocks_Sum_price h1
    (g_Addr_resWidth h0 h2))) (g_Addr_saveTime (g_Addr_resWidth h0 h2) (g_Occ_Word_residualOps h0))) (constant 1))
theorem g_Blocks_queryTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Blocks.queryTime (x0 p) (x1 p)) :=
  (g_Addr_eachTime h0 (g_Addr_eachTime h0 (add (add (g_Addr_testTime h0 (g_Addr_testTime h0 (g_Addr_cap h0
    (g_Addr_resWidth h0 h1)))) (g_Addr_saveTime (g_Addr_resWidth h0 h1) (g_Occ_Word_residualOps h0))) (constant 1))))
theorem g_Calib_laneTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Calib.laneTime (x0 p) (x1 p)) :=
  (g_Addr_eachTime h0 (add (add (g_Calib_bodyTime h0 h1) (g_Addr_saveTime h1 (g_Occ_Word_residualOps h0))) (constant
    1)))
theorem g_Calib_blankTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Calib.blankTime (x0 p) (x1 p)) :=
  (g_Addr_eachTime h0 (add (add (g_Addr_cap h0 h1) (g_Addr_saveTime h1 (g_Occ_Word_residualOps h0))) (constant 1)))
theorem g_Depth_price {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Depth.price (x0 p)) :=
  (add (add (g_Addr_binTime (g_Addr_readTime (g_Depth_width h0) (constant 0)) (g_Addr_binTime (add (add (constant 1)
    (g_Addr_readTime (g_Depth_width h0) (constant 1))) (constant 1)) (add (add (constant 1) (g_Addr_readTime
    (g_Depth_width h0) (constant 1))) (constant 1)))) (g_Addr_saveTime (g_Depth_width h0) (constant 2))) (constant 1))
theorem g_Launch_ticks {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Launch.ticks (x0 p) (x1 p) (x2 p)) :=
  (add (add (add (add (g_Launch_seek h2) (g_Addr_readTime h1 h2)) (constant 1)) (g_Addr_saveTime h1
    (g_Occ_Word_residualOps h0))) (constant 1))
theorem g_Blocks_serve {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Blocks.serve (x0 p) (x1 p) (x2 p)) :=
  (add (g_Blocks_loan h0 (g_Addr_resWidth h0 h1) h2) (g_Addr_Weak_scoreTime h0 h1))
theorem g_Addr_Weak_seekTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.Weak.seekTime (x0 p) (x1 p)) :=
  (add (add (g_Addr_gridTime h0) (add (add (g_Addr_matrixTime h0 h1) (g_Addr_baseTime h0 (constant 5))) (constant 1)))
    (constant 1))
theorem g_Addr_matrixBill {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.matrixBill (x0 p) (x1 p)) :=
  (add (g_Addr_gridTime h0) (g_Addr_applyTime h0 (g_Addr_resWidth h0 h1) (constant 5) (g_Addr_matrixTime h0 h1) (mul
    h0 h0)))
theorem g_Addr_weightBill {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.weightBill (x0 p) (x1 p)) :=
  (g_Addr_applyTime h0 (g_Addr_resWidth h0 h1) (constant 0) (g_Addr_weightsTime h0 h1) h0)
theorem g_GraphOut_duration {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.GraphOut.duration (x0 p) (x1 p)) :=
  (add (add (g_GraphOut_edgesTime h0 h1) (g_GraphOut_nodeTime h0 h1)) (constant 1))
theorem g_Blocks_Sum_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Blocks.Sum.time (x0 p) (x1 p) (x2 p)) :=
  (add (add (add (add (add (mul h1 (add (g_Addr_resWidth h0 h2) (constant 1))) (constant 1)) (add (mul h1 (add
    (g_Addr_resWidth h0 h2) (constant 1))) (constant 1))) (add (g_Addr_resWidth h0 h2) (constant 1))) (add (add
    (g_Addr_resWidth h0 h2) (constant 1)) (constant 1))) (g_Blocks_Sum_cost h0 h1 h2))
theorem g_Calib_initTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Calib.initTime (x0 p) (x1 p)) :=
  (add (add (g_Calib_blankTime h0 h1) (add (add (g_Calib_blankTime h0 h1) (add (add (g_Calib_blankTime h0 h1) (add
    (add (g_Calib_blankTime h0 h1) (g_Calib_laneTime h0 h1)) (constant 1))) (constant 1))) (constant 1))) (constant
    1))
theorem g_Depth_cost {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Depth.cost (x0 p)) :=
  (add (add (g_Depth_price h0) (add (add (g_Key_per (g_Depth_width h0)) (constant 1)) (constant 1))) (constant 1))
theorem g_Launch_rowTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Launch.rowTime (x0 p) (x1 p) (x2 p)) :=
  (g_Addr_eachTime h0 (g_Launch_ticks h0 h1 h2))
theorem g_Blocks_Ask_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Blocks.Ask.time (x0 p) (x1 p) (x2 p)) :=
  (add (add (add (add (add (add (g_Blocks_queryTime h0 h1) (g_Addr_baseTime h0 (constant 5))) (constant 1)) (add (add
    h0 (constant 1)) (constant 1))) (add h0 (constant 1))) (g_Copy_time (g_Addr_Weak_memSize h0 (g_Addr_resWidth h0
    h1)))) (add (g_Blocks_serve h0 h1 h2) (constant 1)))
theorem g_Addr_Weak_askTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Addr.Weak.askTime (x0 p) (x1 p) (x2 p)) :=
  (add (add (g_Addr_Weak_seekTime h0 (g_Occ_Word_nextWidth h0 h1)) (g_Addr_Weak_portTime h0 (g_Addr_Weak_width h0 h1)
    h2)) (g_Addr_Weak_scoreTime h0 (g_Occ_Word_nextWidth h0 h1)))
theorem g_GraphOut_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.GraphOut.time (x0 p) (x1 p)) :=
  (add (add (add (add (mul h0 (add h0 (constant 2))) (constant 1)) (constant 1)) (add (add (add (g_Copy_time (mul h0
    (add h0 (constant 1)))) (constant 1)) (add (g_Addr_gridTime h0) (constant 1))) (add (g_GraphOut_duration h0 h1)
    (constant 1)))) (constant 1))
theorem g_Calib_bill {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Calib.bill (x0 p) (x1 p)) :=
  (g_Addr_applyTime h0 (g_Calib_width h0 h1) (constant 0) (g_Calib_initTime h0 (g_Calib_width h0 h1)) (mul (constant
    5) h0))
theorem g_Depth_Schedule_cost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Depth.Schedule.cost (x0 p) (x1 p)) :=
  (add (add (g_Depth_cost h1) (add (g_Depth_Unary_cost h0 (g_Depth_width h1)) (constant 1))) (constant 1))
theorem g_Launch_price {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Launch.price (x0 p) (x1 p)) :=
  (add (add (g_Launch_rowTime h0 h1 (constant 6)) (add (add (g_Launch_rowTime h0 h1 (constant 5)) (add (add
    (g_Launch_rowTime h0 h1 (constant 4)) (add (add (g_Launch_rowTime h0 h1 (constant 3)) (add (add (g_Launch_rowTime
    h0 h1 (constant 2)) (add (add (g_Launch_ticks h0 h1 (constant 1)) (g_Launch_ticks h0 h1 (constant 0))) (constant
    1))) (constant 1))) (constant 1))) (constant 1))) (constant 1))) (constant 1))
theorem g_Blocks_Stream_per {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Blocks.Stream.per (x0 p) (x1 p) (x2 p)) :=
  (add (add (g_Blocks_Ask_time h0 h1 h2) (constant 1)) (add (add (g_Blocks_Stream_field h0 (g_Addr_resWidth h0 h1))
    (constant 1)) (constant 1)))
theorem g_Addr_Weak_roundTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Addr.Weak.roundTime (x0 p) (x1 p) (x2 p)) :=
  (add (add (g_Addr_Weak_copyTime h0 (g_Addr_Weak_width h0 h1)) (g_Addr_Weak_askTime h0 h1 h2)) (add (add
    (g_Change_time h0 (g_Addr_Weak_width h0 h1)) (constant 1)) (constant 1)))
theorem g_Calib_cost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Calib.cost (x0 p) (x1 p)) :=
  (add (add h0 (constant 1)) (add (g_Depth_Schedule_cost h0 h1) (add (add (g_elapsed (g_Calib_width h0 h1) (constant
    1) (constant 2)) (add (add (g_Calib_bill h0 h1) (add (add (g_elapsed (g_Calib_width h0 h1) (constant 2) (constant
    0)) (constant 1)) (constant 1))) (constant 1))) (constant 1))))
theorem g_Launch_cost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Launch.cost (x0 p) (x1 p)) :=
  (add (g_Launch_price h0 (g_Calib_width h0 h1)) (add (add (g_Launch_ticks h0 (g_Calib_width h0 h1) (constant 0)) (add
    (add (add (mul (constant 7) (add (g_Calib_width h0 h1) (constant 1))) (constant 1)) (add h0 (constant 1)))
    (constant 1))) (constant 1)))
theorem g_Blocks_Stream_duration {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Gate.Blocks.Stream.duration (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (add (g_Blocks_time h0 h1) (add (mul (mul h1 h1) (g_Blocks_Stream_per h0 h2 h3)) (constant 1))) (add (add (mul
    (mul h1 h1) (g_Blocks_Stream_field h0 (g_Addr_resWidth h0 h2))) (constant 1)) (constant 1)))
theorem g_Addr_Weak_totalTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Gate.Addr.Weak.totalTime (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (g_Addr_weightBill h0 (g_Occ_Word_nextWidth h0 h1)) (add (add (mul h3 (g_Addr_Weak_roundTime h0 h1 h2))
    (constant 1)) (constant 1)))
theorem g_Blocks_Strong_duration {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Gate.Blocks.Strong.duration (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (add (add (add (g_Copy_time (mul h1 (add h0 (constant 1)))) (add (g_Addr_matrixBill h0 (g_Occ_Word_nextWidth h0
    h2)) (constant 1))) (add (g_Blocks_Stream_duration h0 h1 (g_Occ_Word_nextWidth h0 h2) h3) (constant 1))) (add
    (g_Blocks_Sum_time h0 (mul h1 h1) (g_Occ_Word_nextWidth h0 h2)) (constant 1))) (constant 1))
theorem g_Blocks_Loop_handTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Gate.Blocks.Loop.handTime (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (add (add (add (g_Copy_time (g_Addr_Weak_memSize h0 (g_Addr_Weak_width h0 h1))) (constant 1)) (add
    (g_Blocks_Strong_duration h0 h2 h1 h3) (constant 1))) (add (g_Blocks_Drain_time h0 (g_Addr_Weak_width h0 h1) h2)
    (constant 1))) (constant 1))
theorem g_Blocks_Loop_roundTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Blocks.Loop.roundTime (x0 p) (x1 p) (x2 p)) :=
  (add (g_Blocks_Loop_handTime h0 h1 h0 h2) (add (g_Change_time h0 (g_Addr_Weak_width h0 h1)) (constant 1)))
theorem g_Blocks_Loop_totalTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Gate.Blocks.Loop.totalTime (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (g_Addr_weightBill h0 (g_Occ_Word_nextWidth h0 h1)) (add (add (mul h3 (g_Blocks_Loop_roundTime h0 h1 h2))
    (constant 1)) (constant 1)))
theorem g_Calib_Route_budget {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Calib.Route.budget (x0 p) (x1 p) (x2 p)) :=
  (add (g_Calib_cost h0 h1) (add (add (add (add h0 (add (add h0 (constant 1)) (constant 1))) (add
    (g_Blocks_Loop_totalTime h0 (g_Calib_bits h0 h1) (constant 0) h0) (mul h0 (mul (mul h0 h0) h2)))) (constant 1))
    (constant 1)))
theorem g_GraphOut_budget {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.GraphOut.budget (x0 p) (x1 p) (x2 p)) :=
  (add (g_Calib_Route_budget h0 h1 h2) (g_GraphOut_time h0 (g_Calib_width h0 h1)))
end GraphRegularity.Gate.Trial.Growth
