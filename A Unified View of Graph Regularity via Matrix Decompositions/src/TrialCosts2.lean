import TrialCosts1
namespace GraphRegularity.Gate.Trial.Growth
theorem g_Key_per {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Key.per (x0 p)) :=
  (add (add (add (add h0 (constant 1)) (add h0 (constant 1))) (add (g_Divider_budget h0) (add (add h0 (constant 1))
    (constant 1)))) (constant 1))
theorem g_Reduce_last {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Reduce.last (x0 p)) :=
  (add (g_Divider_budget h0) (add (add (add h0 (constant 1)) (add (g_Divider_budget h0) (add (add h0 (constant 1))
    (constant 1)))) (constant 1)))
theorem g_Machine_adjOps {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Machine.adjOps (x0 p)) :=
  (add (mul (constant 4) (g_Machine_pairOps h0)) (constant 6))
theorem g_Euclid_pass {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Euclid.pass (x0 p)) :=
  (add (g_Nonzero_time h0) (add (add (g_Divider_budget h0) (add (add h0 (constant 1)) (constant 1))) (constant 1)))
theorem g_Machine_maxScore {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Machine.maxScore (x0 p) (x1 p)) :=
  (mul (g_Cost_innerBudget h0 h1) (mul (mul (constant 4) h0) h1))
theorem g_Machine_WL_readWidth {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Machine.WL.readWidth (x0 p) (x1 p)) :=
  (g_Machine_Expr_width (g_Machine_WL_sumOps h0) h1)
theorem g_Machine_WL_tauOps {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Machine.WL.tauOps (x0 p)) :=
  (add (g_Machine_WL_sumOps h0) (constant 6))
theorem g_Cost_polar {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Cost.polar (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (add (g_Cost_bilinear h0 h1 h2 h3) (g_Cost_bilinear h0 h1 h2 h3)) (constant 1))
theorem g_Cost_width {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Cost.width (x0 p) (x1 p)) :=
  (add (g_Cost_minorBits h0 h1) (g_Cost_minorBits h0 h1))
theorem g_LearnRun_Feed_span {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Feed.span (x0 p) (x1 p)) :=
  (add (g_LearnRun_Feed_hlen h1) (g_LearnRun_Feed_size h0 h1))
theorem g_Axis_Rows_slot {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Axis.Rows.slot (x0 p) (x1 p)) :=
  (add (g_Axis_size h0 h1) (constant 1))
theorem g_Axis_Scan_endTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Axis.Scan.endTime (x0 p) (x1 p) (x2 p)) :=
  (add (add (add (add (g_Axis_size h0 h1) (constant 1)) (constant 1)) (add h2 (constant 1))) (constant 1))
theorem g_Axis_Scan_eraseTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Axis.Scan.eraseTime (x0 p) (x1 p) (x2 p)) :=
  (add (add (g_Axis_size h0 h1) (add (g_Axis_size h0 h1) (add h2 (constant 1)))) (constant 1))
theorem g_Axis_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Axis.time (x0 p) (x1 p)) :=
  (add (add (add (add (g_Copy_time (mul (mul h0 h0) (add h1 (constant 1)))) (add (g_Copy_time (g_Axis_size h0 h1))
    (constant 1))) (add (g_Copy_time (g_Axis_size h0 h1)) (constant 1))) (add (g_Copy_time (mul (add (constant 2) h0)
    (add h1 (constant 1)))) (constant 1))) (constant 1))
theorem g_Axis_Scan_popTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Axis.Scan.popTime (x0 p) (x1 p)) :=
  (add (add (add (g_Axis_size h0 h1) (constant 1)) (add (g_Axis_size h0 h1) (constant 1))) (constant 1))
theorem g_Axis_Scan_pushTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Axis.Scan.pushTime (x0 p) (x1 p)) :=
  (add (add (g_Axis_size h0 h1) (constant 1)) (constant 1))
theorem g_Machine_WL_slate {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Machine.WL.slate (x0 p) (x1 p)) :=
  (add (add (add h0 (add h1 (constant 4))) (g_Cost_listSize h1 (square h0))) (g_Machine_WL_playBits h0 (mul
    (g_Algorithmic_trials h0) h0)))
theorem g_Compact_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Compact.time (x0 p) (x1 p)) :=
  (add (mul h0 (g_Compact_per h1)) (add (add (mul h0 (add h1 (constant 1))) (constant 1)) (constant 1)))
theorem g_Trial_stripeCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Trial.stripeCost (x0 p)) :=
  (g_Trial_Box_repeatTime h0 (g_Trial_Box_repeatTime h0 (g_Trial_cellTime h0)))
theorem g_Trial_maskCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.maskCost (x0 p) (x1 p)) :=
  (g_Addr_testTime h0 (g_Addr_testTime h0 h1))
theorem g_Trial_Unary_applyCost (h0 : Bool) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.Unary.applyCost h0 (x1 p) (x2 p)) :=
  (choice h0 (g_Addr_scaleTime h2 h1) (add (add (g_Addr_addCost h1) (g_Addr_addCost h2)) (constant 1)))
theorem g_Addr_chooseTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.chooseTime (x0 p) (x1 p)) :=
  (add (add (add (add (g_Addr_scaleTime h0 h0) (add (add (g_Addr_addCost h0) (g_Addr_addCost h0)) (constant 1)))
    (constant 1)) (add (add (add (add (add (mul h0 (add h0 (constant 1))) h0) (constant 1)) (add (add (mul h0 (add h0
    (constant 1))) h0) (constant 1))) (add h1 (constant 1))) (constant 1))) (constant 1))
theorem g_Addr_sumTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Addr.sumTime (x0 p) (x1 p) (x2 p)) :=
  (add (add (g_Addr_eachTime h0 (constant 1)) (add (add h1 (g_Addr_eachTime h0 h2)) (constant 1))) (constant 1))
theorem g_Trial_preM {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.preM (x0 p) (x1 p) (x2 p)) :=
  (add (add (g_Trial_place h0 h1 h2) (g_Addr_scaleTime h0 h0)) (constant 1))
theorem g_Orbit_cost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Orbit.cost (x0 p) (x1 p)) :=
  (add (add (g_Launch_seek h1) (g_Addr_readTime h0 h1)) (constant 1))
theorem g_LearnRun_indexTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.indexTime (x0 p) (x1 p) (x2 p)) :=
  (add (add (add (add (g_LearnRun_pointer h0 h2) (g_Addr_addCost h0)) (constant 1)) (g_Addr_readTime h1 (add (add
    (constant 5) (mul h2 h0)) h0))) (constant 1))
theorem g_Trial_timeV {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Gate.Trial.timeV (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (add (add (add (g_Trial_place h0 h2 h3) (g_Addr_addCost h0)) (constant 1)) (g_Addr_readTime h1 (add (add h2
    (mul h3 h0)) h0))) (constant 1))
theorem g_Orbit_grab {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Orbit.grab (x0 p) (x1 p)) :=
  (add (add (add (add (g_Launch_seek (constant 5)) (g_Addr_addCost h0)) (constant 1)) (g_Addr_readTime h1 (add
    (constant 5) h0))) (constant 1))
theorem g_Addr_cap {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.cap (x0 p) (x1 p)) :=
  (add (add (add (add (g_Addr_baseTime h0 (constant 5)) (add (add (g_Addr_scaleTime h0 h0) (g_Addr_addCost h0))
    (constant 1))) (constant 1)) (g_Addr_readTime h1 (g_Addr_span h0))) (constant 1))
theorem g_Round_per {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Round.per (x0 p)) :=
  (add (add (add h0 (constant 1)) (add (add (add h0 (constant 1)) (add (add (g_Key_per h0) (constant 1)) (add (add h0
    (constant 1)) (constant 1)))) (add h0 (constant 1)))) (constant 1))
theorem g_Machine_precision {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Machine.precision (x0 p) (x1 p)) :=
  (add (g_Machine_Expr_width (g_Machine_adjOps h0) h1) (constant 1))
theorem g_Reduce_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Reduce.time (x0 p)) :=
  (add (g_Copy_time h0) (add (add (g_Copy_time h0) (add (add (mul (add (mul (constant 2) h0) (constant 1))
    (g_Euclid_pass h0)) (add (g_Reduce_last h0) (constant 1))) (constant 1))) (constant 1)))
theorem g_Machine_learnBits {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Machine.learnBits (x0 p) (x1 p)) :=
  (add (add (add h0 h1) (mul (mul (constant 4) h0) h1)) (g_Machine_WL_playBits h0 (g_Machine_maxScore h0 h1)))
theorem g_Machine_WL_certWidth {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Machine.WL.certWidth (x0 p) (x1 p)) :=
  (add (g_Machine_WL_readWidth h0 (add h1 h1)) (add h1 h1))
theorem g_Machine_WL_tailWidth {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Machine.WL.tailWidth (x0 p) (x1 p)) :=
  (add (g_Machine_WL_readWidth h0 (g_Machine_Expr_width (constant 7) h1)) h1)
theorem g_Machine_WL_tauBits {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Machine.WL.tauBits (x0 p) (x1 p) (x2 p)) :=
  (g_Machine_Expr_width (g_Machine_WL_tauOps h0) (g_Machine_WL_initialBits h1 h2))
theorem g_Cost_outSize {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Cost.outSize (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (add h3 (add (add (add (add (g_Cost_bilinear h0 h1 h2 h3) (constant 0)) (constant 1)) (g_Cost_polar h0 h1 h2
    h3)) h3)) (constant 1))
theorem g_Cost_stored {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Cost.stored (x0 p) (x1 p) (x2 p)) :=
  (g_Cost_width (mul (constant 2) h0) (g_Cost_polar h0 h1 h2 (constant 0)))
theorem g_Axis_Work_cost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Axis.Work.cost (x0 p) (x1 p) (x2 p)) :=
  (add (add (g_Axis_time h0 h1) (add h2 (constant 1))) (add (add (g_Addr_Weak_memSize h0 h1) (constant 1)) (constant
    1)))
theorem g_Compact_charge {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Compact.charge (x0 p) (x1 p) (x2 p)) :=
  (add (g_Compact_time h1 h2) (add (add (g_Compact_time (mul h0 h0) h2) (add (add h2 (constant 1)) (constant 1)))
    (constant 1)))
theorem g_Trial_allCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Trial.allCost (x0 p)) :=
  (g_Trial_Box_join (g_Addr_addCost h0) (g_Trial_Box_join (g_Trial_stripeCost h0) h0))
theorem g_Trial_Unary_opCost (h0 : Bool) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.Unary.opCost h0 (x1 p) (x2 p)) :=
  (g_Trial_Box_join (g_Trial_Unary_applyCost h0 h1 h2) (g_Trial_Box_join h1 h2))
end GraphRegularity.Gate.Trial.Growth
