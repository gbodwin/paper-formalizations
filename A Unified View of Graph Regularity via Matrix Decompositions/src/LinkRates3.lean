import LinkRates2
namespace GraphRegularity.Gate.Trial.Handoff.Price
variable {ι : Type} {s : ι → ℕ}
theorem g_Trial_Handoff_allCost {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1)
    (extra : Poly s (fun p => 2^(x0 p))) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.allCost (x0 p) (x1 p)) :=
  (g_Trial_Box_join (add h0 (constant 1)) (g_Trial_Box_join (mul (constant 5) (add h1 (constant 1))) (g_Trial_Box_join
    (g_Trial_Handoff_graphCost h0 h1) (g_Trial_Handoff_Exhaust_buildCost h0 extra))))
theorem g_Trial_Handoff_widenCost {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.widenCost (x0 p) (x1 p) (x2 p)) :=
  (g_Trial_Box_join (g_Trial_Handoff_extendCost h0 h1 h2) (g_Trial_Box_join (g_Trial_Handoff_encodeCost h2)
    (g_Trial_Box_join (g_Copy_time (add (add h2 (constant 1)) (constant 1))) (g_Trial_Handoff_Pad_padTime h0
    (g_Trial_Handoff_target h0 h1 h2)))))
theorem g_Trim_time {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Trim.time (x0 p) (x1 p)) :=
  (add (g_Nonzero_time h1) (add (add (add (add (g_Reduce_time h1) h1) (constant 1)) (add (add h0 (constant 1)) (add
    (add h1 h1) (constant 2)))) (constant 2)))
theorem g_Key_tagTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) :
  Poly s (fun p => GraphRegularity.Gate.Key.tagTime (x0 p) (x1 p) (x2 p)) :=
  (add (add (g_Key_jumpCost h0 (mul h1 (constant 2))) (add (add (add (add (add (add (add h0 (constant 1)) (add h0
    (constant 1))) (add (mul (mul h1 (constant 2)) (add h0 (constant 1))) h0)) (constant 1)) (add (add (add (add h0
    (constant 1)) (add h0 (constant 1))) (add (mul (mul h1 (constant 2)) (add h0 (constant 1))) h0)) (constant 1)))
    (add h2 (constant 1))) (constant 1))) (constant 1))
theorem g_Key_countTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Key.countTime (x0 p) (x1 p)) :=
  (g_Addr_sumTime h0 (g_Addr_cap h0 h1) (g_Addr_testTime h0 (g_Addr_cap h0 h1)))
theorem g_Trial_Handoff_fallbackCost {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1)
    (extra : Poly s (fun p => 2^(x0 p))) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.fallbackCost (x0 p) (x1 p)) :=
  (g_Trial_Box_join (g_Trial_Handoff_allCost h0 h1 extra) (g_Run_duration h0 extra))
theorem g_Trial_Handoff_convertCost {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.convertCost (x0 p) (x1 p) (x2 p)) :=
  (g_Trial_Box_join (mul h2 (add h1 (constant 1))) (g_Trial_Box_join (g_Trial_Handoff_orderCost h0 h2)
    (g_Trial_Box_join (g_Trial_Handoff_graphCost h0 h1) (g_Trial_Box_join (g_Trial_Handoff_headCost h1)
    (g_Trial_Box_join (g_Trial_Handoff_gridTime h0 h2) (g_Trial_Handoff_widenCost h0 h1 (g_Trial_Handoff_divisions h0
    h2)))))))
theorem g_Scalar_time {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Scalar.time (x0 p)) :=
  (add (g_Raw_cap h0) (add (add (g_Pad_time h0) (add (add (g_Trim_time h0 (add (mul (constant 3) h0) (constant 1)))
    (constant 1)) (constant 1))) (constant 1)))
theorem g_Key_sumCost {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) :
  Poly s (fun p => GraphRegularity.Gate.Key.sumCost (x0 p) (x1 p) (x2 p)) :=
  (g_Addr_sumTime h0 (g_Addr_cap h0 h2) (g_Addr_testTime h0 (g_Key_tagTime h0 h1 (g_Addr_cap h0 h2))))
theorem g_Program_perOp {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Program.perOp (x0 p)) :=
  (add (add (add (add (add (add (constant 1) h0) (constant 1)) h0) (constant 1)) (g_Scalar_time h0)) (add (add h0
    (constant 1)) (constant 1)))
theorem g_Key_fieldCost {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) :
  Poly s (fun p => GraphRegularity.Gate.Key.fieldCost (x0 p) (x1 p) (x2 p)) :=
  (g_Addr_binTime (g_Addr_binTime (g_Addr_cap h0 h2) (g_Key_sumCost h0 h1 h2)) (g_Key_sumCost h0 h1 h2))
theorem g_Program_bill {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Program.bill (x0 p) (x1 p)) :=
  (add (mul (add h1 (constant 1)) (add h0 (constant 1))) (mul h1 (g_Program_perOp h0)))
theorem g_Addr_saveTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Addr.saveTime (x0 p) (x1 p)) :=
  (add (add (add (g_Program_bill h0 h1) (constant 1)) (add (add (add (add h0 (constant 1)) (constant 1)) (add (add h0
    (constant 1)) (constant 1))) (constant 1))) (constant 1))
theorem g_Key_unitTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) :
  Poly s (fun p => GraphRegularity.Gate.Key.unitTime (x0 p) (x1 p) (x2 p)) :=
  (add (add (g_Key_fieldCost h0 h1 h2) (g_Addr_saveTime h2 (g_Key_K h0))) (constant 1))
theorem g_Balanced_Buffer_ticks {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) :
  Poly s (fun p => GraphRegularity.Gate.Balanced.Buffer.ticks (x0 p) (x1 p) (x2 p)) :=
  (add (add (g_Orbit_cost h1 h2) (g_Addr_saveTime h1 (g_Key_K h0))) (constant 1))
theorem g_Balanced_Buffer_amountsTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Balanced.Buffer.amountsTime (x0 p) (x1 p)) :=
  (g_Addr_eachTime h0 (add (add (add (add (add (add (g_Launch_seek (constant 3)) (g_Addr_addCost h0)) (constant 1))
    (g_Addr_readTime h1 (add (constant 3) h0))) (constant 1)) (g_Addr_saveTime h1 (g_Key_K h0))) (constant 1)))
theorem g_Key_sideTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) :
  Poly s (fun p => GraphRegularity.Gate.Key.sideTime (x0 p) (x1 p) (x2 p)) :=
  (add (add (g_Addr_addCost (mul h1 (constant 2))) (g_Addr_loopTime (mul h1 (constant 2)) (g_Key_unitTime h0 h1 h2)))
    (constant 1))
theorem g_Balanced_Buffer_laneTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) :
  Poly s (fun p => GraphRegularity.Gate.Balanced.Buffer.laneTime (x0 p) (x1 p) (x2 p)) :=
  (g_Addr_eachTime h0 (g_Balanced_Buffer_ticks h0 h1 h2))
theorem g_Key_cost {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) :
  Poly s (fun p => GraphRegularity.Gate.Key.cost (x0 p) (x1 p) (x2 p)) :=
  (add (add (g_Key_sideTime h0 h1 (g_Key_width h0 h2)) (add (add (g_Key_countTime h0 (g_Key_width h0 h2))
    (g_Addr_saveTime (g_Key_width h0 h2) (g_Key_K h0))) (constant 1))) (constant 1))
theorem g_Balanced_Buffer_blankTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Balanced.Buffer.blankTime (x0 p) (x1 p)) :=
  (g_Addr_eachTime h0 (g_Balanced_Buffer_laneTime h0 h1 (constant 0)))
theorem g_Key_evaluate {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) :
  Poly s (fun p => GraphRegularity.Gate.Key.evaluate (x0 p) (x1 p) (x2 p)) :=
  (add (add (add (add h0 (constant 1)) (constant 1)) (g_Key_cost h0 h1 h2)) (add (add (add (mul (add (mul h1 (constant
    2)) (constant 1)) (g_Key_per (g_Key_width h0 h2))) (constant 1)) (constant 1)) (constant 1)))
theorem g_Balanced_Buffer_time {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Balanced.Buffer.time (x0 p) (x1 p)) :=
  (add (add (g_Balanced_Buffer_blankTime h0 h1) (add (add (g_Balanced_Buffer_laneTime h0 h1 (constant 0)) (add (add
    (g_Balanced_Buffer_laneTime h0 h1 (constant 0)) (add (add (g_Balanced_Buffer_laneTime h0 h1 (constant 2)) (add
    (add (g_Balanced_Buffer_laneTime h0 h1 (constant 2)) (add (add (g_Balanced_Buffer_amountsTime h0 h1) (add (add
    (g_Balanced_Buffer_ticks h0 h1 (constant 1)) (g_Balanced_Buffer_ticks h0 h1 (constant 0))) (constant 1)))
    (constant 1))) (constant 1))) (constant 1))) (constant 1))) (constant 1))) (constant 1))
theorem g_Key_rowTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) {x3 : ι → ℕ} (h3 : Poly s x3) :
  Poly s (fun p => GraphRegularity.Gate.Key.rowTime (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (add (g_Key_evaluate h0 h1 h2) (g_Key_checks (g_Key_size h0 h1 h2) h3 (constant 0))) (g_Key_putTime h0
    (g_Key_size h0 h1 h2)))
theorem g_Key_total {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) {x3 : ι → ℕ} (h3 : Poly s x3) :
  Poly s (fun p => GraphRegularity.Gate.Key.total (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (mul h3 (g_Key_rowTime h0 h1 h2 h3)) (add (add (mul h3 (add (g_Key_size h0 h1 h2) (constant 1))) (constant 1))
    (constant 1)))
theorem g_Key_nodeTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) {x3 : ι → ℕ} (h3 : Poly s x3)
    (extra : Poly s (fun p => Join.cap (x0 p) (x3 p) (x1 p))) :
  Poly s (fun p => GraphRegularity.Gate.Key.nodeTime (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (add (add (add (add h0 (constant 1)) (add h0 (constant 1))) (g_Join_bound h0 h3 h1 extra)) (add (add (mul extra
    (add h0 (constant 1))) (constant 1)) (constant 1))) (add (g_Key_total h0 h1 h2 (mul extra extra)) (add (add
    (g_Key_Write_time h0) (constant 1)) (constant 1))))
theorem g_Key_Post_forkTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) {x3 : ι → ℕ} (h3 : Poly s x3)
    (extra : Poly s (fun p => Join.cap (x0 p) (x3 p) (x1 p))) :
  Poly s (fun p => GraphRegularity.Gate.Key.Post.forkTime (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (add (add (g_Key_capacity h0 h3 h1 extra) (constant 1)) (constant 1)) (add (add (add (g_Key_capacity h0 h3 h1
    extra) (constant 1)) (constant 1)) (add (add (g_Key_nodeTime h0 h1 h2 h3 extra) (add (add (add (g_Key_capacity h0
    h3 h1 extra) (constant 1)) (constant 1)) (constant 1))) (constant 1))))
theorem g_Key_Post_cost {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) {x3 : ι → ℕ} (h3 : Poly s x3)
    (extra : Poly s (fun p => Join.cap (x0 p) (x3 p) (x1 p))) :
  Poly s (fun p => GraphRegularity.Gate.Key.Post.cost (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (g_Key_Post_leafTime h0 h3 h1 extra) (g_Key_Post_forkTime h0 h1 h2 h3 extra))
theorem g_Key_Finish_setup {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) {x3 : ι → ℕ} (h3 : Poly s x3)
    (extra : Poly s (fun p => Join.cap (x0 p) (x3 p) (x1 p))) :
  Poly s (fun p => GraphRegularity.Gate.Key.Finish.setup (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (add (add (mul (mul (constant 2) h0) (g_Key_Post_cost h0 h1 h2 h3 extra)) (add (add (g_Key_capacity h0 h3 h1
    extra) (constant 1)) (constant 1))) (add (g_Key_Turn_time h0 h1 h3 extra) (constant 1))) (constant 1))
theorem g_Key_Finish_time {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) {x3 : ι → ℕ} (h3 : Poly s x3)
    (extra : Poly s (fun p => Join.cap (x0 p) (x3 p) (x1 p))) :
  Poly s (fun p => GraphRegularity.Gate.Key.Finish.time (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (g_Key_Finish_setup h0 h1 h2 h3 extra) (g_Run_duration h0 extra))
theorem g_Balanced_Route_time {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) {x3 : ι → ℕ} (h3 : Poly s x3)
    (extra : Poly s (fun p => Join.cap (x0 p) (x3 p) (x1 p))) :
  Poly s (fun p => GraphRegularity.Gate.Balanced.Route.time (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (add (g_Balanced_budget h0) (add (add h1 (constant 1)) (constant 1))) (g_Key_Finish_time h0 h1 h2 h3 extra))
theorem g_Trial_Handoff_routeCost {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) {x3 : ι → ℕ} (h3 : Poly s x3)
    (extra : Poly s (fun p => Join.cap (x0 p) (x3 p) (x1 p))) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.routeCost (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (add (add (g_Key_width h0 h2) (constant 1)) (add (g_Balanced_Buffer_time h0 (g_Key_width h0 h2)) (add (add (mul
    (add h0 (constant 3)) (add (g_Key_width h0 h2) (constant 1))) (constant 1)) (constant 1)))) (g_Balanced_Route_time
    h0 h1 h2 h3 extra))
theorem g_Trial_Handoff_successCost {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2)
    (extra : Poly s (fun p => Join.cap (x0 p) (divisions (x0 p) (x2 p)) (x2 p))) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.successCost (x0 p) (x1 p) (x2 p)) :=
  (g_Trial_Box_join (g_Trial_Handoff_convertCost h0 h1 h2) (g_Trial_Box_join (g_Trial_Handoff_routeCost h0 h2
    (g_Trial_Handoff_room h1 (g_Trial_Handoff_divisions h0 h2)) (g_Trial_Handoff_divisions h0 h2) extra)
    (g_Trial_Handoff_cleanCost h0 h2 (g_Trial_Handoff_room h1 (g_Trial_Handoff_divisions h0 h2)))))
end GraphRegularity.Gate.Trial.Handoff.Price
