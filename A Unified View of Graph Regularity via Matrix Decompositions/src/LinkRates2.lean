import LinkRates1
namespace GraphRegularity.Gate.Trial.Handoff.Price
variable {ι : Type} {s : ι → ℕ}
theorem g_Run_returnTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Run.returnTime (x0 p) (x1 p)) :=
  (add (add (add (mul (add h1 (constant 1)) (add (g_width h0) (constant 1))) (constant 1)) (add (add (mul (add h1
    (constant 1)) (add h0 (constant 1))) h0) (constant 3))) (constant 1))
theorem g_perRow {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.perRow (x0 p) (x1 p)) :=
  (add (add (g_bound h0 h1) (mul (constant 4) h1)) (constant 6))
theorem g_Pool_per {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Pool.per (x0 p)) :=
  (add (add (add (mul (constant 2) h0) (constant 2)) (add (add (g_Edges_time h0) (add (add (add (mul (g_width h0) (add
    (g_width h0) (constant 2))) (constant 1)) (add (g_width h0) (constant 1))) (constant 1))) (constant 1))) (constant
    1))
theorem g_Trial_Handoff_Exhaust_moreCost {x0 : ι → ℕ} (h0 : Poly s x0)
    (extra : Poly s (fun p => 2^(x0 p))) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.Exhaust.moreCost (x0 p)) :=
  (g_Trial_Box_join (g_Copy_time (g_Trial_Handoff_Exhaust_span h0 extra)) (g_Trial_Box_join (g_Copy_time
    (g_Trial_Handoff_Exhaust_span h0 extra)) (g_Trial_Box_join (g_Copy_time (g_Trial_Handoff_Exhaust_span h0 extra))
    (g_Copy_time (g_Trial_Handoff_Exhaust_span h0 extra)))))
theorem g_Key_width {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Key.width (x0 p) (x1 p)) :=
  (add (g_Machine_Expr_width (g_Key_K h0) h1) (constant 1))
theorem g_Key_putTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Key.putTime (x0 p) (x1 p)) :=
  (add (add (g_Key_Write_time h1) (add (add (g_Key_Write_time h0) (constant 1)) (constant 1))) (constant 1))
theorem g_Key_Leaf_time {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Key.Leaf.time (x0 p)) :=
  (add (add (mul (constant 3) h0) (constant 3)) (add (add (g_Copy_time (mul (constant 2) (add h0 (constant 1)))) (add
    (add (add h0 (constant 1)) (add (g_Key_Write_time h0) (constant 1))) (constant 1))) (constant 1)))
theorem g_Key_per {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Key.per (x0 p)) :=
  (add (add (add (add h0 (constant 1)) (add h0 (constant 1))) (add (g_Divider_budget h0) (add (add h0 (constant 1))
    (constant 1)))) (constant 1))
theorem g_Reduce_last {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Reduce.last (x0 p)) :=
  (add (g_Divider_budget h0) (add (add (add h0 (constant 1)) (add (g_Divider_budget h0) (add (add h0 (constant 1))
    (constant 1)))) (constant 1)))
theorem g_Euclid_pass {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Euclid.pass (x0 p)) :=
  (add (g_Nonzero_time h0) (add (add (g_Divider_budget h0) (add (add h0 (constant 1)) (constant 1))) (constant 1)))
theorem g_Addr_testTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Addr.testTime (x0 p) (x1 p)) :=
  (add (add (add (add (add (add (g_Addr_addCost h0) (constant 1)) (g_Addr_addCost h0)) (constant 1)) (constant 1))
    (add (add (add (add (add (mul (constant 2) h0) (constant 1)) (constant 1)) (add (add (mul (constant 2) h0)
    (constant 1)) (constant 1))) (add h1 (constant 1))) (constant 1))) (constant 1))
theorem g_Addr_baseTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Addr.baseTime (x0 p) (x1 p)) :=
  (add (constant 3) (mul h1 (add (g_Addr_addCost h0) (constant 1))))
theorem g_Addr_readTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Addr.readTime (x0 p) (x1 p)) :=
  (add (add (g_readCost h0 h1) (add (add (add h0 (add (add h0 (constant 1)) (constant 1))) (constant 1)) (constant
    1))) (constant 1))
theorem g_Addr_scaleTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Addr.scaleTime (x0 p) (x1 p)) :=
  (add (add (g_Addr_addCost h1) (g_Addr_loopTime h1 (g_Addr_addCost h0))) (constant 1))
theorem g_Addr_eachTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Addr.eachTime (x0 p) (x1 p)) :=
  (add (add (g_Addr_addCost h0) (g_Addr_loopTime h0 h1)) (constant 1))
theorem g_Join_per {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Join.per (x0 p) (x1 p)) :=
  (add (add (add (add (add (add h0 (constant 1)) (add h0 (constant 1))) (g_Join_scanTime h0 h1)) (add h0 (constant
    1))) (add (mul h1 (add h0 (constant 1))) (constant 1))) (constant 1))
theorem g_Balanced_budget {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Balanced.budget (x0 p)) :=
  (add (g_Balanced_setup h0) (add (mul (mul (constant 2) (mul (constant 2) h0)) (add (mul (constant 4) h0) (constant
    8))) (constant 1)))
theorem g_Trial_Handoff_Pad_padTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.Pad.padTime (x0 p) (x1 p)) :=
  (add (add (g_Compact_per h1) (add (g_Compact_per h1) (add (g_Compact_per h1) (mul h0 (g_Compact_per h1))))) (add
    (add (mul (add h0 (constant 3)) (add h1 (constant 1))) (constant 1)) (constant 1)))
theorem g_Trial_Handoff_encodeCost {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.encodeCost (x0 p)) :=
  (g_Trial_Box_join (g_Addr_addCost h0) (g_Trial_Handoff_binaryTime (add h0 (constant 1)) h0))
theorem g_Trial_Handoff_gridTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.gridTime (x0 p) (x1 p)) :=
  (g_Trial_Box_join (g_Addr_addCost h0) (g_Trial_Box_join (g_Trial_Handoff_depthCost h0) (g_Trial_Box_join (plug
    gridG.2 h1 (clog h0) (constant 0)) (clog h0))))
theorem g_Trial_Handoff_orderCost {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.orderCost (x0 p) (x1 p)) :=
  (add (mul h1 (g_Trial_Handoff_packetTime h0)) (constant 1))
theorem g_budget {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.budget (x0 p) (x1 p)) :=
  (add (add h1 (constant 1)) (add (mul h1 (g_perRow h0 (add h1 (constant 1)))) (constant 1)))
theorem g_Pool_totalTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Pool.totalTime (x0 p) (x1 p)) :=
  (add (add h0 (constant 1)) (add (g_Pool_per h0) (add (mul h1 (add (g_Pool_per h0) (constant 1))) (constant 1))))
theorem g_Trial_Handoff_Exhaust_buildCost {x0 : ι → ℕ} (h0 : Poly s x0)
    (extra : Poly s (fun p => 2^(x0 p))) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.Exhaust.buildCost (x0 p)) :=
  (g_Trial_Box_repeatTime h0 (g_Trial_Handoff_Exhaust_moreCost h0 extra))
theorem g_Trial_Handoff_cleanCost {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.cleanCost (x0 p) (x1 p) (x2 p)) :=
  (g_Trial_Box_join (mul h1 (constant 2)) (g_Trial_Box_join (g_Addr_Weak_memSize h0 (g_Key_width h0 h2)) (mul h1 (add
    (add h0 (constant 1)) (add h0 (constant 1))))))
theorem g_Key_size {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) :
  Poly s (fun p => GraphRegularity.Gate.Key.size (x0 p) (x1 p) (x2 p)) :=
  (mul (add (mul h1 (constant 2)) (constant 1)) (g_Key_width h0 h2))
theorem g_Trial_Handoff_target {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.target (x0 p) (x1 p) (x2 p)) :=
  (g_Key_width h0 (g_Trial_Handoff_room h1 h2))
theorem g_Key_Post_leafTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2)
    (extra : Poly s (fun p => Join.cap (x0 p) (x1 p) (x2 p))) :
  Poly s (fun p => GraphRegularity.Gate.Key.Post.leafTime (x0 p) (x1 p) (x2 p)) :=
  (add (add (add h0 (constant 1)) (constant 1)) (add (add h0 (constant 1)) (add (g_Key_Leaf_time h0) (add (add (add
    (g_Key_capacity h0 h1 h2 extra) (constant 1)) (constant 1)) (constant 1)))))
theorem g_Reduce_time {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Reduce.time (x0 p)) :=
  (add (g_Copy_time h0) (add (add (g_Copy_time h0) (add (add (mul (add (mul (constant 2) h0) (constant 1))
    (g_Euclid_pass h0)) (add (g_Reduce_last h0) (constant 1))) (constant 1))) (constant 1)))
theorem g_Orbit_cost {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Orbit.cost (x0 p) (x1 p)) :=
  (add (add (g_Launch_seek h1) (g_Addr_readTime h0 h1)) (constant 1))
theorem g_Addr_cap {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Addr.cap (x0 p) (x1 p)) :=
  (add (add (add (add (g_Addr_baseTime h0 (constant 5)) (add (add (g_Addr_scaleTime h0 h0) (g_Addr_addCost h0))
    (constant 1))) (constant 1)) (g_Addr_readTime h1 (g_Addr_span h0))) (constant 1))
theorem g_Key_jumpCost {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Key.jumpCost (x0 p) (x1 p)) :=
  (add (add (add (add (g_Addr_addCost h0) (constant 1)) (constant 1)) (add (add (add (add (g_Addr_addCost h0)
    (constant 1)) (constant 1)) (add (add (g_Addr_scaleTime h0 h1) (add (add (g_Addr_addCost h1) (g_Addr_addCost h0))
    (constant 1))) (constant 1))) (constant 1))) (constant 1))
theorem g_Addr_sumTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) :
  Poly s (fun p => GraphRegularity.Gate.Addr.sumTime (x0 p) (x1 p) (x2 p)) :=
  (add (add (g_Addr_eachTime h0 (constant 1)) (add (add h1 (g_Addr_eachTime h0 h2)) (constant 1))) (constant 1))
theorem g_Join_bound {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (_h1 : Poly s x1) {x2 : ι → ℕ} (_h2 : Poly s x2)
    (extra : Poly s (fun p => Join.cap (x0 p) (x1 p) (x2 p))) :
  Poly s (fun p => GraphRegularity.Gate.Join.bound (x0 p) (x1 p) (x2 p)) :=
  (add (mul extra (g_Join_per h0 extra)) (constant 1))
theorem g_Run_duration {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Run.duration (x0 p) (x1 p)) :=
  (add (g_Pool_totalTime h0 h1) (add (add (g_budget (g_width h0) h1) (add (g_Run_returnTime h0 h1) (constant 1)))
    (constant 1)))
end GraphRegularity.Gate.Trial.Handoff.Price
