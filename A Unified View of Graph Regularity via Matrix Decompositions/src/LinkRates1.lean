import LinkPrice
namespace GraphRegularity.Gate.Trial.Handoff.Price
variable {ι : Type} {s : ι → ℕ}
theorem g_Trial_Box_join {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Box.join (x0 p) (x1 p)) :=
  (add h0 (add h1 (constant 1)))
theorem g_width {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.width (x0 p)) :=
  (add (mul h0 h0) (constant 1))
theorem g_bound {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.bound (x0 p) (x1 p)) :=
  (add (add (add (mul (mul (constant 4) h1) (add h0 (constant 1))) (mul (constant 8) (square h0))) (mul (constant 19)
    h0)) (constant 13))
theorem g_Edges_time {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Edges.time (x0 p)) :=
  (add (add (mul (mul (constant 3) h0) h0) (mul (constant 4) h0)) (constant 3))
theorem g_Trial_Handoff_graphCost {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.graphCost (x0 p) (x1 p)) :=
  (add (mul (mul h0 h0) (add h1 (constant 1))) (add (add (mul h0 h0) (constant 1)) (constant 1)))
theorem g_Trial_Box_repeatTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Box.repeatTime (x0 p) (x1 p)) :=
  (add (mul h0 (add h1 (constant 2))) (constant 1))
theorem g_Copy_time {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Copy.time (x0 p)) :=
  (add (add h0 (constant 1)) (add h0 (constant 1)))
theorem g_Trial_Handoff_Exhaust_span {x0 : ι → ℕ} (h0 : Poly s x0)
    (extra : Poly s (fun p => 2^(x0 p))) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.Exhaust.span (x0 p)) :=
  (mul extra (add h0 (constant 1)))
theorem g_Trial_Handoff_divisions {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.divisions (x0 p) (x1 p)) :=
  (add (constant 1) (mul (mul (constant 2) h1) (clog h0)))
theorem g_Trial_Handoff_room {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.room (x0 p) (x1 p)) :=
  (add h0 h1)
theorem g_Addr_Weak_memSize {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Addr.Weak.memSize (x0 p) (x1 p)) :=
  (add (mul (add (constant 2) (mul (constant 5) h0)) (add h1 (constant 1))) (mul (mul h0 h0) (add h1 (constant 1))))
theorem g_Key_K {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Key.K (x0 p)) :=
  (add (add (add h0 (constant 1)) h0) (constant 1))
theorem g_Machine_Expr_width {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Machine.Expr.width (x0 p) (x1 p)) :=
  (add (mul h0 (add h1 (constant 1))) h1)
theorem g_Key_Turn_time {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (_h1 : Poly s x1) {x2 : ι → ℕ} (_h2 : Poly s x2)
    (extra : Poly s (fun p => Join.cap (x0 p) (x2 p) (x1 p))) :
  Poly s (fun p => GraphRegularity.Gate.Key.Turn.time (x0 p) (x1 p) (x2 p)) :=
  (add (add h0 (constant 1)) (add (mul extra (add h0 (constant 2))) (constant 1)))
theorem g_Key_capacity {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (_h1 : Poly s x1) {x2 : ι → ℕ} (_h2 : Poly s x2)
    (extra : Poly s (fun p => Join.cap (x0 p) (x1 p) (x2 p))) :
  Poly s (fun p => GraphRegularity.Gate.Key.capacity (x0 p) (x1 p) (x2 p)) :=
  (add (add h0 (constant 1)) (mul extra (add h0 (constant 1))))
theorem g_Key_Write_time {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Key.Write.time (x0 p)) :=
  (add (add h0 (constant 1)) (add h0 (constant 1)))
theorem g_Key_checks {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) :
  Poly s (fun p => GraphRegularity.Gate.Key.checks (x0 p) (x1 p) (x2 p)) :=
  (add (add (mul h1 (add (add (add h0 (constant 1)) (add h0 (constant 1))) (constant 1))) (constant 1)) (add (add (mul
    h1 (add h0 (constant 1))) h2) (constant 1)))
theorem g_Divider_budget {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Divider.budget (x0 p)) :=
  (add (add h0 (constant 1)) (add (mul h0 (add (mul (constant 2) h0) (constant 3))) (constant 1)))
theorem g_Raw_cap {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Raw.cap (x0 p)) :=
  (add (add (mul (constant 12) (square h0)) (mul (constant 34) h0)) (constant 24))
theorem g_Pad_time {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Pad.time (x0 p)) :=
  (add (add (add (mul (constant 3) h0) (constant 1)) (add (add (mul (constant 3) h0) (constant 1)) (constant 1))) (add
    (add (mul (constant 3) h0) (constant 1)) (constant 1)))
theorem g_Nonzero_time {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Nonzero.time (x0 p)) :=
  (add (add h0 (constant 1)) (add h0 (constant 1)))
theorem g_Addr_addCost {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Addr.addCost (x0 p)) :=
  (add (add (add h0 (constant 1)) (add h0 (constant 1))) (constant 1))
theorem g_Addr_span {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Addr.span (x0 p)) :=
  (add (constant 2) (add (mul (add (constant 5) h0) h0) h0))
theorem g_readCost {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.readCost (x0 p) (x1 p)) :=
  (add (mul (constant 2) (mul (add h1 (constant 1)) (add h0 (constant 1)))) (constant 1))
theorem g_Addr_loopTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Addr.loopTime (x0 p) (x1 p)) :=
  (add (mul h0 (add h1 (constant 1))) (constant 1))
theorem g_Addr_binTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Addr.binTime (x0 p) (x1 p)) :=
  (add (add (constant 1) (add (add h1 h0) (constant 1))) (constant 1))
theorem g_Join_scanTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Join.scanTime (x0 p) (x1 p)) :=
  (add (mul h1 (add (mul (constant 2) h0) (constant 3))) (constant 1))
theorem g_Balanced_setup {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Balanced.setup (x0 p)) :=
  (add h0 (add (add (mul h0 (add h0 (constant 2))) (constant 1)) (constant 1)))
theorem g_Launch_seek {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Launch.seek (x0 p)) :=
  (add (constant 1) (mul h0 (constant 2)))
theorem g_Trial_Handoff_headCost {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.headCost (x0 p)) :=
  (add (add h0 (constant 1)) (mul (constant 4) (add h0 (constant 1))))
theorem g_Compact_per {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Compact.per (x0 p)) :=
  (add (add (add (add h0 (constant 1)) (constant 1)) (add h0 (constant 1))) (constant 1))
theorem g_Trial_Handoff_binaryTime {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.binaryTime (x0 p) (x1 p)) :=
  (add (add (mul h0 (add h1 (constant 2))) (constant 1)) (add h0 (constant 1)))
theorem g_Trial_Handoff_depthCost {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.depthCost (x0 p)) :=
  (add (mul h0 (add h0 (constant 2))) (add (add (mul (constant 2) h0) (constant 1)) (constant 1)))
theorem g_Trial_Handoff_packetTime {x0 : ι → ℕ} (h0 : Poly s x0) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.packetTime (x0 p)) :=
  (add (add (add h0 (constant 1)) (add h0 (constant 1))) (add (add (add h0 (constant 1)) (add h0 (constant 1)))
    (constant 1)))
theorem g_Trial_Handoff_extendCost {x0 : ι → ℕ} (h0 : Poly s x0) {x1 : ι → ℕ} (h1 : Poly s x1) {x2 : ι → ℕ} (h2 : Poly s x2) :
  Poly s (fun p => GraphRegularity.Gate.Trial.Handoff.extendCost (x0 p) (x1 p) (x2 p)) :=
  (g_Trial_Box_join (plug specG.2 h0 h1 h2) h1)
end GraphRegularity.Gate.Trial.Handoff.Price
