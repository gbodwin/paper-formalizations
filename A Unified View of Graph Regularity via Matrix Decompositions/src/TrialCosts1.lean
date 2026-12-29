import TrialGrowth
namespace GraphRegularity.Gate.Trial.Growth
theorem g_Trial_Box_join {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.Box.join (x0 p) (x1 p)) :=
  (add h0 (add h1 (constant 1)))
theorem g_Addr_addCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Addr.addCost (x0 p)) :=
  (add (add (add h0 (constant 1)) (add h0 (constant 1))) (constant 1))
theorem g_Addr_loopTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.loopTime (x0 p) (x1 p)) :=
  (add (mul h0 (add h1 (constant 1))) (constant 1))
theorem g_Algorithmic_trials {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Algorithmic.trials (x0 p)) :=
  (add (mul h0 (square (add h0 (constant 1)))) (constant 1))
theorem g_Trial_Box_searchCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.Box.searchCost (x0 p) (x1 p)) :=
  (add (mul h0 (add h1 (constant 2))) (constant 1))
theorem g_Copy_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Copy.time (x0 p)) :=
  (add (add h0 (constant 1)) (add h0 (constant 1)))
theorem g_Addr_binTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.binTime (x0 p) (x1 p)) :=
  (add (add (constant 1) (add (add h1 h0) (constant 1))) (constant 1))
theorem g_Launch_seek {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Launch.seek (x0 p)) :=
  (add (constant 1) (mul h0 (constant 2)))
theorem g_readCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.readCost (x0 p) (x1 p)) :=
  (add (mul (constant 2) (mul (add h1 (constant 1)) (add h0 (constant 1)))) (constant 1))
theorem g_Divider_budget {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Divider.budget (x0 p)) :=
  (add (add h0 (constant 1)) (add (mul h0 (add (mul (constant 2) h0) (constant 3))) (constant 1)))
theorem g_Machine_pairOps {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Machine.pairOps (x0 p)) :=
  (add (add (mul h0 (constant 5)) (mul h0 (add (mul h0 (constant 3)) (constant 1)))) (constant 1))
theorem g_Raw_cap {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Raw.cap (x0 p)) :=
  (add (add (mul (constant 12) (square h0)) (mul (constant 34) h0)) (constant 24))
theorem g_Pad_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Pad.time (x0 p)) :=
  (add (add (add (mul (constant 3) h0) (constant 1)) (add (add (mul (constant 3) h0) (constant 1)) (constant 1))) (add
    (add (mul (constant 3) h0) (constant 1)) (constant 1)))
theorem g_Nonzero_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Nonzero.time (x0 p)) :=
  (add (add h0 (constant 1)) (add h0 (constant 1)))
theorem g_Machine_Expr_width {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Machine.Expr.width (x0 p) (x1 p)) :=
  (add (mul h0 (add h1 (constant 1))) h1)
theorem g_Machine_WL_playBits {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Machine.WL.playBits (x0 p) (x1 p)) :=
  (add (add h1 (mul h0 (add h1 (constant 1)))) h0)
theorem g_Cost_innerBudget {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Cost.innerBudget (x0 p) (x1 p)) :=
  (add (mul h0 (square (add (mul (mul (constant 4) h0) h1) (constant 1)))) (constant 1))
theorem g_Machine_WL_sumOps {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Machine.WL.sumOps (x0 p)) :=
  (mul h0 (add h0 (constant 1)))
theorem g_LearnRun_Feed_size {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Feed.size (x0 p) (x1 p)) :=
  (mul h0 (add h1 (constant 1)))
theorem g_Cost_bilinear {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Cost.bilinear (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (add (mul h0 (add (add h2 (add (add (add h3 h3) (add h3 h3)) (constant 1))) (constant 1))) (mul (mul h0 h0)
    (add (add (add h1 h3) h3) (constant 1)))) (constant 1))
theorem g_Cost_minorBits {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Cost.minorBits (x0 p) (x1 p)) :=
  (mul h0 (add h0 (mul (add (mul h0 h0) (constant 1)) h1)))
theorem g_LearnRun_Feed_hlen {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Feed.hlen (x0 p)) :=
  (mul (constant 5) (add h0 (constant 1)))
theorem g_Axis_size {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Axis.size (x0 p) (x1 p)) :=
  (mul (mul (constant 2) h0) (add h1 (constant 1)))
theorem g_Addr_span {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Addr.span (x0 p)) :=
  (add (constant 2) (add (mul (add (constant 5) h0) h0) h0))
theorem g_Addr_Weak_memSize {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.Weak.memSize (x0 p) (x1 p)) :=
  (add (mul (add (constant 2) (mul (constant 5) h0)) (add h1 (constant 1))) (mul (mul h0 h0) (add h1 (constant 1))))
theorem g_Trial_Box_repeatTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.Box.repeatTime (x0 p) (x1 p)) :=
  (add (mul h0 (add h1 (constant 2))) (constant 1))
theorem g_Cost_listSize {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Cost.listSize (x0 p) (x1 p)) :=
  (mul h1 (add (add h0 (constant 4)) (constant 1)))
theorem g_Compact_per {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Compact.per (x0 p)) :=
  (add (add (add (add h0 (constant 1)) (constant 1)) (add h0 (constant 1))) (constant 1))
theorem g_Machine_WL_initialBits {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Machine.WL.initialBits (x0 p) (x1 p)) :=
  (add (add h0 h1) (constant 4))
theorem g_Trial_blocksCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.blocksCost (x0 p) (x1 p)) :=
  (add (mul h0 (add (add h1 (constant 1)) (add h1 (constant 1)))) (constant 1))
theorem g_Trial_cellTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Trial.cellTime (x0 p)) :=
  (g_Trial_Box_join (add h0 (constant 1)) (add h0 (constant 1)))
theorem g_Addr_baseTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.baseTime (x0 p) (x1 p)) :=
  (add (constant 3) (mul h1 (add (g_Addr_addCost h0) (constant 1))))
theorem g_Addr_testTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.testTime (x0 p) (x1 p)) :=
  (add (add (add (add (add (add (g_Addr_addCost h0) (constant 1)) (g_Addr_addCost h0)) (constant 1)) (constant 1))
    (add (add (add (add (add (mul (constant 2) h0) (constant 1)) (constant 1)) (add (add (mul (constant 2) h0)
    (constant 1)) (constant 1))) (add h1 (constant 1))) (constant 1))) (constant 1))
theorem g_Addr_scaleTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.scaleTime (x0 p) (x1 p)) :=
  (add (add (g_Addr_addCost h1) (g_Addr_loopTime h1 (g_Addr_addCost h0))) (constant 1))
theorem g_Addr_eachTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.eachTime (x0 p) (x1 p)) :=
  (add (add (g_Addr_addCost h0) (g_Addr_loopTime h0 h1)) (constant 1))
theorem g_Trial_fastCalls {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Trial.fastCalls (x0 p)) :=
  (mul (mul h0 (g_Algorithmic_trials h0)) (add (square h0) (constant 2)))
theorem g_Trial_calls {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Trial.calls (x0 p)) :=
  (mul (mul (square h0) (g_Algorithmic_trials h0)) (add (square h0) (constant 2)))
theorem g_Addr_crossTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Addr.crossTime (x0 p)) :=
  (g_Addr_binTime (g_Addr_binTime h0 h0) h0)
theorem g_Addr_singleTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Addr.singleTime (x0 p)) :=
  (g_Addr_binTime h0 (g_Addr_binTime (g_Addr_binTime h0 h0) (g_Addr_binTime h0 h0)))
theorem g_LearnRun_pointer {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.pointer (x0 p) (x1 p)) :=
  (add (g_Launch_seek (constant 5)) (mul h1 (add (g_Addr_addCost h0) (constant 1))))
theorem g_Trial_place {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.place (x0 p) (x1 p) (x2 p)) :=
  (add (g_Launch_seek h1) (mul h2 (add (g_Addr_addCost h0) (constant 1))))
theorem g_Addr_readTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.readTime (x0 p) (x1 p)) :=
  (add (add (g_readCost h0 h1) (add (add (add h0 (add (add h0 (constant 1)) (constant 1))) (constant 1)) (constant
    1))) (constant 1))
end GraphRegularity.Gate.Trial.Growth
