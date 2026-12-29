import LinkLoopless
namespace GraphRegularity.Gate.Trial.Growth
theorem g_Occ_Stack_bound {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Occ.Stack.bound (x0 p)) :=
  (add (add (add (add (mul (constant 20) (Handoff.Transport.power h0 4)) (mul (constant 32) (Handoff.Transport.power
    h0 3))) (mul (constant 31) (Handoff.Transport.power h0 2))) (mul (constant 29) h0)) (constant 18))
theorem g_Change_size {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Change.size (x0 p)) :=
  (mul h0 (add h0 (constant 1)))
theorem g_elapsed {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.elapsed (x0 p) (x1 p) (x2 p)) :=
  (add (add (add (mul (mul (constant 2) (add (add h1 h2) (constant 2))) (add h0 (constant 1))) (mul (constant 8)
    (Handoff.Transport.power h0 2))) (mul (constant 19) h0)) (constant 13))
theorem g_Occ_Word_edgeOps {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Occ.Word.edgeOps (x0 p)) :=
  (add (add (mul h0 (add h0 (constant 1))) (mul h0 (add (mul h0 (constant 2)) (constant 1)))) (constant 1))
theorem g_Addr_replaceTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Addr.replaceTime (x0 p) (x1 p) (x2 p)) :=
  (add (mul h1 (add h0 (constant 1))) (add (add (add (mul h2 (add h0 (constant 1))) (constant 1)) (add (add (mul h2
    (add h0 (constant 1))) (mul h1 (add h0 (constant 1)))) (constant 1))) (constant 1)))
theorem g_Occ_Stack_Tr_per {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Occ.Stack.Tr.per (x0 p) (x1 p)) :=
  (add (add (mul h0 (add h1 (constant 2))) (mul h0 (add h1 (constant 1)))) (constant 3))
theorem g_Occ_Stack_Tag_cost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Occ.Stack.Tag.cost (x0 p) (x1 p)) :=
  (add (add (add (mul h0 (add (mul (constant 2) h1) (constant 2))) h1) (mul h0 (add h1 (constant 1)))) (constant 4))
theorem g_Occ_Word_tolOps {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Occ.Word.tolOps (x0 p)) :=
  (add (add (mul h0 (add h0 (constant 1))) h0) (constant 6))
theorem g_Blocks_Stream_field {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Blocks.Stream.field (x0 p) (x1 p)) :=
  (add (add (add h0 (constant 1)) (add h0 (constant 1))) (add h1 (constant 1)))
theorem g_Key_Write_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Key.Write.time (x0 p)) :=
  (add (add h0 (constant 1)) (add h0 (constant 1)))
theorem g_Depth_Unary_cap {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Depth.Unary.cap (x0 p)) :=
  (add (constant 4) (mul (constant 5) h0))
theorem g_Change_hand {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Change.hand (x0 p)) :=
  (add (add (add (g_Change_size h0) (constant 1)) (add (g_Copy_time (g_Change_size h0)) (constant 1))) (constant 1))
theorem g_Minimum_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Minimum.time (x0 p)) :=
  (add (g_Copy_time (add h0 (constant 1))) (add (add (g_Copy_time (add h0 (constant 1))) (add (add (g_elapsed h0
    (constant 0) (constant 1)) (add (add (add (mul (constant 2) (add h0 (constant 1))) (add h0 (constant 1)))
    (constant 1)) (constant 1))) (constant 1))) (constant 1)))
theorem g_Addr_Weak_copyTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.Weak.copyTime (x0 p) (x1 p)) :=
  (add (add (g_Copy_time (g_Change_size h0)) (add (add (g_Copy_time (g_Addr_Weak_memSize h0 h1)) (constant 1))
    (constant 1))) (constant 1))
theorem g_Blocks_Drain_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Blocks.Drain.time (x0 p) (x1 p) (x2 p)) :=
  (add (mul h0 (add h0 (constant 1))) (add (g_Addr_Weak_memSize h0 h1) (add (mul (add (mul h2 h2) (constant 1)) (add
    h1 (constant 1))) (add (mul h2 h2) (constant 1)))))
theorem g_Occ_Word_residualOps {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Occ.Word.residualOps (x0 p)) :=
  (add (add (add (constant 1) (g_Occ_Word_edgeOps h0)) (constant 1)) (constant 1))
theorem g_Occ_Word_nodeWidth {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Occ.Word.nodeWidth (x0 p) (x1 p)) :=
  (g_Machine_Expr_width (add h0 (constant 1)) h1)
theorem g_Depth_width {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Depth.width (x0 p)) :=
  (add (g_Machine_Expr_width (constant 2) h0) (constant 1))
theorem g_Addr_Weak_portTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Addr.Weak.portTime (x0 p) (x1 p) (x2 p)) :=
  (add h2 (add (add (add (mul h0 (add h0 (constant 1))) (constant 1)) (add (g_Addr_replaceTime h1 (add (constant 2)
    (mul (constant 5) h0)) (mul h0 h0)) (constant 1))) (constant 1)))
theorem g_Blocks_loan {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Blocks.loan (x0 p) (x1 p) (x2 p)) :=
  (add h2 (add (add (constant 1) (add (g_Addr_replaceTime h1 (add (constant 2) (mul (constant 5) h0)) (mul h0 h0))
    (constant 1))) (constant 1)))
theorem g_Occ_Stack_Tag_total {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Occ.Stack.Tag.total (x0 p) (x1 p)) :=
  (add (add (add (mul h0 (add h1 (constant 1))) (mul h0 (g_Occ_Stack_Tag_cost h0 h1))) (mul h0 (add h0 (constant 1))))
    (constant 3))
theorem g_Occ_Word_tolWidth {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Occ.Word.tolWidth (x0 p) (x1 p)) :=
  (g_Machine_Expr_width (g_Occ_Word_tolOps h0) (add h1 (constant 4)))
theorem g_Blocks_Inner_per {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Blocks.Inner.per (x0 p)) :=
  (add (add (g_Key_Write_time h0) (add (add (g_Copy_time (add h0 (constant 1))) (constant 1)) (constant 1))) (constant
    1))
theorem g_Depth_Unary_cost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Depth.Unary.cost (x0 p) (x1 p)) :=
  (add (add (add (add h0 (constant 1)) (mul h1 (add (add (g_Depth_Unary_cap h0) (constant 1)) (constant 1)))) (add
    (add (g_Depth_Unary_cap h0) (constant 1)) (constant 1))) (add (g_Depth_Unary_cap h0) (constant 1)))
theorem g_Change_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Change.time (x0 p) (x1 p)) :=
  (add (g_Minimum_time h1) (add (g_Change_hand h0) (add (g_Occ_Stack_bound h0) (constant 1))))
theorem g_Addr_resWidth {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.resWidth (x0 p) (x1 p)) :=
  (add (g_Machine_Expr_width (g_Occ_Word_residualOps h0) h1) (constant 1))
theorem g_Addr_applyTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) {x4 : Unary.Params → ℕ} (h4 : Poly x4) :
  Poly (fun p => GraphRegularity.Gate.Addr.applyTime (x0 p) (x1 p) (x2 p) (x3 p) (x4 p)) :=
  (add (add (add h3 (g_Addr_baseTime h0 h2)) (constant 1)) (add (add (g_Addr_replaceTime h1 (add (constant 2) (mul h2
    h0)) h4) (constant 1)) (constant 1)))
theorem g_Blocks_Sum_price {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Blocks.Sum.price (x0 p) (x1 p)) :=
  (add (add (add (add (constant 1) (g_Addr_addCost h0)) (constant 1)) (g_Addr_readTime h1 (add (constant 1) h0)))
    (constant 1))
theorem g_Occ_Word_blockWidth {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Occ.Word.blockWidth (x0 p) (x1 p)) :=
  (g_Machine_Expr_width (g_Occ_Word_residualOps h0) (g_Occ_Word_nodeWidth h0 h1))
theorem g_Occ_Word_RR_scoreWidth {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Occ.Word.RR.scoreWidth (x0 p) (x1 p)) :=
  (add (mul (mul h0 h0) (add (g_Machine_WL_readWidth h0 h1) (constant 1))) (g_Machine_WL_readWidth h0 h1))
theorem g_Addr_gridTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Addr.gridTime (x0 p)) :=
  (add (add (constant 1) (mul h0 (g_Occ_Stack_Tr_per h0 h0))) (add (add (g_Occ_Stack_Tag_total h0 h0) (add (add h0
    (add (mul h0 (add h0 (constant 1))) (constant 1))) (constant 1))) (constant 1)))
theorem g_Calib_bits {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Calib.bits (x0 p) (x1 p)) :=
  (add (g_Occ_Word_tolWidth h0 h1) h0)
theorem g_Blocks_Inner_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Blocks.Inner.time (x0 p) (x1 p)) :=
  (add (mul h1 (g_Blocks_Inner_per h0)) (add (add h0 (constant 1)) (constant 1)))
theorem g_Addr_maskTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.maskTime (x0 p) (x1 p)) :=
  (g_Addr_chooseTime h0 (g_Addr_chooseTime h0 h1))
theorem g_Addr_cutTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.cutTime (x0 p) (x1 p)) :=
  (g_Addr_sumTime h0 (g_Addr_cap h0 h1) (g_Addr_sumTime h0 (g_Addr_cap h0 h1) (g_Addr_testTime h0 (g_Addr_testTime h0
    (g_Addr_cap h0 h1)))))
theorem g_Addr_wt {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.wt (x0 p) (x1 p)) :=
  (g_Addr_binTime (g_Addr_cap h0 h1) (g_Addr_cap h0 h1))
theorem g_Calib_bodyTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Calib.bodyTime (x0 p) (x1 p)) :=
  (g_Addr_binTime (g_Addr_binTime (g_Addr_binTime (g_Addr_cap h0 h1) (g_Addr_cap h0 h1)) (g_Addr_binTime (g_Addr_cap
    h0 h1) (g_Addr_binTime (g_Addr_binTime (g_Addr_sumTime h0 (g_Addr_cap h0 h1) (g_Addr_sumTime h0 (g_Addr_cap h0 h1)
    (g_Addr_cap h0 h1))) (g_Addr_sumTime h0 (g_Addr_cap h0 h1) (g_Addr_cap h0 h1))) (g_Addr_cap h0 h1)))) (g_Addr_cap
    h0 h1))
theorem g_Occ_Word_nextWidth {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Occ.Word.nextWidth (x0 p) (x1 p)) :=
  (g_Occ_Word_RR_scoreWidth h0 (g_Occ_Word_blockWidth h0 h1))
theorem g_Blocks_per {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Blocks.per (x0 p) (x1 p)) :=
  (add (add (g_Key_Write_time h0) (add (add (g_Copy_time (mul h1 (add h0 (constant 1)))) (add (add
    (g_Blocks_Inner_time h0 h1) (constant 1)) (constant 1))) (constant 1))) (constant 1))
theorem g_Addr_sums {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Addr.sums (x0 p) (x1 p) (x2 p)) :=
  (g_Addr_sumTime h0 (g_Addr_cap h0 h1) (g_Addr_sumTime h0 (g_Addr_cap h0 h1) (g_Addr_maskTime h0 h2)))
theorem g_Addr_Weak_width {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.Weak.width (x0 p) (x1 p)) :=
  (g_Addr_resWidth h0 (g_Occ_Word_nextWidth h0 h1))
theorem g_Blocks_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Blocks.time (x0 p) (x1 p)) :=
  (add (g_Copy_time (mul h1 (add h0 (constant 1)))) (add (add (mul h1 (g_Blocks_per h0 h1)) (constant 1)) (constant
    1)))
end GraphRegularity.Gate.Trial.Growth
