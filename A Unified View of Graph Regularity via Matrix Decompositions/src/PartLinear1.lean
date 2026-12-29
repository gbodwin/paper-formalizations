import PartLaunch
namespace GraphRegularity.Gate.Trial.Growth
theorem g_Batch_packet {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Batch.packet (x0 p) (x1 p)) :=
  (mul (add (mul (add (add (mul (constant 4) h0) (mul (constant 3) (Handoff.Transport.power h0 2))) (constant 4)) (add
    (add (mul (constant 2) h0) (Handoff.Transport.power h0 2)) (constant 1))) (add (mul (constant 2) h0)
    (Handoff.Transport.power h0 2))) (add h1 (constant 1)))
theorem g_Select_cleanup {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Select.cleanup (x0 p) (x1 p)) :=
  (add h1 (add (mul (constant 2) h0) (add (mul h0 (add h0 (constant 1))) (add (mul (mul (mul (constant 2) h0) (mul
    (Handoff.Transport.power h1 2) (Handoff.Transport.power h0 2))) (add (mul (constant 2) h0) (constant 1)))
    (constant 1)))))
theorem g_Rank_ops {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Rank.ops (x0 p)) :=
  (add (add (mul (constant 2) (mul h0 (add h0 (constant 1)))) (mul (constant 2) h0)) (constant 4))
theorem g_Batch_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Batch.time (x0 p) (x1 p)) :=
  (add (add h0 (constant 1)) (add (mul h0 (add (add h1 (constant 1)) (constant 1))) (add (add h0 (constant 1))
    (constant 1))))
theorem g_bound {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.bound (x0 p) (x1 p)) :=
  (add (add (add (mul (mul (constant 4) h1) (add h0 (constant 1))) (mul (constant 8) (Handoff.Transport.power h0 2)))
    (mul (constant 19) h0)) (constant 13))
theorem g_Pack_both {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Pack.both (x0 p) (x1 p)) :=
  (add (add h1 h0) (constant 1))
theorem g_Trial_Partition_Linear_tariff {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.Linear.tariff (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (g_Trial_Box_join (g_Copy_time (g_Batch_packet h0 h1)) (g_Trial_Box_join h3 (g_Trial_Box_join (g_Copy_time
    (g_Batch_packet h0 h1)) (g_Copy_time (mul (add (add (mul (constant 2) h0) (Handoff.Transport.power h0 2))
    (constant 1)) (add (add h2 (constant 1)) (constant 1)))))))
theorem g_Rank_precision {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Rank.precision (x0 p) (x1 p)) :=
  (add (g_Machine_Expr_width (g_Rank_ops h0) h1) (constant 1))
theorem g_Level_Pair_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Level.Pair.time (x0 p) (x1 p)) :=
  (add (add (add (add (add h1 h1) (constant 1)) (g_bound h0 h1)) (add (g_bound h0 h1) (constant 1))) (constant 1))
theorem g_Pack_Wd {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Pack.Wd (x0 p) (x1 p)) :=
  (g_Rank_precision h0 h1)
theorem g_Level_Mask_per {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Level.Mask.per (x0 p) (x1 p)) :=
  (add (add (g_Level_Pair_time h0 h1) (constant 1)) (constant 1))
theorem g_Select_precision {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Select.precision (x0 p) (x1 p) (x2 p)) :=
  (g_Pack_Wd h0 (add h1 h2))
theorem g_Pack_limit {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Pack.limit (x0 p) (x1 p)) :=
  (g_Addr_binTime (g_Addr_cap h0 h1) (g_Addr_cap h0 h1))
theorem g_Rank_volTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Rank.volTime (x0 p) (x1 p)) :=
  (g_Addr_sumTime h0 (g_Addr_cap h0 h1) (g_Addr_testTime h0 (g_Addr_cap h0 h1)))
theorem g_Level_per {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Level.per (x0 p) (x1 p) (x2 p)) :=
  (add (add (add (mul h2 (g_Level_Mask_per h0 h1)) (g_Level_Mask_per h0 h1)) (add (add (g_Key_Write_time h2) (constant
    1)) (constant 1))) (constant 1))
theorem g_Pack_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Pack.time (x0 p) (x1 p)) :=
  (g_Addr_chooseTime h0 (g_Addr_chooseTime h0 (g_Pack_limit h0 h1)))
theorem g_Level_cost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Level.cost (x0 p) (x1 p) (x2 p)) :=
  (add (add h2 (constant 1)) (add (mul h2 (g_Level_per h0 h1 h2)) (constant 1)))
theorem g_Level_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Level.time (x0 p) (x1 p)) :=
  (g_Level_cost (add h1 (constant 1)) (add (add (mul (constant 2) h0) (Handoff.Transport.power h0 2)) (constant 1))
    (mul (constant 2) h0))
theorem g_Rank_cost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Rank.cost (x0 p) (x1 p)) :=
  (add (add (g_Addr_binTime (g_Addr_cap h0 h1) (g_Addr_binTime (g_Addr_binTime (g_Addr_cutTime h0 h1) (g_Addr_cutTime
    h0 h1)) (g_Addr_binTime (g_Rank_volTime h0 h1) (g_Rank_volTime h0 h1)))) (g_Addr_saveTime h1 (g_Rank_ops h0)))
    (constant 1))
theorem g_Pack_slot {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Pack.slot (x0 p) (x1 p)) :=
  (add (add (g_Pack_time h0 (g_Pack_Wd h0 h1)) (g_Addr_saveTime (g_Pack_Wd h0 h1) (g_Rank_ops h0))) (constant 1))
theorem g_Pack_countTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Pack.countTime (x0 p) (x1 p)) :=
  (add (add (g_Addr_sumTime h1 (g_Addr_cap h0 (g_Pack_Wd h0 h1)) (g_Addr_cap h0 (g_Pack_Wd h0 h1))) (g_Addr_saveTime
    (g_Pack_Wd h0 h1) (g_Machine_Expr_width (g_Rank_ops h0) h1))) (constant 1))
theorem g_Select_totalCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Select.totalCost (x0 p) (x1 p)) :=
  (add (add (g_Addr_sumTime h0 (g_Addr_cap h0 h1) (g_Addr_cap h0 h1)) (g_Addr_saveTime h1 (g_Rank_ops h0))) (constant
    1))
theorem g_Select_blankTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Select.blankTime (x0 p) (x1 p)) :=
  (g_Addr_eachTime h0 (add (add (g_Addr_readTime h1 (constant 0)) (g_Addr_saveTime h1 (g_Rank_ops h0))) (constant 1)))
theorem g_Rank_per {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Rank.per (x0 p) (x1 p)) :=
  (add (add (add (mul (constant 2) h0) (constant 1)) (constant 1)) (add (g_Rank_cost h0 h1) (add (add (g_Minimum_time
    h1) (add (add (add (mul (constant 2) h0) (constant 1)) (constant 1)) (constant 1))) (constant 1))))
theorem g_Pack_length {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Pack.length (x0 p) (x1 p)) :=
  (g_Pack_both (g_Addr_eachTime h0 (g_Pack_slot h0 h1)) (g_Pack_both (g_Addr_eachTime h0 (g_Pack_slot h0 h1))
    (g_Addr_eachTime h0 (g_Addr_eachTime h0 (g_Pack_slot h0 h1)))))
theorem g_Select_cost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Select.cost (x0 p) (x1 p) (x2 p)) :=
  (add (g_Select_totalCost h0 h1) (add (add (add (g_Key_per h1) (constant 1)) (add (add (add (mul h1 (add (add h2
    (constant 1)) (constant 1))) (constant 1)) (constant 1)) (constant 1))) (constant 1)))
theorem g_Select_padTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Select.padTime (x0 p) (x1 p)) :=
  (add (add (g_Select_blankTime h0 h1) (add (add (g_Select_blankTime h0 h1) (add (add (g_Select_blankTime h0 h1)
    (g_Select_blankTime h0 h1)) (constant 1))) (constant 1))) (constant 1))
theorem g_Rank_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Rank.time (x0 p) (x1 p) (x2 p)) :=
  (add (add h0 (constant 1)) (add (g_Rank_cost h0 h1) (add (add (add (mul h2 (add (mul (constant 2) h0) (constant 1)))
    (constant 1)) (add (mul h2 (g_Rank_per h0 h1)) (constant 1))) (constant 1))))
theorem g_Pack_boxesTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Pack.boxesTime (x0 p) (x1 p)) :=
  (g_Addr_eachTime h0 (g_Pack_both (g_Pack_length h0 h1) (g_Pack_slot h0 h1)))
theorem g_Pack_lawTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Pack.lawTime (x0 p) (x1 p)) :=
  (g_Pack_both (g_Pack_both (g_Pack_length h0 h1) (g_Pack_slot h0 h1)) (g_Pack_both (g_Pack_length h0 h1)
    (g_Pack_countTime h0 h1)))
theorem g_Rank_budget {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Rank.budget (x0 p) (x1 p) (x2 p)) :=
  (g_Rank_time h0 (g_Rank_precision h0 (add h1 h2)) (mul (mul (constant 2) h0) (mul (Handoff.Transport.power h2 2)
    (Handoff.Transport.power h0 2))))
theorem g_Pack_pairsTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Pack.pairsTime (x0 p) (x1 p)) :=
  (g_Addr_eachTime h0 (g_Pack_boxesTime h0 h1))
theorem g_Pack_fixedTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Pack.fixedTime (x0 p) (x1 p)) :=
  (g_Pack_both (g_Pack_both (g_Pack_both (g_Pack_boxesTime h0 h1) (g_Pack_boxesTime h0 h1)) (g_Pack_both
    (g_Pack_boxesTime h0 h1) (g_Pack_boxesTime h0 h1))) (g_Pack_both (g_Pack_pairsTime h0 h1) (g_Pack_both
    (g_Pack_pairsTime h0 h1) (g_Pack_pairsTime h0 h1))))
theorem g_Pack_cost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Pack.cost (x0 p) (x1 p)) :=
  (add (g_Pack_length h0 h1) (add (add (g_Pack_lawTime h0 h1) (add (add (g_Pack_lawTime h0 h1) (add (add
    (g_Pack_fixedTime h0 h1) (constant 1)) (constant 1))) (constant 1))) (constant 1)))
theorem g_Batch_oneTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Batch.oneTime (x0 p) (x1 p) (x2 p)) :=
  (add (add (add (add (add (add (add (add (g_Pack_cost h0 h1) (constant 1)) (constant 1)) (constant 1)) (add
    (g_Batch_packet h0 (g_Pack_Wd h0 h1)) (constant 1))) (add (add (g_Level_time h0 h2) (constant 1)) (constant 1)))
    (constant 1)) (add (mul (add (add (mul (constant 2) h0) (Handoff.Transport.power h0 2)) (constant 1)) (add (add h2
    (constant 1)) (constant 1))) (constant 1))) (add (mul (mul (constant 2) h0) (add (mul (constant 2) h0) (constant
    1))) (constant 1)))
theorem g_Trial_Partition_Linear_cycles {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) {x4 : Unary.Params → ℕ} (h4 : Poly x4) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.Linear.cycles (x0 p) (x1 p) (x2 p) (x3 p) (x4 p)) :=
  (g_Batch_time h3 (g_Batch_time h3 (g_Batch_time h0 (g_Batch_time h0 (add (add (g_Batch_oneTime h0 (add h1 h3) h2)
    h4) (constant 1))))))
theorem g_Trial_Partition_Linear_stage {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) {x4 : Unary.Params → ℕ} (h4 : Poly x4) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.Linear.stage (x0 p) (x1 p) (x2 p) (x3 p) (x4 p)) :=
  (add (add (mul h0 (add h0 (constant 2))) (constant 1)) (add (add (g_Trial_Partition_Linear_cycles h0 h1 h2 h3 h4)
    (add (add (g_Select_cleanup h0 h3) (add (g_Rank_budget h0 h1 h3) (constant 1))) (constant 1))) (constant 1)))
theorem g_Trial_Partition_Linear_budget {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) {x4 : Unary.Params → ℕ} (h4 : Poly x4) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.Linear.budget (x0 p) (x1 p) (x2 p) (x3 p) (x4 p)) :=
  (add (g_Select_cost h0 (g_Select_precision h0 h1 h3) h3) (add (g_Trial_Partition_Linear_stage h0 h1 h2 h3 h4)
    (constant 1)))
theorem g_Trial_Partition_Linear_totalTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) {x4 : Unary.Params → ℕ} (h4 : Poly x4) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.Linear.totalTime (x0 p) (x1 p) (x2 p) (x3 p) (x4 p)) :=
  (add (g_Select_padTime h0 (g_Select_precision h0 h1 h3)) (add (add (g_Copy_time (mul (add (add h0 (constant 1))
    (constant 1)) (add (g_Select_precision h0 h1 h3) (constant 1)))) (add (add (add (mul (add (add h0 (constant 1))
    (constant 1)) (add (g_Select_precision h0 h1 h3) (constant 1))) (constant 1)) (g_Trial_Partition_Linear_budget h0
    h1 h2 h3 h4)) (constant 1))) (constant 1)))
end GraphRegularity.Gate.Trial.Growth
