import PartTicks
namespace GraphRegularity.Gate.Trial.Growth
theorem g_Trial_Partition_Count_cost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.Count.cost (x0 p) (x1 p)) :=
  (add (mul h1 (add (add (mul (constant 2) h0) (constant 1)) (constant 1))) (add (add (mul (constant 2) h0) (constant
    1)) (constant 1)))
theorem g_Trial_Partition_Count_ticks {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.Count.ticks (x0 p) (x1 p)) :=
  (add (add h0 (constant 1)) (add (g_Trial_Partition_Count_cost h0 h1) (add (add h0 (constant 1)) (constant 1))))
theorem g_Trial_Partition_loadCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.loadCost (x0 p) (x1 p)) :=
  (g_Trial_Box_join (g_Copy_time (add (g_Calib_width h0 h1) (constant 1))) (g_Copy_time (mul (constant 3) (add
    (g_Calib_width h0 h1) (constant 1)))))
theorem g_Trial_Partition_expandCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.expandCost (x0 p) (x1 p)) :=
  (g_Trial_Box_join (g_Compact_time (constant 2) (g_Depth_width h1)) (g_Trial_Box_join (g_Depth_width h1)
    (g_Compact_charge h0 (constant 7) (g_Calib_width h0 h1))))
theorem g_Trial_Partition_price {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.price (x0 p) (x1 p)) :=
  (g_Trial_Box_join (g_Trial_Partition_loadCost h0 h1) (g_Trial_Partition_setupCost h0 h1))
theorem g_Trial_Partition_Count_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.Count.time (x0 p) (x1 p)) :=
  (g_Trial_Box_join (g_Depth_cost h1) (g_Trial_Partition_Count_ticks h0 (g_Depth_width h1)))
theorem g_Trial_Partition_pickTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.pickTime (x0 p) (x1 p)) :=
  (add (g_elapsed (g_Calib_width h0 h1) (constant 1) (constant 2)) (add (add (g_Calib_bill h0 h1) (add (add (g_elapsed
    (g_Calib_width h0 h1) (constant 2) (constant 0)) (constant 1)) (constant 1))) (constant 1)))
theorem g_Trial_Partition_stageCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.stageCost (x0 p) (x1 p)) :=
  (g_Trial_Box_join (g_Addr_addCost h0) (g_Trial_Partition_Count_time h0 h1))
theorem g_Trial_Partition_storeCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.storeCost (x0 p) (x1 p)) :=
  (g_Trial_Box_join (g_Launch_price h0 h1) (g_Trial_Box_join (g_Launch_ticks h0 h1 (constant 0)) (mul (constant 7)
    (add h1 (constant 1)))))
theorem g_Trial_Partition_Branch_budget {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.Branch.budget (x0 p) (x1 p) (x2 p)) :=
  (add (add (add h0 (add (add h0 (constant 1)) (constant 1))) (add (add (g_Addr_Weak_totalTime h0 (g_Calib_bits h0 h1)
    (constant 0) h0) (mul h0 h2)) (constant 1))) (constant 1))
theorem g_Trial_Partition_Branch_duration {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.Branch.duration (x0 p) (x1 p) (x2 p)) :=
  (add (add h0 (constant 1)) (add (g_Trial_Partition_Branch_budget h0 h1 h2) (g_GraphOut_time h0 (g_Calib_width h0
    h1))))
theorem g_Trial_Partition_weakCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.weakCost (x0 p) (x1 p) (x2 p)) :=
  (g_Trial_Box_join (g_Trial_Partition_price h0 h1) (g_Trial_Box_join (g_Trial_Partition_expandCost h0 h1)
    (g_Trial_Box_join (g_Trial_Partition_storeCost h0 (g_Calib_width h0 h1)) (g_Trial_Box_join
    (g_Trial_Partition_stageCost h0 h1) (g_Trial_Box_join (g_Trial_Partition_pickTime h0 h1)
    (g_Trial_Partition_Branch_duration h0 h1 h2))))))
theorem g_Trial_Partition_strongCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.Partition.strongCost (x0 p) (x1 p) (x2 p)) :=
  (g_Trial_Box_join (g_Trial_Partition_price h0 h1) (g_Compact_Graph_cost h0 h1 h2))
end GraphRegularity.Gate.Trial.Growth
