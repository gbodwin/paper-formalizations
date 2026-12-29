import TrialCosts2
namespace GraphRegularity.Gate.Trial.Growth
theorem g_Trial_timeM {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Gate.Trial.timeM (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (add (add (add (g_Trial_preM h0 h2 h3) (add (add (g_Addr_scaleTime h0 h0) (g_Addr_addCost h0)) (constant 1)))
    (constant 1)) (g_Addr_readTime h1 (add (add (add h2 (mul h3 h0)) (mul h0 h0)) (add (mul h0 h0) h0)))) (constant
    1))
theorem g_LearnRun_boundTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.boundTime (x0 p)) :=
  (g_Addr_binTime (g_Addr_binTime (g_Addr_binTime (g_Addr_binTime (g_Orbit_cost h0 (constant 1)) (g_Orbit_cost h0
    (constant 1))) (g_Addr_binTime (g_Orbit_cost h0 (constant 1)) (g_Orbit_cost h0 (constant 1)))) (g_Orbit_cost h0
    (constant 2))) (g_Orbit_cost h0 (constant 3)))
theorem g_Orbit_charge {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Orbit.charge (x0 p) (x1 p)) :=
  (g_Addr_chooseTime h0 (g_Orbit_cost h1 (constant 1)))
theorem g_Trial_qCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Trial.qCost (x0 p)) :=
  (g_Addr_binTime (g_Addr_binTime (g_Orbit_cost h0 (constant 0)) (g_Orbit_cost h0 (constant 4))) (g_Addr_binTime
    (g_Addr_binTime (g_Orbit_cost h0 (constant 1)) (g_Orbit_cost h0 (constant 1))) (g_Addr_binTime (g_Orbit_cost h0
    (constant 1)) (g_Orbit_cost h0 (constant 1)))))
theorem g_LearnRun_updateTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.updateTime (x0 p) (x1 p)) :=
  (g_Addr_binTime (g_Addr_binTime (g_LearnRun_indexTime h0 h1 (constant 0)) (g_LearnRun_indexTime h0 h1 (constant 2)))
    (g_Addr_sumTime h0 (g_Orbit_cost h1 (constant 0)) (g_Addr_binTime (g_LearnRun_indexTime h0 h1 (constant 1))
    (g_LearnRun_indexTime h0 h1 (constant 2)))))
theorem g_LearnRun_sqT {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.sqT (x0 p) (x1 p)) :=
  (g_Addr_binTime (g_Addr_binTime (g_LearnRun_indexTime h0 h1 (constant 1)) (g_LearnRun_indexTime h0 h1 (constant 1)))
    (g_Addr_binTime (g_LearnRun_indexTime h0 h1 (constant 0)) (g_LearnRun_indexTime h0 h1 (constant 0))))
theorem g_Trial_weightTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.weightTime (x0 p) (x1 p)) :=
  (g_Addr_binTime (g_Trial_timeV h0 h1 (constant 5) (constant 0)) (g_Addr_binTime (g_Orbit_cost h1 (constant 1))
    (g_Orbit_cost h1 (constant 2))))
theorem g_Orbit_mixTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Orbit.mixTime (x0 p) (x1 p)) :=
  (g_Addr_binTime (g_Addr_binTime (g_Orbit_cost h1 (constant 3)) (g_Orbit_grab h0 h1)) (g_Addr_binTime (g_Orbit_cost
    h1 (constant 1)) (g_Orbit_cost h1 (constant 2))))
theorem g_Orbit_Play_massTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Orbit.Play.massTime (x0 p) (x1 p)) :=
  (g_Addr_sumTime h0 (g_Orbit_cost h1 (constant 0)) (g_Orbit_grab h0 h1))
theorem g_Addr_pairTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.pairTime (x0 p) (x1 p)) :=
  (g_Addr_binTime (g_Addr_sumTime h0 (g_Addr_cap h0 h1) (g_Addr_singleTime (g_Addr_cap h0 h1))) (g_Addr_sumTime h0
    (g_Addr_cap h0 h1) (g_Addr_sumTime h0 (g_Addr_cap h0 h1) (g_Addr_crossTime (g_Addr_cap h0 h1)))))
theorem g_Round_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Round.time (x0 p) (x1 p)) :=
  (add (mul h0 (g_Round_per h1)) (add (add (mul h0 (add h1 (constant 1))) (constant 1)) (constant 1)))
theorem g_Trim_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trim.time (x0 p) (x1 p)) :=
  (add (g_Nonzero_time h1) (add (add (add (add (g_Reduce_time h1) h1) (constant 1)) (add (add h0 (constant 1)) (add
    (add h1 h1) (constant 2)))) (constant 2)))
theorem g_Machine_chooseBits {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Machine.chooseBits (x0 p) (x1 p)) :=
  (g_Machine_Expr_width (constant 5) (g_Machine_learnBits h0 h1))
theorem g_Trial_toleranceBits {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.toleranceBits (x0 p) (x1 p) (x2 p)) :=
  (g_Machine_WL_tauBits h0 h1 h2)
theorem g_Machine_WL_resultBits {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Machine.WL.resultBits (x0 p) (x1 p)) :=
  (g_Cost_outSize h0 h1 h1 (g_Cost_stored h0 h1 h1))
theorem g_Machine_WL_pivotWidth {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Machine.WL.pivotWidth (x0 p) (x1 p)) :=
  (g_Machine_precision h0 (add h1 (g_Cost_stored h0 h1 h1)))
theorem g_Trial_unitCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.unitCost (x0 p) (x1 p)) :=
  (add (g_Trial_timeM h0 h1 (constant 5) (constant 0)) (g_Orbit_cost h1 (constant 0)))
theorem g_Trial_addTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.addTime (x0 p) (x1 p)) :=
  (g_Addr_binTime (g_Trial_timeM h0 h1 (constant 6) (constant 0)) (g_Trial_maskCost h0 (g_Orbit_cost h1 (constant
    5))))
theorem g_Trial_sumTimeA {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.sumTimeA (x0 p) (x1 p)) :=
  (g_Addr_sumTime h0 (g_Orbit_cost h1 (constant 0)) (g_Addr_sumTime h0 (g_Orbit_cost h1 (constant 0)) (g_Trial_timeM
    h0 h1 (constant 5) (constant 0))))
theorem g_LearnRun_payTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.payTime (x0 p) (x1 p)) :=
  (g_Addr_binTime (g_LearnRun_boundTime h1) (g_Addr_binTime (g_LearnRun_sqT h0 h1) (g_Addr_sumTime h0 (g_Orbit_cost h1
    (constant 0)) (g_LearnRun_sqT h0 h1))))
theorem g_Trial_divCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.divCost (x0 p) (x1 p)) :=
  (g_Addr_binTime (g_Trial_timeV h0 h1 (constant 5) (constant 1)) (g_Trial_weightTime h0 h1))
theorem g_Trial_queryTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) (h2 : Bool) :
  Poly (fun p => GraphRegularity.Gate.Trial.queryTime (x0 p) (x1 p) h2) :=
  (choice h2 (g_Addr_binTime (g_Trial_timeM h0 h1 (constant 5) (constant 1)) (g_Trial_timeM h0 h1 (constant 5)
    (constant 1))) (g_Addr_binTime (g_Trial_timeM h0 h1 (constant 5) (constant 1)) (g_Addr_binTime (g_Addr_binTime
    (g_Trial_weightTime h0 h1) (g_Trial_weightTime h0 h1)) (g_Trial_timeM h0 h1 (constant 5) (constant 1)))))
theorem g_Orbit_work {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) (h2 : Bool) :
  Poly (fun p => GraphRegularity.Gate.Orbit.work (x0 p) (x1 p) h2) :=
  (choice h2 (g_Addr_binTime (g_Orbit_cost h1 (constant 4)) (g_Orbit_mixTime h0 h1)) (g_Addr_binTime (g_Orbit_mixTime
    h0 h1) (g_Addr_binTime (g_Orbit_cost h1 (constant 3)) (g_Orbit_cost h1 (constant 1)))))
theorem g_Orbit_Play_per {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Orbit.Play.per (x0 p) (x1 p)) :=
  (g_Addr_binTime (g_Addr_binTime (g_Orbit_grab h0 h1) (g_Orbit_Play_massTime h0 h1)) (g_Addr_binTime (g_Addr_binTime
    (g_Orbit_cost h1 (constant 1)) (g_Addr_binTime (g_Orbit_Play_massTime h0 h1) (g_Orbit_Play_massTime h0 h1)))
    (g_Orbit_cost h1 (constant 2))))
theorem g_Addr_ratioTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) (h2 : Bool) :
  Poly (fun p => GraphRegularity.Gate.Addr.ratioTime (x0 p) (x1 p) h2) :=
  (choice h2 (g_Addr_binTime (g_Addr_binTime (g_Addr_cap h0 h1) (g_Addr_binTime (g_Addr_pairTime h0 h1) (g_Addr_cap h0
    h1))) (g_Addr_binTime (g_Addr_pairTime h0 h1) (g_Addr_pairTime h0 h1))) (g_Addr_binTime (g_Addr_binTime
    (g_Addr_cap h0 h1) (g_Addr_binTime (g_Addr_pairTime h0 h1) (g_Addr_pairTime h0 h1))) (g_Addr_binTime
    (g_Addr_pairTime h0 h1) (g_Addr_pairTime h0 h1))))
theorem g_Axis_Test_buildTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) (h2 : Bool) :
  Poly (fun p => GraphRegularity.Gate.Axis.Test.buildTime (x0 p) (x1 p) h2) :=
  (choice h2 (g_Addr_binTime (g_Addr_pairTime h0 h1) (g_Addr_pairTime h0 h1)) (g_Addr_pairTime h0 h1))
theorem g_Scalar_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Scalar.time (x0 p)) :=
  (add (g_Raw_cap h0) (add (add (g_Pad_time h0) (add (add (g_Trim_time h0 (add (mul (constant 3) h0) (constant 1)))
    (constant 1)) (constant 1))) (constant 1)))
theorem g_Trial_budget {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.budget (x0 p) (x1 p) (x2 p)) :=
  (add (add (add (add (add (g_Machine_WL_tailWidth h0 h1) (g_Machine_WL_certWidth h0 h1)) (g_Machine_Expr_width
    (constant 7) h1)) (g_Machine_chooseBits h0 h2)) h1) h2)
theorem g_Machine_WL_testBits {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Machine.WL.testBits (x0 p) (x1 p)) :=
  (g_Machine_WL_resultBits h0 (g_Machine_Expr_width (constant 4) h1))
theorem g_Trial_priceCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.priceCost (x0 p) (x1 p)) :=
  (g_Addr_sumTime h0 (g_Orbit_cost h1 (constant 0)) (g_Addr_sumTime h0 (g_Orbit_cost h1 (constant 0))
    (g_Trial_maskCost h0 (g_Trial_unitCost h0 h1))))
theorem g_Trial_tolTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.tolTime (x0 p) (x1 p)) :=
  (g_Addr_binTime (g_Addr_binTime (g_Orbit_cost h1 (constant 4)) (g_Addr_binTime (g_Trial_sumTimeA h0 h1)
    (g_Addr_binTime (g_Orbit_cost h1 (constant 1)) (g_Orbit_cost h1 (constant 1))))) (g_Addr_binTime (g_Orbit_cost h1
    (constant 3)) (g_Addr_binTime (g_Orbit_cost h1 (constant 1)) (g_Orbit_cost h1 (constant 1)))))
theorem g_Addr_pivotTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) (h2 : Bool) :
  Poly (fun p => GraphRegularity.Gate.Addr.pivotTime (x0 p) (x1 p) h2) :=
  (g_Addr_binTime (g_Addr_cap h0 h1) (g_Addr_binTime (g_Addr_ratioTime h0 h1 h2) (g_Addr_cap h0 h1)))
theorem g_Program_perOp {x0 : Unary.Params → ℕ} (h0 : Poly x0) :
  Poly (fun p => GraphRegularity.Gate.Program.perOp (x0 p)) :=
  (add (add (add (add (add (add (constant 1) h0) (constant 1)) h0) (constant 1)) (g_Scalar_time h0)) (add (add h0
    (constant 1)) (constant 1)))
theorem g_LearnRun_Pass_level {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Pass.level (x0 p) (x1 p)) :=
  (add (g_Machine_Expr_width (constant 4) h1) (g_Machine_WL_testBits h0 h1))
theorem g_Program_bill {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Program.bill (x0 p) (x1 p)) :=
  (add (mul (add h1 (constant 1)) (add h0 (constant 1))) (mul h1 (g_Program_perOp h0)))
theorem g_LearnRun_Pass_capacity {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Pass.capacity (x0 p) (x1 p)) :=
  (add (g_LearnRun_Pass_level h0 h1) (g_Cost_stored h0 (g_LearnRun_Pass_level h0 h1) (g_LearnRun_Pass_level h0 h1)))
theorem g_Addr_saveTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Addr.saveTime (x0 p) (x1 p)) :=
  (add (add (add (g_Program_bill h0 h1) (constant 1)) (add (add (add (add h0 (constant 1)) (constant 1)) (add (add h0
    (constant 1)) (constant 1))) (constant 1))) (constant 1))
theorem g_LearnRun_Pass_width {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Pass.width (x0 p) (x1 p)) :=
  (g_Machine_precision h0 (g_LearnRun_Pass_capacity h0 h1))
theorem g_Trial_level {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.level (x0 p) (x1 p) (x2 p)) :=
  (g_LearnRun_Pass_capacity h0 (add (g_Machine_learnBits h0 h2) (g_Trial_budget h0 h1 h2)))
theorem g_LearnRun_Calc_price {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Calc.price (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (add (g_Addr_eachTime h0 (add (add h2 (g_Addr_saveTime h1 (g_Machine_adjOps h0))) (constant 1))) (add (add (add h3
    (constant 1)) (add (g_Round_time h0 h1) (constant 1))) (constant 1)))
theorem g_LearnRun_Train_initCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Train.initCost (x0 p) (x1 p)) :=
  (g_Addr_eachTime h0 (add (add (g_Addr_binTime (g_Orbit_cost h1 (constant 1)) (g_Orbit_cost h1 (constant 2)))
    (g_Addr_saveTime h1 (g_Machine_adjOps h0))) (constant 1)))
theorem g_Orbit_bill {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) (h2 : Bool) :
  Poly (fun p => GraphRegularity.Gate.Orbit.bill (x0 p) (x1 p) h2) :=
  (g_Addr_eachTime h0 (add (add (g_Orbit_work h0 h1 h2) (g_Addr_saveTime h1 (g_Machine_adjOps h0))) (constant 1)))
end GraphRegularity.Gate.Trial.Growth
