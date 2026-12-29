import TrialCosts3
namespace GraphRegularity.Gate.Trial.Growth
theorem g_Addr_axisTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) (h2 : Bool) :
  Poly (fun p => GraphRegularity.Gate.Addr.axisTime (x0 p) (x1 p) h2) :=
  (g_Addr_eachTime h0 (add (add (g_Addr_pivotTime h0 (g_Machine_precision h0 h1) h2) (g_Addr_saveTime
    (g_Machine_precision h0 h1) (g_Machine_adjOps h0))) (constant 1)))
theorem g_Axis_Test_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) (h2 : Bool) :
  Poly (fun p => GraphRegularity.Gate.Axis.Test.time (x0 p) (x1 p) h2) :=
  (add (add (g_Axis_Work_cost h0 (g_Machine_precision h0 h1) (add (add (g_Axis_Test_buildTime h0 (g_Machine_precision
    h0 h1) h2) (g_Addr_saveTime (g_Machine_precision h0 h1) (g_Machine_adjOps h0))) (constant 1))) (add (add
    (g_Machine_precision h0 h1) (constant 1)) (constant 1))) (constant 1))
theorem g_Orbit_laneCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Orbit.laneCost (x0 p) (x1 p)) :=
  (g_Addr_eachTime h0 (add (add (g_Orbit_charge h0 h1) (g_Addr_saveTime h1 (g_Machine_adjOps h0))) (constant 1)))
theorem g_Orbit_spent {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Orbit.spent (x0 p) (x1 p) (x2 p)) :=
  (add (add (g_Orbit_cost h1 h2) (g_Addr_saveTime h1 (g_Machine_adjOps h0))) (constant 1))
theorem g_Orbit_Play_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Orbit.Play.time (x0 p) (x1 p)) :=
  (g_Addr_eachTime h0 (add (add (g_Orbit_Play_per h0 h1) (g_Addr_saveTime h1 (g_Machine_adjOps h0))) (constant 1)))
theorem g_LearnRun_Train_ticks {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Train.ticks (x0 p) (x1 p)) :=
  (add (add (g_Addr_binTime (g_Addr_binTime (g_Orbit_cost h1 (constant 2)) (g_Addr_binTime (g_Addr_binTime
    (g_LearnRun_boundTime h1) (g_Orbit_cost h1 (constant 1))) (g_Addr_binTime (g_LearnRun_boundTime h1) (g_Orbit_cost
    h1 (constant 1))))) (g_Orbit_cost h1 (constant 1))) (g_Addr_saveTime h1 (g_Machine_adjOps h0))) (constant 1))
theorem g_Trial_rate {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.rate (x0 p) (x1 p)) :=
  (add (add (g_Trial_priceCost h0 h1) (g_Addr_saveTime h1 (g_Machine_adjOps h0))) (constant 1))
theorem g_Trial_tileCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.tileCost (x0 p) (x1 p) (x2 p)) :=
  (g_Addr_eachTime h0 (g_Addr_eachTime h0 (add (add h2 (g_Addr_saveTime h1 (g_Machine_adjOps h0))) (constant 1))))
theorem g_Trial_weightCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.weightCost (x0 p) (x1 p)) :=
  (g_Addr_eachTime h0 (add (add (g_Trial_weightTime h0 h1) (g_Addr_saveTime h1 (g_Machine_adjOps h0))) (constant 1)))
theorem g_Trial_fCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.fCost (x0 p) (x1 p)) :=
  (add (add (g_Trial_qCost h1) (g_Addr_saveTime h1 (g_Machine_adjOps h0))) (constant 1))
theorem g_Trial_cmpCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.cmpCost (x0 p) (x1 p)) :=
  (add (add (g_Addr_binTime (g_Addr_binTime (g_Orbit_cost h1 (constant 4)) (g_Orbit_cost h1 (constant 4)))
    (g_Orbit_cost h1 (constant 5))) (g_Addr_saveTime h1 (g_Machine_adjOps h0))) (constant 1))
theorem g_Trial_clockTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.clockTime (x0 p) (x1 p)) :=
  (add (add (g_Addr_binTime (g_Addr_binTime (g_Orbit_cost h1 (constant 2)) (g_Addr_binTime (g_Addr_binTime
    (g_Orbit_cost h1 (constant 2)) (g_Orbit_cost h1 (constant 1))) (g_Addr_binTime (g_Orbit_cost h1 (constant 2))
    (g_Orbit_cost h1 (constant 1))))) (g_Orbit_cost h1 (constant 1))) (g_Addr_saveTime h1 (g_Machine_adjOps h0)))
    (constant 1))
theorem g_Trial_tauCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.tauCost (x0 p) (x1 p)) :=
  (add (add (g_Trial_tolTime h0 h1) (g_Addr_saveTime h1 (g_Machine_adjOps h0))) (constant 1))
theorem g_LearnRun_Choose_width {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Choose.width (x0 p) (x1 p) (x2 p)) :=
  (g_LearnRun_Pass_width h0 (add (g_Machine_learnBits h0 h2) h1))
theorem g_Trial_width {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.width (x0 p) (x1 p) (x2 p)) :=
  (g_Machine_precision h0 (g_Trial_level h0 h1 h2))
theorem g_Trial_bits {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.bits (x0 p) (x1 p) (x2 p)) :=
  (g_Trial_level h0 (g_Machine_WL_slate h0 h1) (mul (constant 8) h2))
theorem g_LearnRun_Calc_stepCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Calc.stepCost (x0 p) (x1 p)) :=
  (g_LearnRun_Calc_price h0 h1 (g_LearnRun_updateTime h0 h1) (add (add (mul (constant 5) (add h1 (constant 1))) (mul
    h0 (add h1 (constant 1)))) (add (mul h0 (add h1 (constant 1))) (mul h0 (add h1 (constant 1))))))
theorem g_Trial_lossCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.lossCost (x0 p) (x1 p)) :=
  (g_LearnRun_Calc_price h0 h1 (g_Trial_divCost h0 h1) (add (mul (constant 5) (add h1 (constant 1))) (add (mul h0 (add
    h1 (constant 1))) (mul h0 (add h1 (constant 1))))))
theorem g_LearnRun_Calc_payCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Calc.payCost (x0 p) (x1 p)) :=
  (g_LearnRun_Calc_price h0 h1 (g_LearnRun_payTime h0 h1) (add (mul (constant 5) (add h1 (constant 1))) (mul (mul
    (constant 2) h0) (add h1 (constant 1)))))
theorem g_LearnRun_Choose_fallback {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Choose.fallback (x0 p) (x1 p)) :=
  (add (g_LearnRun_Train_initCost h0 h1) (constant 1))
theorem g_LearnRun_Pass_accept {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Pass.accept (x0 p) (x1 p)) :=
  (add (add (g_Orbit_bill h0 h1 false) (add (add (add (add (g_LearnRun_Feed_span h0 h1) (constant 1))
    (g_LearnRun_Feed_size h0 h1)) (g_LearnRun_Feed_span h0 h1)) (constant 1))) (constant 1))
theorem g_Addr_changeTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) (h2 : Bool) :
  Poly (fun p => GraphRegularity.Gate.Addr.changeTime (x0 p) (x1 p) h2) :=
  (add (add (g_Addr_axisTime h0 h1 h2) (g_Addr_axisTime h0 h1 h2)) (constant 1))
theorem g_Axis_Scan_seekTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Axis.Scan.seekTime (x0 p) (x1 p)) :=
  (add (g_Axis_Scan_popTime h0 (g_Machine_precision h0 h1)) (add (g_Axis_Test_time h0 h1 true) (constant 1)))
theorem g_Axis_Loop_diagTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Axis.Loop.diagTime (x0 p) (x1 p)) :=
  (add (add (add (g_Axis_Scan_popTime h0 (g_Machine_precision h0 h1)) (add (g_Copy_time (g_Axis_size h0
    (g_Machine_precision h0 h1))) (constant 1))) (add (g_Axis_Test_time h0 h1 false) (constant 1))) (add (g_Axis_size
    h0 (g_Machine_precision h0 h1)) (constant 1)))
theorem g_Orbit_lineCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Orbit.lineCost (x0 p) (x1 p)) :=
  (add (add (g_Orbit_laneCost h0 h1) (g_Orbit_laneCost h0 h1)) (constant 1))
theorem g_Orbit_scaleCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Orbit.scaleCost (x0 p) (x1 p)) :=
  (add (add (g_Orbit_bill h0 h1 true) (add (add (g_Orbit_spent h0 h1 (constant 1)) (g_Orbit_spent h0 h1 (constant 0)))
    (constant 1))) (constant 1))
theorem g_Trial_rebuildTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.rebuildTime (x0 p) (x1 p)) :=
  (add (add (g_Orbit_spent h0 h1 (constant 3)) (add (add (g_Orbit_spent h0 h1 (constant 2)) (add (add (g_Orbit_spent
    h0 h1 (constant 1)) (g_Orbit_spent h0 h1 (constant 0))) (constant 1))) (constant 1))) (constant 1))
theorem g_Trial_onesCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.onesCost (x0 p) (x1 p)) :=
  (g_Addr_eachTime h0 (g_Orbit_spent h0 h1 (constant 1)))
theorem g_Trial_tryPlayCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.tryPlayCost (x0 p) (x1 p)) :=
  (g_Trial_Box_join (g_Copy_time (mul h0 (add h1 (constant 1)))) (g_Trial_Box_join (g_Copy_time (mul (constant 5) (add
    h1 (constant 1)))) (g_Trial_Box_join (g_Orbit_Play_time h0 h1) (add (mul (constant 5) (add h1 (constant 1))) (mul
    h0 (add h1 (constant 1)))))))
theorem g_LearnRun_Train_budget {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Train.budget (x0 p) (x1 p) (x2 p)) :=
  (add (g_LearnRun_Train_ticks h0 h1) (add (add (add (g_Key_per h1) (constant 1)) (add (add (add (mul h1 (add (add h2
    (constant 1)) (constant 1))) (constant 1)) (constant 1)) (constant 1))) (constant 1)))
theorem g_Trial_askCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.askCost (x0 p) (x1 p) (x2 p)) :=
  (g_Trial_Box_join h2 (g_Trial_Box_join (g_Copy_time (mul (mul h0 h0) (add h1 (constant 1)))) (g_Trial_Box_join
    (g_Copy_time (mul (constant 5) (add h1 (constant 1)))) (g_Trial_Box_join (g_Trial_rate h0 h1) (g_Trial_Box_join
    (add (mul (constant 5) (add h1 (constant 1))) (mul (mul h0 h0) (add h1 (constant 1)))) (add (add h1 (constant 1))
    (add h1 (constant 1))))))))
theorem g_Trial_matCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) (h2 : Bool) :
  Poly (fun p => GraphRegularity.Gate.Trial.matCost (x0 p) (x1 p) h2) :=
  (g_Trial_tileCost h0 h1 (g_Trial_queryTime h0 h1 h2))
theorem g_Trial_addCostM {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.addCostM (x0 p) (x1 p)) :=
  (g_Trial_tileCost h0 h1 (g_Trial_addTime h0 h1))
theorem g_Trial_blankCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.blankCost (x0 p) (x1 p)) :=
  (g_Trial_tileCost h0 h1 (g_Orbit_cost h1 (constant 0)))
theorem g_Trial_produceCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.produceCost (x0 p) (x1 p)) :=
  (g_Trial_Box_join (g_Copy_time (mul (constant 5) (add h1 (constant 1)))) (g_Trial_Box_join (g_Trial_weightCost h0
    h1) (add (mul (constant 5) (add h1 (constant 1))) (mul h0 (add h1 (constant 1))))))
theorem g_Trial_judgeCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.judgeCost (x0 p) (x1 p)) :=
  (g_Trial_Box_join (g_Copy_time (mul (constant 5) (add h1 (constant 1)))) (g_Trial_Box_join (g_Trial_cmpCost h0 h1)
    (g_Trial_Box_join (add (mul (constant 5) (add h1 (constant 1))) (add h1 (constant 1))) (g_Trial_Box_join (add h1
    (constant 1)) (g_Trial_fCost h0 h1)))))
theorem g_Trial_countCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.countCost (x0 p) (x1 p) (x2 p)) :=
  (add (g_Trial_clockTime h0 h1) (add (add (add (g_Key_per h1) (constant 1)) (add (add (add (mul h1 (add (add h2
    (constant 1)) (constant 1))) (constant 1)) (constant 1)) (constant 1))) (constant 1)))
theorem g_Trial_wd {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.wd (x0 p) (x1 p) (x2 p)) :=
  (g_Machine_precision h0 (g_Trial_bits h0 h1 h2))
theorem g_Trial_advanceCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.advanceCost (x0 p) (x1 p)) :=
  (g_Trial_Box_join (g_Copy_time (mul h0 (add h1 (constant 1)))) (g_Trial_Box_join (g_Copy_time (mul (constant 5) (add
    h1 (constant 1)))) (g_Trial_Box_join (g_Trial_lossCost h0 h1) (g_Trial_Box_join (g_Copy_time (mul h0 (add h1
    (constant 1)))) (g_Trial_Box_join (g_Copy_time (mul h0 (add h1 (constant 1)))) (g_Trial_Box_join (g_Copy_time (mul
    (constant 5) (add h1 (constant 1)))) (g_LearnRun_Calc_stepCost h0 h1)))))))
theorem g_LearnRun_Feed_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Feed.time (x0 p) (x1 p)) :=
  (add (g_Copy_time (g_LearnRun_Feed_hlen h1)) (add (add (g_LearnRun_Calc_payCost h0 h1) (add (add (add (g_Copy_time
    (g_LearnRun_Feed_size h0 h1)) (g_Copy_time (g_LearnRun_Feed_span h0 h1))) (add (g_LearnRun_Calc_stepCost h0 h1)
    (constant 1))) (constant 1))) (constant 1)))
theorem g_Axis_Scan_workTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) (h2 : Bool) :
  Poly (fun p => GraphRegularity.Gate.Axis.Scan.workTime (x0 p) (x1 p) h2) :=
  (g_Axis_Work_cost h0 (g_Machine_precision h0 h1) (g_Addr_changeTime h0 h1 h2))
theorem g_Axis_Scan_missTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Axis.Scan.missTime (x0 p) (x1 p)) :=
  (add (g_Axis_Scan_seekTime h0 h1) (add (g_Axis_Scan_pushTime h0 (g_Machine_precision h0 h1)) (constant 1)))
end GraphRegularity.Gate.Trial.Growth
