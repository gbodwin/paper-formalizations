import TrialCosts4
namespace GraphRegularity.Gate.Trial.Growth
theorem g_Orbit_per {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Orbit.per (x0 p) (x1 p)) :=
  (add (add (g_Orbit_lineCost h0 h1) (add (add (add (g_Axis_size h0 h1) (constant 1)) (add (g_Axis_size h0 h1)
    (constant 1))) (constant 1))) (constant 1))
theorem g_Trial_calibrateCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.calibrateCost (x0 p) (x1 p)) :=
  (g_Trial_Box_join (g_Copy_time (mul (mul h0 h0) (add h1 (constant 1)))) (g_Trial_Box_join (g_Copy_time (mul
    (constant 5) (add h1 (constant 1)))) (g_Trial_Box_join (g_Trial_tauCost h0 h1) (g_Trial_Box_join (add (mul
    (constant 5) (add h1 (constant 1))) (mul (mul h0 h0) (add h1 (constant 1)))) (g_Trial_Box_join
    (g_Trial_rebuildTime h0 h1) (mul (constant 5) (add h1 (constant 1))))))))
theorem g_Trial_singletonListCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.singletonListCost (x0 p) (x1 p)) :=
  (g_Trial_Box_join (g_Copy_time (mul (mul h0 h0) (add h1 (constant 1)))) (g_Trial_Box_join (g_Trial_blocksCost (mul
    h0 h0) h1) (g_Trial_Box_join (g_Trial_onesCost h0 h1) (g_Trial_allCost h0))))
theorem g_Trial_prepareCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) (h2 : Bool) :
  Poly (fun p => GraphRegularity.Gate.Trial.prepareCost (x0 p) (x1 p) h2) :=
  (g_Trial_Box_join (g_Copy_time (mul (mul h0 h0) (add h1 (constant 1)))) (g_Trial_Box_join (g_Copy_time (mul (mul h0
    h0) (add h1 (constant 1)))) (g_Trial_Box_join (g_Copy_time (mul h0 (add h1 (constant 1)))) (g_Trial_Box_join
    (g_Copy_time (mul (constant 5) (add h1 (constant 1)))) (g_Trial_Box_join (g_Trial_matCost h0 h1 h2) (add (mul
    (constant 5) (add h1 (constant 1))) (add (mul h0 (add h1 (constant 1))) (add (mul (mul h0 h0) (add h1 (constant
    1))) (mul (mul h0 h0) (add h1 (constant 1)))))))))))
theorem g_Trial_installCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.installCost (x0 p) (x1 p)) :=
  (g_Trial_Box_join (g_Copy_time (add h1 (constant 1))) (g_Trial_Box_join (g_Copy_time (mul (constant 5) (add h1
    (constant 1)))) (g_Trial_Box_join (g_Trial_addCostM h0 h1) (g_Trial_Box_join (add (mul (constant 5) (add h1
    (constant 1))) (add (add h1 (constant 1)) (mul (mul h0 h0) (add h1 (constant 1))))) (g_Trial_Box_join (g_Copy_time
    (add (add h0 (constant 1)) (add h0 (constant 1)))) (g_Copy_time (add h1 (constant 1))))))))
theorem g_Trial_succeedCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.succeedCost (x0 p) (x1 p)) :=
  (g_Trial_Box_join (mul h0 (add h1 (constant 1))) (g_Trial_Box_join (mul (mul h0 h0) (add h1 (constant 1)))
    (g_Trial_produceCost h0 h1)))
theorem g_Trial_startCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Trial.startCost (x0 p) (x1 p)) :=
  (g_Trial_Box_join (g_Trial_countCost h0 h1 (g_Algorithmic_trials h0)) (g_LearnRun_Train_initCost h0 h1))
theorem g_LearnRun_Pass_reject {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Pass.reject (x0 p) (x1 p)) :=
  (add (add (add (g_LearnRun_Feed_span h0 h1) (constant 1)) (add (g_LearnRun_Feed_time h0 h1) (constant 1))) (constant
    1))
theorem g_Axis_Scan_foundTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Axis.Scan.foundTime (x0 p) (x1 p)) :=
  (add (g_Axis_Scan_seekTime h0 h1) (add (g_Axis_Scan_workTime h0 h1 true) (constant 1)))
theorem g_Axis_Scan_mapTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Axis.Scan.mapTime (x0 p) (x1 p)) :=
  (add (add (add (g_Axis_Scan_popTime h0 (g_Machine_precision h0 h1)) (add (g_Axis_Scan_workTime h0 h1 false)
    (constant 1))) (add (add (g_Axis_size h0 (g_Machine_precision h0 h1)) (constant 1)) (constant 1)))
    (g_Axis_Scan_pushTime h0 (g_Machine_precision h0 h1)))
theorem g_Orbit_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Orbit.time (x0 p) (x1 p)) :=
  (add (add (mul h0 (add h0 (constant 2))) (constant 1)) (add (add (add h0 (constant 1)) (add (mul h0 (g_Orbit_per h0
    h1)) (add (add (mul h0 (g_Orbit_per h0 h1)) (add (add (mul h0 (add h0 (constant 1))) (constant 1)) (constant 1)))
    (constant 1)))) (constant 1)))
theorem g_Trial_inspectRCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.inspectRCost (x0 p) (x1 p) (x2 p)) :=
  (g_Trial_Box_join (g_Trial_prepareCost h0 h1 false) (g_Trial_Box_join (g_Trial_askCost h0 h1 h2) (g_Trial_Box_join
    (mul (mul h0 h0) (add h1 (constant 1))) (g_Trial_judgeCost h0 h1))))
theorem g_Axis_Scan_allowance {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Axis.Scan.allowance (x0 p) (x1 p) (x2 p)) :=
  (add (add (g_Axis_Scan_foundTime h0 h1) (g_Axis_Scan_eraseTime h0 (g_Machine_precision h0 h1) h2))
    (g_Axis_Scan_endTime h0 (g_Machine_precision h0 h1) h2))
theorem g_Axis_Loop_mapTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Axis.Loop.mapTime (x0 p) (x1 p) (x2 p)) :=
  (add (mul h2 (g_Axis_Scan_mapTime h0 h1)) (g_Axis_Scan_endTime h0 (g_Machine_precision h0 h1) (mul h2
    (g_Axis_Rows_slot h0 (g_Machine_precision h0 h1)))))
theorem g_Trial_testRCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.testRCost (x0 p) (x1 p) (x2 p)) :=
  (g_Trial_Box_join (g_Trial_inspectRCost h0 h1 h2) (g_Trial_Box_join (add (add h0 (constant 1)) (add h0 (constant
    1))) (add h1 (constant 1))))
theorem g_Trial_rowCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.rowCost (x0 p) (x1 p) (x2 p)) :=
  (g_Trial_Box_join (g_Trial_inspectRCost h0 h1 h2) (g_Trial_installCost h0 h1))
theorem g_Axis_Loop_searchTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Axis.Loop.searchTime (x0 p) (x1 p) (x2 p)) :=
  (add (mul h2 (g_Axis_Scan_missTime h0 h1)) (g_Axis_Scan_allowance h0 h1 (mul h2 (g_Axis_Rows_slot h0
    (g_Machine_precision h0 h1)))))
theorem g_Trial_rowsCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Gate.Trial.rowsCost (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (g_Trial_Box_join (g_Trial_blankCost h0 h1) (g_Trial_Box_repeatTime h3 (g_Trial_rowCost h0 h1 h2)))
theorem g_Axis_Loop_stage {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Axis.Loop.stage (x0 p) (x1 p) (x2 p)) :=
  (add (add (add (g_Axis_Loop_diagTime h0 h1) (add (add (mul h2 (g_Axis_Rows_slot h0 (g_Machine_precision h0 h1)))
    (constant 1)) (constant 1))) (add (add (g_Axis_Loop_mapTime h0 h1 h2) (constant 1)) (constant 1))) (add (add
    (g_Axis_Loop_searchTime h0 h1 h2) (constant 1)) (constant 1)))
theorem g_Trial_beginCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Gate.Trial.beginCost (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (g_Trial_Box_join (g_Trial_tryPlayCost h0 h1) (g_Trial_Box_join (g_Trial_rowsCost h0 h1 h2 h3) (g_Trial_testRCost h0
    h1 h2)))
theorem g_Axis_Loop_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Axis.Loop.time (x0 p) (x1 p) (x2 p)) :=
  (add (mul h2 (g_Axis_Loop_stage h0 h1 (mul (constant 2) h0))) (constant 1))
theorem g_Axis_Loop_budget {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Axis.Loop.budget (x0 p) (x1 p)) :=
  (g_Axis_Loop_time h0 (add h1 (g_Cost_stored h0 h1 h1)) (mul (constant 2) h0))
theorem g_Orbit_Pivot_budget {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Orbit.Pivot.budget (x0 p) (x1 p)) :=
  (add (g_Orbit_time h0 (g_Machine_WL_pivotWidth h0 h1)) (add (g_Axis_Loop_budget h0 h1) (constant 1)))
theorem g_Orbit_Check_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.Orbit.Check.time (x0 p) (x1 p)) :=
  (add (g_Orbit_scaleCost h0 (g_Machine_WL_pivotWidth h0 h1)) (add (add (g_Orbit_Pivot_budget h0 h1) (add (add (mul
    (add (constant 2) h0) (add (g_Machine_WL_pivotWidth h0 h1) (constant 1))) (constant 1)) (constant 1))) (constant
    1)))
theorem g_LearnRun_Pass_price {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Pass.price (x0 p) (x1 p)) :=
  (add (g_Copy_time (g_LearnRun_Feed_hlen (g_LearnRun_Pass_width h0 h1))) (add (add (g_Orbit_Play_time h0
    (g_LearnRun_Pass_width h0 h1)) (add (add (g_Copy_time (g_LearnRun_Feed_size h0 (g_LearnRun_Pass_width h0 h1)))
    (add (add (g_Copy_time (g_LearnRun_Feed_hlen (g_LearnRun_Pass_width h0 h1))) (add (g_Orbit_Check_time h0
    (g_LearnRun_Pass_level h0 h1)) (constant 1))) (constant 1))) (constant 1))) (constant 1)))
theorem g_LearnRun_Pass_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Pass.time (x0 p) (x1 p)) :=
  (add (g_LearnRun_Pass_price h0 h1) (add (g_LearnRun_Pass_accept h0 (g_LearnRun_Pass_width h0 h1))
    (g_LearnRun_Pass_reject h0 (g_LearnRun_Pass_width h0 h1))))
theorem g_LearnRun_Train_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Train.time (x0 p) (x1 p) (x2 p)) :=
  (add (mul h2 (add (g_LearnRun_Pass_time h0 h1) (constant 2))) (add (add (g_LearnRun_Feed_size h0
    (g_LearnRun_Pass_width h0 h1)) (constant 1)) (constant 1)))
theorem g_LearnRun_Choose_attempt {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Choose.attempt (x0 p) (x1 p) (x2 p)) :=
  (add (g_LearnRun_Train_budget h0 (g_LearnRun_Pass_width h0 h1) (g_Cost_innerBudget h0 h2)) (add (add
    (g_LearnRun_Train_initCost h0 (g_LearnRun_Pass_width h0 h1)) (add (add (g_LearnRun_Train_time h0 h1
    (g_Cost_innerBudget h0 h2)) (add (g_LearnRun_Choose_fallback h0 (g_LearnRun_Pass_width h0 h1)) (constant 1)))
    (constant 1))) (constant 1)))
theorem g_LearnRun_Choose_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.LearnRun.Choose.time (x0 p) (x1 p) (x2 p)) :=
  (add (g_Orbit_spent h0 (g_LearnRun_Choose_width h0 h1 h2) (constant 4)) (add (add (add (g_LearnRun_Choose_width h0
    h1 h2) (constant 1)) (add (g_LearnRun_Choose_attempt h0 (add (g_Machine_learnBits h0 h2) h1) h2) (constant 1)))
    (constant 1)))
theorem g_Trial_solveCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.solveCost (x0 p) (x1 p) (x2 p)) :=
  (g_Trial_Box_join (add (add h0 (constant 1)) (add h0 (constant 1))) (g_Trial_Box_join (g_Trial_rebuildTime h0
    (g_Trial_width h0 h1 h2)) (g_Trial_Box_join (g_LearnRun_Choose_time h0 (g_Trial_budget h0 h1 h2) h2)
    (g_Trial_Box_join (mul (mul h0 h0) (add (g_Trial_width h0 h1 h2) (constant 1))) (mul (constant 5) (add
    (g_Trial_width h0 h1 h2) (constant 1)))))))
theorem g_Trial_penaltyCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Gate.Trial.penaltyCost (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (g_Trial_Box_join (g_Trial_prepareCost h0 (g_Trial_width h0 h1 h2) true) (g_Trial_Box_join (mul (mul h0 h0) (add
    (g_Trial_width h0 h1 h2) (constant 1))) (g_Trial_Box_join (g_Trial_askCost h0 (g_Trial_width h0 h1 h2) h3)
    (g_Trial_Box_join (g_Trial_solveCost h0 h1 h2) (g_Trial_advanceCost h0 (g_Trial_width h0 h1 h2))))))
theorem g_Trial_retryRCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) {x4 : Unary.Params → ℕ} (h4 : Poly x4) :
  Poly (fun p => GraphRegularity.Gate.Trial.retryRCost (x0 p) (x1 p) (x2 p) (x3 p) (x4 p)) :=
  (g_Trial_Box_join (mul h3 (add (add h0 (constant 1)) (add h0 (constant 1)))) (g_Trial_Box_join (mul h3 (add
    (g_Trial_width h0 h1 h2) (constant 1))) (g_Trial_penaltyCost h0 h1 h2 h4)))
theorem g_Trial_passCost {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Gate.Trial.passCost (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (g_Trial_Box_join (g_Trial_beginCost h0 (g_Trial_width h0 (g_Machine_WL_slate h0 h1) (mul (constant 8) h2)) h3
    (square h0)) (add (g_Trial_succeedCost h0 (g_Trial_width h0 (g_Machine_WL_slate h0 h1) (mul (constant 8) h2)))
    (g_Trial_retryRCost h0 (g_Machine_WL_slate h0 h1) (mul (constant 8) h2) (square h0) h3)))
theorem g_Trial_lengthTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Gate.Trial.lengthTime (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (g_Trial_Box_join (g_Trial_startCost h0 (g_Trial_wd h0 h1 h2)) (g_Trial_Box_join (g_Trial_Box_searchCost
    (g_Algorithmic_trials h0) (g_Trial_passCost h0 h1 h2 h3)) (mul h0 (add (g_Trial_wd h0 h1 h2) (constant 1)))))
theorem g_Trial_fastLocal {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.fastLocal (x0 p) (x1 p) (x2 p)) :=
  (g_Trial_Box_join (g_Compact_charge h0 (constant 5) (g_Trial_wd h0 (g_Trial_toleranceBits h0 h1 h2) h2))
    (g_Trial_Box_join (g_Trial_calibrateCost h0 (g_Trial_wd h0 (g_Trial_toleranceBits h0 h1 h2) h2)) (g_Trial_Box_join
    (g_Addr_addCost h0) (g_Trial_Box_searchCost h0 (g_Trial_lengthTime h0 (g_Trial_toleranceBits h0 h1 h2) h2
    (constant 0))))))
theorem g_Trial_searchTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Gate.Trial.searchTime (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (g_Trial_Box_join (g_Trial_countCost h0 (g_Trial_wd h0 h1 h2) (square h0)) (g_Trial_Box_searchCost (square h0)
    (g_Trial_lengthTime h0 h1 h2 h3)))
theorem g_Trial_time {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) {x3 : Unary.Params → ℕ} (h3 : Poly x3) :
  Poly (fun p => GraphRegularity.Gate.Trial.time (x0 p) (x1 p) (x2 p) (x3 p)) :=
  (g_Trial_Box_join (g_Trial_searchTime h0 h1 h2 h3) (g_Trial_singletonListCost h0 (g_Trial_wd h0 h1 h2)))
theorem g_Trial_localTime {x0 : Unary.Params → ℕ} (h0 : Poly x0) {x1 : Unary.Params → ℕ} (h1 : Poly x1) {x2 : Unary.Params → ℕ} (h2 : Poly x2) :
  Poly (fun p => GraphRegularity.Gate.Trial.localTime (x0 p) (x1 p) (x2 p)) :=
  (g_Trial_Box_join (g_Compact_charge h0 (constant 5) (g_Trial_wd h0 h1 h2)) (g_Trial_time h0 h1 h2 (constant 0)))
end GraphRegularity.Gate.Trial.Growth
