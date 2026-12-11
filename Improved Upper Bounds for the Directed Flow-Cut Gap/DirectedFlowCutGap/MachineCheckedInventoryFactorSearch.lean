import DirectedFlowCutGap.MachineCheckedFallbackInventory
import DirectedFlowCutGap.MachineCheckedTrialGraphFallback

/-! Feed the checked mask inventory to the addressed exact factor search.
The existing empty-cut and small-cap branches still skip enumeration. -/
namespace DirectedFlowCutGap.MachineCheckedInventoryFactorSearch

open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackFactorSearch (Result)

private def runPrepared {n : ℕ} (engine : MachineGraphFactorSearch.Engine) (A : Adjacency n)
    (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (hi initial : ℕ) : Result :=
  if hi=0 then ⟨0,0,initial,0⟩
  else
    let ds := ChargedEdgeThresholdDemands.demands A w
    let empty := StoredCorridorClosure.check A ds.1 ∅
    let upfront := initial+ds.2+empty.2
    if empty.1 then ⟨0,0,upfront,0⟩
    else if hi≤2 then ⟨1,0,upfront,0⟩
    else
      let cuts := MachineCheckedFallbackInventory.buildUsingFlags A ds.1 flags
      let data := MeasuredFallbackCoordinates.build A w flags exactFlags
      let sought := (engine.run A w data.1 cuts.1 hi.bits).getD ⟨0,0,0,0⟩
      ⟨sought.factor,sought.trials,upfront+cuts.2+data.2+sought.controlWork,sought.trialWork⟩

def runWithFlags {n : ℕ} (engine : MachineGraphFactorSearch.Engine) (A : Adjacency n) (w : Weights n)
    (support : MeasuredFallbackCheckedSupport.Data n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0)) : Result :=
  let hi := MeasuredFallbackCheckedSupport.cap support
  let limit := DirectNaturalView.decode hi.1
  runPrepared engine A w flags exactFlags limit.1 (support.work+hi.2+limit.2)

private def projection (result : Result) : ℕ × ℕ × ℕ := (result.factor,result.calls,result.trialWork)

private theorem inventory_same {n : ℕ} (A : Adjacency n) (w : Weights n) (zero : Finset (Edge n))
    (flags : Adjacency n) (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (zeroSet : zero = Finset.univ.filter (fun e => originalWeight A w e=0)) :
    (MachineCheckedFallbackInventory.buildUsingFlags A (demands A w) flags).1 =
      (MeasuredFallbackCutEnumeration.buildPreparedMasks A (demands A w) zero).1 := by
  have saved (e : Edge n) : flags[e.1.val][e.2.val] = decide (e ∈ zero) := by
    obtain ⟨s,t⟩ := e
    rw [exactFlags,zeroSet]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact (MachineCheckedFallbackInventory.buildUsingFlags_value A (demands A w) flags zero saved).trans
    (MachineCheckedFallbackInventory.build_masks A w zero zeroSet)

private theorem prepared_same {n : ℕ} (engine : MachineGraphFactorSearch.Engine) (A : Adjacency n) (w : Weights n)
    (zero : Finset (Edge n)) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (hi initial : ℕ) (zeroSet : zero = Finset.univ.filter (fun e => originalWeight A w e=0)) :
    projection (runPrepared engine A w flags exactFlags hi initial) =
      projection (MeasuredFallbackFactorSearch.runPreparedWithSearch A w zero hi initial
        (fun cuts =>
          let data := MeasuredFallbackCoordinates.build A w flags exactFlags
          (engine.run A w data.1 cuts,data.2))
        (fun oracle k => (oracle k.bits).getD ⟨0,0,0,0⟩)) := by
  simp only [runPrepared,MeasuredFallbackFactorSearch.runPreparedWithSearch_eq]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · have inventories := inventory_same A w zero flags exactFlags zeroSet
        rw [← ChargedEdgeThresholdDemands.demands_value A w] at inventories
        simp only [projection,inventories]

theorem runWithFlags_same {n : ℕ} (engine : MachineGraphFactorSearch.Engine) (A : Adjacency n) (w : Weights n)
    (support : MeasuredFallbackCheckedSupport.Data n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (zeroSet : support.zero = Finset.univ.filter (fun e => originalWeight A w e=0)) :
    let now := runWithFlags engine A w support flags exactFlags
    let before := MachineGraphFactorSearch.runWithEngineFlags engine A w support flags exactFlags
    (now.factor,now.calls,now.trialWork) = (before.factor,before.calls,before.trialWork) :=
  prepared_same engine A w support.zero flags exactFlags _ _ zeroSet

def runUsing {n : ℕ} (engine : MachineGraphFactorSearch.Engine) (A : Adjacency n) (w : Weights n) : Result :=
  let support := MeasuredFallbackCheckedSupport.buildWithFlags A w
  runWithFlags engine A w support.1 support.2
    (MeasuredFallbackCheckedSupport.flags_value A w)

def run {n : ℕ} (A : Adjacency n) (w : Weights n) : Result :=
  runUsing (MachineCheckedTrialGraphFallback.engine n.size) A w

private theorem zeroSet {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (MeasuredFallbackCheckedSupport.buildWithFlags A w).1.zero =
      Finset.univ.filter (fun e => originalWeight A w e=0) :=
  (MeasuredFallbackCheckedSupport.build_zero A w).trans (MeasuredFallbackSupport.build_zero A w)

theorem runUsing_same {n : ℕ} (engine : MachineGraphFactorSearch.Engine) (A : Adjacency n) (w : Weights n) :
    let now := runUsing engine A w
    let before := MachineGraphFactorSearch.runWithEngine engine A w
    (now.factor,now.calls,now.trialWork) = (before.factor,before.calls,before.trialWork) :=
  runWithFlags_same engine A w _ _
    (MeasuredFallbackCheckedSupport.flags_value A w) (zeroSet A w)

theorem run_same {n : ℕ} (A : Adjacency n) (w : Weights n) :
    let now := run A w
    let before := MachineCheckedTrialGraphFallback.evaluate A w
    (now.factor,now.calls,now.trialWork) = (before.factor,before.calls,before.trialWork) :=
  runUsing_same (MachineCheckedTrialGraphFallback.engine n.size) A w

theorem run_exact {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (run A w).factor = RationalInstanceEdgeFactor.least A w :=
  (congrArg Prod.fst (run_same A w)).trans (MachineCheckedTrialGraphFallback.evaluate_exact A w)

private theorem prepared_setup_paid {n : ℕ}
    (engine : MachineGraphFactorSearch.Engine) (A : Adjacency n) (w : Weights n)
    (zero : Finset (Edge n)) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (hi initial : ℕ) (support : zero = Finset.univ.filter (fun e => originalWeight A w e=0)) :
    (runPrepared engine A w flags exactFlags hi initial).setup ≤
      (MeasuredFallbackFactorSearch.runPreparedWithSearch A w zero hi initial
        (fun cuts =>
          let data := MeasuredFallbackCoordinates.build A w flags exactFlags
          (engine.run A w data.1 cuts,data.2))
        (fun oracle k => (oracle k.bits).getD ⟨0,0,0,0⟩)).setup+
      MachineCheckedFallbackInventory.budgetUsingFlags n (demands A w).length := by
  simp only [runPrepared,MeasuredFallbackFactorSearch.runPreparedWithSearch_eq]
  split
  · exact Nat.le_add_right _ _
  · split
    · exact Nat.le_add_right _ _
    · split
      · exact Nat.le_add_right _ _
      · have inventories := inventory_same A w zero flags exactFlags support
        have paid := MachineCheckedFallbackInventory.buildUsingFlags_paid A (demands A w) flags
        rw [← ChargedEdgeThresholdDemands.demands_value A w] at inventories
        rw [← ChargedEdgeThresholdDemands.demands_value A w] at paid ⊢
        simp only [inventories]
        omega

theorem runUsing_setup_paid {n : ℕ} (engine : MachineGraphFactorSearch.Engine) (A : Adjacency n) (w : Weights n) :
    (runUsing engine A w).setup ≤ (MachineGraphFactorSearch.runWithEngine engine A w).setup+
      MachineCheckedFallbackInventory.budgetUsingFlags n (demands A w).length :=
  prepared_setup_paid engine A w _ _
    (MeasuredFallbackCheckedSupport.flags_value A w) _ _ (zeroSet A w)

theorem run_setup_paid {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (run A w).setup ≤ (MachineCheckedTrialGraphFallback.evaluate A w).setup+
      MachineCheckedFallbackInventory.budgetUsingFlags n (demands A w).length :=
  runUsing_setup_paid (MachineCheckedTrialGraphFallback.engine n.size) A w

end DirectedFlowCutGap.MachineCheckedInventoryFactorSearch
