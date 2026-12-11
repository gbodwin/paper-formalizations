import DirectedFlowCutGap.MachineCheckedCorridorMask
import DirectedFlowCutGap.MachineCheckedInventoryArcScan
import DirectedFlowCutGap.MachinePrunedMaskFeasibility
import DirectedFlowCutGap.MeasuredFallbackCutEnumeration
import DirectedFlowCutGap.MeasuredLiteralCutMask

/-! Check the exact exhaustive cut inventory with addressed mask reads,
including the reached single-restoration work. -/
namespace DirectedFlowCutGap.MachineCheckedFallbackInventory

open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights demands)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge corridorFeasible)
open StoredCorridorCutMask (Mask toCut)
open MachineCheckedCorridorMask (restore restore_value restoreBudget restore_paid)

private def candidates {n : ℕ} (A : Adjacency n) (avoid : Finset (Edge n)) : List (Edge n) :=
  ((RetainedTapeInput.allPairs n).filter fun e => A[e.1.val][e.2.val]).filter fun e => e ∉ avoid

private def allRestored {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) : Bool × ℕ :=
  let rows := (RetainedTapeInput.allPairs n).map (restore A D mask)
  (rows.all Prod.fst,(rows.map Prod.snd).sum+rows.length)

private theorem allRestored_value {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) :
    (allRestored A D mask).1 = ((RetainedTapeInput.allPairs n).filter fun e => e ∈ toCut mask).all
      (fun e => !(corridorFeasible A D ((toCut mask).erase e))) := by
  simp only [allRestored,List.all_map,Function.comp_def,List.all_filter]
  congr 1
  funext edge
  rw [restore_value]
  by_cases selected : edge ∈ toCut mask <;> simp [selected]

private theorem candidates_nodup {n : ℕ} (A : Adjacency n) (avoid : Finset (Edge n)) :
    (candidates A avoid).Nodup :=
  ((RetainedTapeInput.allPairs_nodup n).filter _).filter _

private def buildFrom {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (allowed : List (Edge n))
    (distinct : allowed.Nodup) : List (Mask n) × ℕ :=
  MachinePrunedMaskFeasibility.buildMinimal A D (allRestored A D) allowed.reverse (List.nodup_reverse.mpr distinct)

def build {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) : List (Mask n) × ℕ :=
  buildFrom A D (candidates A avoid) (candidates_nodup A avoid)

def buildUsingFlags {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (excluded : Adjacency n) : List (Mask n) × ℕ :=
  let allowed := MachineCheckedInventoryArcScan.scan A excluded
  let finished := buildFrom A D allowed.1 (MachineCheckedInventoryArcScan.scan_nodup A excluded)
  (finished.1,allowed.2+finished.2)

private def feasibleMinimal {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) : Bool :=
  corridorFeasible A D X &&
    ((RetainedTapeInput.allPairs n).filter fun e => e ∈ X).all
      (fun e => !(corridorFeasible A D (X.erase e)))

private def criterion {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) : Bool :=
  feasibleMinimal A D (toCut mask)

private theorem feasibleMinimal_accepted {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n))
    (kept : feasibleMinimal A D X = true) : corridorFeasible A D X = true :=
  (Bool.and_eq_true_iff.mp kept).1

private theorem feasibleMinimal_reject {n : ℕ} (A : Adjacency n) (D : List (Edge n))
    (X Y : Finset (Edge n)) (subset : X ⊆ Y) (strict : X ≠ Y) (accepted : corridorFeasible A D X = true) :
    feasibleMinimal A D Y = false := by
  have extra : ∃ e ∈ Y, e ∉ X := by
    by_contra! allInside
    exact strict (Finset.Subset.antisymm subset allInside)
  obtain ⟨e,inY,notInX⟩ := extra
  have stillContains : X ⊆ Y.erase e := by
    intro f inX
    exact Finset.mem_erase.mpr ⟨(fun same => notInX (same ▸ inX)),subset inX⟩
  have result := MachinePrunedMaskFeasibility.monotone A D X (Y.erase e) stillContains accepted
  apply Bool.eq_false_of_not_eq_true
  intro kept
  have restored := List.all_eq_true.mp (Bool.and_eq_true_iff.mp kept).2 e
    (List.mem_filter.mpr ⟨RetainedTapeInput.mem_allPairs _,decide_eq_true inY⟩)
  simp only [result,Bool.not_true,Bool.false_eq_true] at restored

private theorem buildFrom_value {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (allowed : List (Edge n))
    (distinct : allowed.Nodup) : (buildFrom A D allowed distinct).1 =
      (MeasuredFallbackCutMasks.enumerate allowed.reverse).1.filter (criterion A D) := by
  apply (List.map_inj_right (fun _ _ same => MeasuredLiteralCutMask.cut_injective same)).mp
  let raw := (MeasuredFallbackCutMasks.enumerate allowed.reverse).1
  have lifted : (raw.filter (criterion A D)).map toCut = (raw.map toCut).filter (feasibleMinimal A D) :=
    (List.filter_map (p := feasibleMinimal A D)).symm
  rw [lifted]
  have finishValue (mask : Mask n) (accepted : corridorFeasible A D (toCut mask) = true) :
      (allRestored A D mask).1 = feasibleMinimal A D (toCut mask) := by
    simp only [feasibleMinimal,accepted,Bool.true_and,allRestored_value]
  simp only [buildFrom,MachinePrunedMaskFeasibility.buildMinimal_value A D (allRestored A D) (feasibleMinimal A D)
    (feasibleMinimal_accepted A D) (feasibleMinimal_reject A D) finishValue,raw,MeasuredFallbackCutMasks.enumerate_cuts]

theorem buildUsingFlags_value {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (excluded : Adjacency n)
    (avoid : Finset (Edge n)) (saved : ∀ e : Edge n, excluded[e.1.val][e.2.val] = decide (e ∈ avoid)) :
    (buildUsingFlags A D excluded).1 = (build A D avoid).1 := by
  simp only [buildUsingFlags,build,buildFrom_value,MachineCheckedInventoryArcScan.scan_value A excluded avoid saved,candidates]

theorem build_value {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    (build A D avoid).1 =
      (MeasuredFallbackCutMasks.enumerate (candidates A avoid).reverse).1.filter (criterion A D) :=
  buildFrom_value A D _ (candidates_nodup A avoid)

theorem build_supported {n : ℕ} (A : Adjacency n) (w : Weights n) (avoid : Finset (Edge n))
    (zero : avoid = Finset.univ.filter (fun e => originalWeight A w e=0)) :
    (build A (demands A w) avoid).1.map toCut = RationalInstanceEdgeFactor.supportedMinimalCutsLocal A w := by
  let D := demands A w
  let raw := (MeasuredFallbackCutMasks.enumerate (candidates A avoid).reverse).1
  let restoreMinimal := fun X : Finset (Edge n) =>
    ((RetainedTapeInput.allPairs n).filter fun e => e ∈ X).all (fun e => !(corridorFeasible A D (X.erase e)))
  have materialized : raw.map toCut = (candidates A avoid).sublists.map List.toFinset := by
    simp only [raw,MeasuredFallbackCutMasks.enumerate_cuts,List.reverse_reverse]
  rw [build_value]
  change (raw.filter (criterion A D)).map toCut = _
  rw [show (raw.filter (criterion A D)).map toCut =
      (raw.map toCut).filter (fun X => corridorFeasible A D X && restoreMinimal X) from
    (List.filter_map (p := fun X => corridorFeasible A D X && restoreMinimal X)).symm,materialized]
  simp only [RationalInstanceEdgeFactor.supportedMinimalCutsLocal,RationalExactEdgeOracle.candidates,
    RationalExactEdgeOracle.checkCut_compiler_eq]
  change ((candidates A avoid).sublists.map List.toFinset).filter (fun X => corridorFeasible A D X && restoreMinimal X) =
    (((candidates A (Finset.univ.filter (fun e => originalWeight A w e=0))).sublists.map List.toFinset).filter
      (RationalExactEdgeOracle.checkDemandCut A D)).filter restoreMinimal
  rw [← zero,List.filter_filter]
  apply List.filter_congr
  intro X present
  obtain ⟨sub,seen,rfl⟩ := List.mem_map.mp present
  have subset : sub.toFinset ⊆ graphEdges (graph A) := by
    intro e edge
    have active := (List.mem_sublists.mp seen).subset (List.mem_toFinset.mp edge)
    exact (mem_graphEdges (graph A) e).mpr ((List.mem_filter.mp (List.mem_filter.mp active).1).2)
  have checkShape : corridorFeasible A D sub.toFinset = RationalExactEdgeOracle.checkDemandCut A D sub.toFinset := by
    apply Bool.eq_iff_iff.mpr
    rw [RationalExactEdgeOracle.corridorFeasible_iff,RationalExactEdgeOracle.checkDemandCut_original_iff]
    exact ⟨fun cut => ⟨subset,cut⟩,And.right⟩
  rw [checkShape,Bool.and_comm]

theorem build_masks {n : ℕ} (A : Adjacency n) (w : Weights n) (avoid : Finset (Edge n))
    (zero : avoid = Finset.univ.filter (fun e => originalWeight A w e=0)) :
    (build A (demands A w) avoid).1 = (MeasuredFallbackCutEnumeration.buildPreparedMasks A (demands A w) avoid).1 :=
  (List.map_inj_right (fun _ _ same => MeasuredLiteralCutMask.cut_injective same)).mp
    ((build_supported A w avoid zero).trans (MeasuredFallbackCutEnumeration.buildPreparedMasks_value A w avoid zero).symm)

private theorem feesBound {α : Type} (rows : List (α × ℕ)) (cap : ℕ)
    (paid : ∀ row ∈ rows, row.2 ≤ cap) : (rows.map Prod.snd).sum+rows.length ≤ rows.length*(cap+1) := by
  have feeFits (k : ℕ) (seen : k ∈ rows.map Prod.snd) : k ≤ cap := by
    obtain ⟨row,listed,rfl⟩ := List.mem_map.mp seen
    exact paid row listed
  have summed := List.sum_le_length_nsmul _ _ feeFits
  rw [List.length_map,nsmul_eq_mul] at summed
  rw [Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_right summed _

private theorem allPairs_length (n : ℕ) : (RetainedTapeInput.allPairs n).length = n*n := by
  simp [RetainedTapeInput.allPairs]

private theorem candidates_length {n : ℕ} (A : Adjacency n) (avoid : Finset (Edge n)) :
    (candidates A avoid).length ≤ n*n := by
  exact (List.length_filter_le ..).trans ((List.length_filter_le ..).trans_eq (allPairs_length n))

private def restoreAllBudget (n demandCount : ℕ) : ℕ :=
  n*n*(restoreBudget n demandCount+1)

private theorem allRestored_paid {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) :
    (allRestored A D mask).2 ≤ restoreAllBudget n D.length := by
  let rows := (RetainedTapeInput.allPairs n).map (restore A D mask)
  have each (row : Bool × ℕ) (listed : row ∈ rows) : row.2 ≤ restoreBudget n D.length := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp listed
    exact restore_paid A D mask e
  have reached := feesBound rows _ each
  have size : rows.length = n*n := by simp only [rows,List.length_map,allPairs_length]
  rw [size] at reached
  simpa only [allRestored,restoreAllBudget,rows,List.length_map,allPairs_length] using reached

def budget (n demandCount : ℕ) : ℕ :=
  MachinePrunedMaskFeasibility.minimalBudget n demandCount (n*n) (restoreAllBudget n demandCount)

private theorem buildFrom_paid {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (edges : List (Edge n))
    (distinct : edges.Nodup) (edgeCount : edges.length ≤ n*n) : (buildFrom A D edges distinct).2 ≤ budget n D.length := by
  have allowedCount : edges.reverse.length ≤ n*n := by simpa only [List.length_reverse] using edgeCount
  exact (MachinePrunedMaskFeasibility.buildMinimal_paid A D (allRestored A D) _ (allRestored_paid A D)
    edges.reverse (List.nodup_reverse.mpr distinct)).trans (MachinePrunedMaskFeasibility.minimalBudget_mono allowedCount)

theorem build_paid {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    (build A D avoid).2 ≤ budget n D.length :=
  buildFrom_paid A D _ (candidates_nodup A avoid) (candidates_length A avoid)

def budgetUsingFlags (n demandCount : ℕ) : ℕ :=
  MachineCheckedInventoryArcScan.budget n+budget n demandCount

theorem buildUsingFlags_paid {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (excluded : Adjacency n) :
    (buildUsingFlags A D excluded).2 ≤ budgetUsingFlags n D.length :=
  Nat.add_le_add (MachineCheckedInventoryArcScan.scan_paid A excluded)
    (buildFrom_paid A D _ (MachineCheckedInventoryArcScan.scan_nodup A excluded)
      (MachineCheckedInventoryArcScan.scan_length A excluded))

end DirectedFlowCutGap.MachineCheckedFallbackInventory
