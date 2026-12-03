import DirectedFlowCutGap.CheckedQuotaArcReads
import DirectedFlowCutGap.BalancedQuotaSum

/-! Collect the actual arc fields for the original total. The scan is
ambient, and the addition allowance depends on the number of actual arcs. -/
namespace DirectedFlowCutGap.CheckedQuotaMass

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal originalWeight)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)

private def allFalse (n : Nat) : Adjacency n := Vector.replicate n (Vector.replicate n false)

private def entries {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :=
  CheckedQuotaArcReads.run A (allFalse n) w fits

def run {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) : Fraction × Nat :=
  let selected := entries A w fits
  let sum := BalancedQuotaSum.run (selected.1.map Subtype.val)
  (sum.1, selected.2+sum.2+8*selected.1.length+4)

def budget (n arcs width : Nat) : Nat :=
  CheckedQuotaArcReads.budget n width + BalancedQuotaSum.budget arcs width + 8*arcs + 4

theorem budget_mono {n a b width : Nat} (h : a ≤ b) : budget n a width ≤ budget n b width := by
  have sums : BalancedQuotaSum.budget a width ≤ BalancedQuotaSum.budget b width := by
    unfold BalancedQuotaSum.budget
    gcongr
  unfold budget
  omega

theorem run_spec {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (dimension : n.size ≤ width) :
    (decode (run A w fits).1).value = originalTotal A w ∧
      StoredBounded (run A w fits).1 (n*n*(width+1)+1) ∧
      (run A w fits).2 ≤ budget n (arcSet A).card width := by
  let selected := entries A w fits
  let fields := selected.1.map Subtype.val
  let all := RetainedTapeInput.allPairs n
  let keep := fun e : Edge n => A[e.1.val][e.2.val]
  have gather := CheckedQuotaArcReads.run_spec A (allFalse n) w fits dimension
  have entriesEq : selected.1 = (all.filter keep).map (fun e => ⟨w[e.1.val][e.2.val],fits e⟩) := by
    change (CheckedQuotaArcReads.run A (allFalse n) w fits).1 = _
    simpa only [keep,all,allFalse,Vector.getElem_replicate,Bool.not_false,Bool.and_true] using gather.1
  have paid : selected.2 ≤ CheckedQuotaArcReads.budget n width := gather.2
  have fieldCount : fields.length = (arcSet A).card := by
    change (selected.1.map Subtype.val).length = _
    rw [List.length_map, entriesEq, List.length_map]
    let scanned := all.filter keep
    have distinct := (RetainedTapeInput.allPairs_nodup n).filter keep
    have arcs : scanned.toFinset = arcSet A := by
      ext e
      rw [arcSet_value, mem_graphEdges]
      simp [scanned, keep, all, BinaryFractionalWalkOracle.graph, EncodedIntegerShortestPaths.graph]
    change scanned.length = _
    rw [← List.toFinset_card_of_nodup distinct, arcs]
  have number : fields.length ≤ n*n := by
    rw [fieldCount]
    simpa only [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ (arcSet A)
  have fieldFits (x : Fraction) (seen : x ∈ fields) : StoredBounded x width := by
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp seen
    exact f.prop
  have exactSum := BalancedQuotaSum.value_width width fields fieldFits
  have sumBound := BalancedQuotaSum.paid width fields fieldFits
  rw [fieldCount] at sumBound
  have valueSum : (fields.map fun x => (decode x).value).sum = originalTotal A w := by
    let read (e : Edge n) := MeasuredUnitBudgetPreparation.arcFraction A w e
    have fieldsEq : fields = (all.filter keep).map read := by
      change (selected.1.map Subtype.val) = _
      rw [entriesEq,List.map_map]
      apply List.map_congr_left
      intro e member
      have h : A[e.1.val][e.2.val] = true := (List.mem_filter.mp member).2
      simp [read, MeasuredUnitBudgetPreparation.arcFraction, h]
    have full : (all.map (originalWeight A w)).sum = originalTotal A w := by
      rw [← List.sum_toFinset _ (RetainedTapeInput.allPairs_nodup n)]
      unfold originalTotal
      congr 1
      ext e
      simp
    rw [fieldsEq,List.map_map]
    have known : (fun e => (decode (read e)).value) = originalWeight A w := by
      funext e
      exact MeasuredUnitBudgetPreparation.arcFraction_value A w e
    simp only [Function.comp_def,known]
    rw [← full]
    -- The filtered entries are precisely the non-absent positions.
    induction all with
    | nil => rfl
    | cons e tail ih =>
      cases h : keep e
      · have z : originalWeight A w e = 0 := by
          change A[e.1.val][e.2.val] = false at h
          simp [originalWeight,h]
        simp [h,z,ih]
      · simp [h,ih]
  have wider : fields.length*(width+1)+1 ≤ n*n*(width+1)+1 := by gcongr
  have fit := BinaryFractionalWalkBounds.stored_mono exactSum.2.2 wider
  refine ⟨exactSum.1.trans valueSum,fit,?_⟩
  change selected.2+(BalancedQuotaSum.run fields).2+8*selected.1.length+4 ≤ _
  have selectedLen : selected.1.length = fields.length := by simp [fields]
  unfold budget
  omega

end DirectedFlowCutGap.CheckedQuotaMass
