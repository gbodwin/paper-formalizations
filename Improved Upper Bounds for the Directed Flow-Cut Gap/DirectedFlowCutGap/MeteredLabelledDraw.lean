import DirectedFlowCutGap.MeteredLabelledPreparation
import DirectedFlowCutGap.MeteredPreparedDraw

/-! Sample one index and read one local cut from each retained list. This
ledger includes the binary lookup and a stated allowance per finite union. -/
namespace DirectedFlowCutGap.MeteredLabelledDraw

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw)
open BinaryRational (StoredBounded)
open UniformShortBlocks (atPadded)
open MeteredLabelledPreparation (lists)

private theorem short_lists {n k : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (checked : LabelledSurplusDraw.check A w label = true) :
    ∀ row ∈ lists A w label, row.length ≤ 2*n := by
  intro row found
  obtain ⟨owner,observed,rfl⟩ := List.mem_map.mp found
  let S := LabelledSurplusDraw.block A label owner
  let B := RefinedSurplusBlocks.restrict A S
  have active := (UsedSurplusLabels.ordered_mem label owner).mp observed
  obtain ⟨vertex, _, _⟩ := Finset.mem_image.mp active
  have positive : 0 < n := vertex.isLt.pos
  rw [UsedSurplusLabels.check_eq, Bool.and_eq_true] at checked
  have accepted : RationalEdgeDecomposition.originalTotal B w < 1 ∨ SurplusExcessWire.Accepted B w :=
    of_decide_eq_true (List.all_eq_true.mp checked.2 owner observed)
  change (RefinedSurplusBlocks.localCuts A w S).length ≤ 2*n
  unfold RefinedSurplusBlocks.localCuts
  change (if RationalEdgeDecomposition.originalTotal B w < 1 then [∅] else
    NormalizedSurplusQuota.cuts B w).length ≤ 2*n
  by_cases below : RationalEdgeDecomposition.originalTotal B w < 1
  · simp only [ite_eq_left below, List.length_singleton]
    omega
  · rw [ite_eq_right below]
    exact (SurplusExcessWire.family_spec B w (accepted.resolve_left below)).2.1


private theorem lists_cover {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (i : Fin (2*n)) (e : Edge n) :
    e ∈ LabelledSurplusDraw.build A w label i ↔ ∃ row ∈ lists A w label, e ∈ atPadded row i := by
  rw [← UsedSurplusLabels.build_eq A w label i]
  simp only [lists, List.mem_map, UsedSurplusLabels.build, Finset.mem_biUnion]
  constructor
  · rintro ⟨owner,selected,inside⟩
    exact ⟨_,⟨owner,(UsedSurplusLabels.ordered_mem label owner).mpr selected,rfl⟩,inside⟩
  · rintro ⟨row,⟨owner,selected,rfl⟩,inside⟩
    exact ⟨owner,(UsedSurplusLabels.ordered_mem label owner).mp selected,inside⟩

def draw {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (trials : Nat) (tape : Bits) : Option (Draw n) × Nat :=
  MeteredPreparedDraw.run (MeteredLabelledPreparation.run A w label) trials tape

def budget (n k width trials : Nat) : Nat :=
  MeteredLabelledPreparation.budget n k width + MeteredPreparedDraw.budget n trials

theorem draw_spec {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (trials : Nat) (tape : Bits) (positive : 1 ≤ width) (size : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (draw A w label trials tape).1 = LabelledSurplusDraw.draw A w label trials tape ∧
      (draw A w label trials tape).2 ≤ budget n k width trials := by
  have prep := MeteredLabelledPreparation.run_spec A w label positive size fits
  obtain ⟨value, paid⟩ := MeteredPreparedDraw.run_spec (MeteredLabelledPreparation.run A w label)
    trials tape (LabelledSurplusDraw.check A w label) (lists A w label)
    (LabelledSurplusDraw.build A w label) prep.1 (by
      intro checked
      have count : (lists A w label).length ≤ n := by
        simpa only [lists,List.length_map] using UsedSurplusLabels.ordered_length label
      exact ⟨count, short_lists A w label checked, lists_cover A w label⟩)
  exact ⟨value, paid.trans (Nat.add_le_add_right prep.2 _)⟩

end DirectedFlowCutGap.MeteredLabelledDraw
