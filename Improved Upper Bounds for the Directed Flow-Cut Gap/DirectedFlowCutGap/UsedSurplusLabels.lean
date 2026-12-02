import DirectedFlowCutGap.LabelledSurplusDraw
import Mathlib.Data.List.Dedup

/-! Unused label values contribute empty blocks and can be skipped. -/
namespace DirectedFlowCutGap.UsedSurplusLabels

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight originalTotal)
open RationalExactEdgeOracle (Edge)
open RefinedSurplusBlocks (restrict localCuts)
open LabelledSurplusDraw (block)
open UniformShortBlocks (atPadded atPadded_get)
open SurplusExcessWire (Accepted)

def active {n k : Nat} (label : Fin n → Fin k) : Finset (Fin k) :=
  Finset.univ.image label

theorem active_card {n k : Nat} (label : Fin n → Fin k) : (active label).card ≤ n := by
  unfold active
  exact Finset.card_image_le.trans_eq (by simp)

def ordered {n k : Nat} (label : Fin n → Fin k) : List (Fin k) :=
  ((List.finRange n).map label).dedup

theorem ordered_mem {n k : Nat} (label : Fin n → Fin k) (owner : Fin k) :
    owner ∈ ordered label ↔ owner ∈ active label := by
  simp [ordered, active, List.mem_map]

theorem ordered_length {n k : Nat} (label : Fin n → Fin k) : (ordered label).length ≤ n := by
  unfold ordered
  exact (List.dedup_sublist _).length_le.trans_eq (by simp)

def accepted {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (owner : Fin k) : Prop :=
  let B := restrict A (block A label owner)
  originalTotal B w < 1 ∨ Accepted B w

instance {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (owner : Fin k) : Decidable (accepted A w label owner) := by
  unfold accepted
  infer_instance

private theorem absent_block {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k)
    {owner : Fin k} (absent : owner ∉ active label) : block A label owner = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e inside
  exact absent (Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, (Finset.mem_filter.mp inside).2⟩)

private theorem empty_total {n : Nat} (A : Adjacency n) (w : Weights n) :
    originalTotal (restrict A ∅) w = 0 := by
  unfold originalTotal
  apply Finset.sum_eq_zero
  rintro ⟨u,v⟩ _
  simp [originalWeight, restrict]

private theorem absent_accepted {n k : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) {owner : Fin k} (absent : owner ∉ active label) :
    accepted A w label owner := by
  unfold accepted
  dsimp only
  rw [absent_block A label absent, empty_total A w]
  exact Or.inl (by norm_num)

private theorem absent_cut {n k : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) {owner : Fin k} (absent : owner ∉ active label)
    (t : Fin (2*n)) : atPadded (localCuts A w (block A label owner)) t = ∅ := by
  rw [absent_block A label absent]
  unfold localCuts
  simp only [empty_total A w, zero_lt_one, ite_true]
  rw [atPadded_get _ t (by simp)]
  exact List.mem_singleton.mp (UniformFamilyPad.repeatTo_member (List.get_mem _ _))

theorem check_eq {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) :
    LabelledSurplusDraw.check A w label =
      (((RetainedTapeInput.allPairs n).all fun e =>
        !A[e.1.val][e.2.val] || decide (label e.1 = label e.2)) &&
        ((ordered label).all fun i => decide (accepted A w label i))) := by
  unfold LabelledSurplusDraw.check
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  constructor
  · intro all i _
    exact all i (List.mem_finRange i)
  · intro selected i _
    by_cases present : i ∈ active label
    · exact selected i ((ordered_mem label i).mpr present)
    · exact decide_eq_true (absent_accepted A w label present)

def build {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (slot : Fin (2*n)) : Finset (Edge n) :=
  (active label).biUnion fun i => atPadded (localCuts A w (block A label i)) slot

theorem build_eq {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (slot : Fin (2*n)) : build A w label slot = LabelledSurplusDraw.build A w label slot := by
  unfold build LabelledSurplusDraw.build RefinedSurplusBlocks.build
    UniformShortBlocks.shortFamily UniformShortBlocks.alignedFamily
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, _, inside⟩
    exact ⟨i,inside⟩
  · rintro ⟨i,inside⟩
    by_cases present : i ∈ active label
    · exact ⟨i,present,inside⟩
    · rw [absent_cut A w label present slot] at inside
      exact (Finset.notMem_empty e inside).elim

end DirectedFlowCutGap.UsedSurplusLabels
