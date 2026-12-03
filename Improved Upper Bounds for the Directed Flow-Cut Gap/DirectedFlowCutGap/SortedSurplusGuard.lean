import DirectedFlowCutGap.OptimalQuotaCeiling
import DirectedFlowCutGap.LabelledLocalSpan

/-! Replace repeated candidate ceiling checks with one sorted weight list. -/
namespace DirectedFlowCutGap.SortedSurplusGuard

open scoped BigOperators NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalNearUnitEdgeFamily (mandatory)

private def nonmandatory {n : Nat} (A : Adjacency n) (w : Weights n) : List (Edge n) :=
  let M := mandatory A w
  (RetainedTapeInput.allPairs n).filter fun e => decide (e ∉ M)

private def weights {n : Nat} (A : Adjacency n) (w : Weights n) : List ℚ≥0 :=
  (nonmandatory A w).map (originalWeight A w)

private theorem reserve_exact {n : Nat} (A : Adjacency n) (w : Weights n) (count : Nat) (t : ℚ≥0) :
    OptimalQuotaCeiling.reserve count (weights A w) t = (count : ℚ≥0)*t+SurplusExcess.excess A w t := by
  have nodup : (nonmandatory A w).Nodup :=
    (RetainedTapeInput.allPairs_nodup n).filter (fun e => decide (e ∉ mandatory A w))
  have support : (nonmandatory A w).toFinset = (Finset.univ : Finset (Edge n)) \ mandatory A w := by
    ext e
    simp [nonmandatory]
  unfold OptimalQuotaCeiling.reserve weights SurplusExcess.excess
  simp only [List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ nodup, support]

def admits {n : Nat} (A : Adjacency n) (w : Weights n) (span : Nat) : Prop :=
  4 ≤ n ∧ 1 < originalTotal A w ∧
    OptimalQuotaCeiling.largest (span - (mandatory A w).card) (weights A w) ≤ 3/4

instance {n : Nat} (A : Adjacency n) (w : Weights n) (span : Nat) : Decidable (admits A w span) := by
  unfold admits
  infer_instance

theorem admits_iff {n : Nat} (A : Adjacency n) (w : Weights n) (span : Nat) :
    admits A w span ↔ ∃ t, SurplusExcess.admittedWithin A w span t := by
  constructor
  · rintro ⟨nodes, total, price⟩
    obtain ⟨t, witness⟩ := (OptimalQuotaCeiling.exists_ceiling_iff _ _ _).mpr price
    rw [reserve_exact A w] at witness
    exact ⟨t,nodes,total,witness⟩
  · rintro ⟨t,nodes,total,price⟩
    refine ⟨nodes,total,?_⟩
    apply (OptimalQuotaCeiling.exists_ceiling_iff _ _ _).mp
    exact ⟨t,(reserve_exact A w _ _).le.trans price⟩

end DirectedFlowCutGap.SortedSurplusGuard
