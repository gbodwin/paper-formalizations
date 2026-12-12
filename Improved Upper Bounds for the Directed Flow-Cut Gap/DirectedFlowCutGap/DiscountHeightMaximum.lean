import DirectedFlowCutGap.AutomaticDistanceDiscount

/-! For a fixed zero root, the automatically constructed height is
pointwise greatest among admissible potentials in the unit interval.
This need not minimize the total adjusted mass. -/
namespace DirectedFlowCutGap.DiscountHeightMaximum

open scoped NNReal NNRat ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (weights)
open RationalClippedThresholdDistance (read_eq le_distance_iff)
open DiscountAuxiliaryGraph (complete costs price costs_eq price_le)
open DiscountDistanceHeight (height start bounded steps ordered)
open PotentialDiscountPaths (Arc telescope)
open RationalPotentialDiscount (floorQ realH)
variable {n : ℕ}

def Feasible (A : Adjacency n) (D : List (Arc n)) (root : Fin n) (h : Fin n → ℚ≥0) : Prop :=
  h root = 0 ∧ (∀ i, h i ≤ 1) ∧
  (∀ e ∈ graphEdges (graph A), floorQ n + h e.2 ≤ (n : ℚ≥0)⁻¹ + h e.1) ∧
  ∀ e ∈ D, h e.1 ≤ h e.2

theorem feasible (A : Adjacency n) (D : List (Arc n)) (root : Fin n) :
    Feasible A D root (height A D root) := by
  refine ⟨start ..,fun i => ?_,steps A D root,ordered A D root⟩
  have step := bounded A D root root i
  rw [start,zero_add] at step
  have priceOne := price_le A D (root,i)
  rw [costs_eq] at priceOne
  exact step.trans (by exact_mod_cast priceOne)

theorem transition {A : Adjacency n} {D : List (Arc n)} {root : Fin n} {h : Fin n → ℚ≥0}
    (legal : Feasible A D root h) (e : Arc n) :
    h e.2 ≤ h e.1 + price A D e := by
  unfold price
  split
  · rename_i reverse
    rw [add_zero]
    exact legal.2.2.2 (e.2,e.1) reverse
  · split
    · rename_i edge
      have move := legal.2.2.1 e ((mem_graphEdges ..).mpr edge)
      have two : (n : ℚ≥0)⁻¹ = floorQ n + floorQ n := by
        rw [← two_mul,floorQ,mul_inv_rev,mul_comm (n : ℚ≥0)⁻¹,← mul_assoc,
          mul_inv_cancel₀ (by norm_num),one_mul]
      rw [two,add_assoc] at move
      rw [add_comm]
      exact le_of_add_le_add_left move
    · exact (legal.2.1 _).trans (le_add_of_nonneg_left bot_le)

theorem greatest {A : Adjacency n} {D : List (Arc n)} {root : Fin n} {h : Fin n → ℚ≥0}
    (legal : Feasible A D root h) (i : Fin n) : h i ≤ height A D root i := by
  rw [height,read_eq]
  apply (le_distance_iff _ _ _ _ _ (legal.2.1 i)).mpr
  intro p
  let H := realH h
  have step (e : Arc n) : H e.2 ≤ H e.1 + weights (costs A D) e := by
    rw [costs_eq]
    simpa only [H,realH,NNRat.cast_add] using
      (NNRat.cast_le (K := ℝ≥0)).mpr (transition legal e)
  have line := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => step (p.edgeAt j)
  rw [Finset.sum_add_distrib,← p.edgeWeight_eq_sum] at line
  have cancel := telescope p H
  have hz : H root = 0 := by simp [H,realH,legal.1]
  rw [hz,add_zero] at cancel
  rw [← cancel] at line
  exact le_of_add_le_add_left line

end DirectedFlowCutGap.DiscountHeightMaximum
