import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Lemma 3.6, arXiv:1804.09745v3. Rows and columns may both be empty.
A matrix is given by its row vectors. The dual sum is the row vector yA.
-/
noncomputable section
namespace UniqueShortestPaths
open Finset
variable {I E : Type*} [Fintype I] [Fintype E]

def StrictlyFeasible (A : I → E → ℝ) : Prop := ∃ w : E → ℝ, ∀ i, 0 < A i ⬝ᵥ w

def Certificate (A : I → E → ℝ) : Prop :=
  ∃ y : I → ℝ, y ≠ 0 ∧ (∀ i, 0 ≤ y i) ∧ ∑ i, y i • A i = 0

theorem gordan (A : I → E → ℝ) : StrictlyFeasible A ↔ ¬ Certificate A := by
  classical
  constructor
  · rintro ⟨w, hw⟩ ⟨y, hy, hn, he⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have hp : 0 < ∑ i, y i * (A i ⬝ᵥ w) :=
      sum_pos' (fun j _ => mul_nonneg (hn j) (hw j).le)
        ⟨i, mem_univ _, mul_pos (lt_of_le_of_ne (hn i) (Ne.symm hi)) (hw i)⟩
    have hz := congrArg (fun u : E → ℝ => u ⬝ᵥ w) he
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at hz
    exact hp.ne' hz
  · intro h
    have hout : (0 : E → ℝ) ∉ convexHull ℝ (Set.range A) := by
      intro hin
      rw [convexHull_range_eq_exists_affineCombination] at hin
      obtain ⟨s, y, hy, hs, he⟩ := hin
      rw [Finset.affineCombination_eq_linear_combination s A y hs] at he
      let z : I → ℝ := fun i => if i ∈ s then y i else 0
      have hz : ∑ i, z i = 1 := by simpa [z, ← sum_filter] using hs
      apply h
      refine ⟨z, fun e => ?_, fun i => ?_, ?_⟩
      · simp [e] at hz
      · unfold z
        split
        · exact hy i ‹_›
        · exact le_rfl
      · simp only [z, ite_smul, zero_smul, ← sum_filter, filter_mem_eq_inter, univ_inter]
        exact he
    obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ (Set.range A)) ((Set.finite_range A).isCompact_convexHull ℝ).isClosed hout
    rw [map_zero] at hu
    refine ⟨fun e => f (Pi.single e 1), fun i => ?_⟩
    have hi := hu.trans (hf (A i) (subset_convexHull ℝ _ (Set.mem_range_self i)))
    have expand : ∑ e, A i e • (Pi.single e 1 : E → ℝ) = A i := by
      ext e
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← expand, map_sum] at hi
    simpa only [map_smul, smul_eq_mul, dotProduct] using hi

end UniqueShortestPaths
