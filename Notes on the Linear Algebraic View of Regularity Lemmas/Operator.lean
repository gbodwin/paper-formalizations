import OptimalRank
noncomputable section
namespace Sharp
open Notes Spectral Finset Module
open scoped Classical InnerProductSpace
variable {V W : Type*} [Fintype V] [Fintype W]

theorem op (A : Mat V W) : topRank 1 A = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  let T := A.toEuclideanLin
  let C := T.toContinuousLinearMap
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace
  have hn : 0 ≤ topRank 1 A := Geometry.restricted_nn _ _ _ _
  apply le_antisymm
  · rw [spectral_one]
    by_cases h : 0 < Fintype.card W
    · let j : Fin (Fintype.card W) := ⟨0,h⟩
      have he : ‖T (b j)‖^2 = T.singularValues j.val ^ 2 := by
        rw [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_right]
        change inner ℝ (b j) ((T.adjoint.comp T) (b j)) = _
        rw [T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis finrank_euclideanSpace j,
          T.sq_singularValues_fin finrank_euclideanSpace j,real_inner_smul_right,b.inner_eq_ite]
        simp
      have hu := C.le_opNorm (b j)
      rw [b.orthonormal.norm_eq_one,mul_one] at hu
      refine le_trans ?_ hu
      exact (sq_le_sq₀ (T.singularValues_nonneg j.val) (norm_nonneg (C (b j)))).mp he.ge
    have hd : finrank ℝ (E W) ≤ 0 := finrank_euclideanSpace.trans_le (le_of_not_gt h)
    rw [A.toEuclideanLin.singularValues_of_finrank_le hd]
    exact norm_nonneg _
  apply C.opNorm_le_bound hn
  intro x
  change ‖A.toEuclideanLin x‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hn (norm_nonneg _))).mp
  rw [mass,mul_pow,spectral_one,mul_comm (A.toEuclideanLin.singularValues 0 ^ 2)]
  have hx : ∑ j, ⟪b j,x⟫_ℝ ^ 2 = ‖x‖^2 := by
    simpa only [real_inner_comm x,← pow_two,real_inner_self_eq_norm_sq] using b.sum_inner_mul_inner x x
  rw [← hx,sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (decreasing A (Nat.zero_le j.val)) (sq_nonneg _)
end Sharp
