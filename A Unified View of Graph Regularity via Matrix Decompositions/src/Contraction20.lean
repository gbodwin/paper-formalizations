import GraphRegularity.Spectrum
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Envelope
variable {V : Type} [Fintype V] {A H : Mat V} {d : V → ℝ} {t : ℝ}

theorem quadratic (ha : ∀ p, 0 ≤ A p) (hs : ∀ p, A p.swap = A p)
    (hd : ∀ i, 0 < d i) (hle : ∀ i, degree A i ≤ t * d i)
    (z y : Vec V) :
    2 * ∑ j, ⟪col (input A d) j,z⟫ * y j ≤ t * ‖z‖ ^ 2 + t * ‖y‖ ^ 2 := by
  let g (u : Vec V) (i : V) := u i / Real.sqrt (d i)
  have bound (u : Vec V) :
      ∑ i, ∑ j, A (i,j) * (g u i)^2 ≤ t * ‖u‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right (hle i) (sq_nonneg (g u i))).trans_eq
    rw [show g u i = _ from rfl,div_pow,Real.sq_sqrt (hd i).le]
    have := hd i
    field_simp
  refine le_trans ?_ (add_le_add (bound z) (bound y))
  rw [sum_comm (f := fun i j => A (i,j) * (g z i)^2),← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro j _
  rw [PiLp.inner_apply,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Real.inner_apply]
  change 2 * ((A (i,j) / root d (i,j)) * z i * y j) ≤ _
  rw [show A (j,i) = A (i,j) from hs (i,j)]
  have e : (A (i,j) / root d (i,j)) * z i * y j = A (i,j) * g z i * g y j := by
    simp only [root,Real.sqrt_mul (hd i).le,g,div_eq_mul_inv,mul_inv]
    ring
  rw [e]
  linarith only [mul_nonneg (ha (i,j)) (sq_nonneg (g z i - g y j))]

theorem contraction (ha : ∀ p, 0 ≤ A p) (hs : ∀ p, A p.swap = A p)
    (hd : ∀ i, 0 < d i) (ht : 0 < t) (hle : ∀ i, degree A i ≤ t * d i)
    (z : Vec V) :
    ∑ j, ⟪col (input A d) j,z⟫ ^ 2 ≤ t ^ 2 * ‖z‖ ^ 2 := by
  let y : Vec V := WithLp.toLp 2 fun j => ⟪col (input A d) j,z⟫ / t
  have h := quadratic ha hs hd hle z y
  rw [EuclideanSpace.real_norm_sq_eq y] at h
  change 2 * ∑ j, ⟪col (input A d) j,z⟫ * (⟪col (input A d) j,z⟫ / t) ≤
    _ + t * ∑ j, (⟪col (input A d) j,z⟫ / t)^2 at h
  simp_rw [← mul_div_assoc,← sq,div_pow,← sum_div] at h
  field_simp at h
  linarith only [h]

theorem rank_control (ha : ∀ p, 0 ≤ A p) (hs : ∀ p, A p.swap = A p)
    (hd : ∀ i, 0 < d i) (ht : 0 < t) (hle : ∀ i, degree A i ≤ t * d i)
    (W : Submodule ℝ (Vec V)) :
    ∑ j, ‖W.orthogonalProjectionOnto (col (input A d) j)‖^2 ≤ Module.finrank ℝ W * t^2 := by
  let b := stdOrthonormalBasis ℝ W
  have e (j : V) : ‖W.orthogonalProjectionOnto (col (input A d) j)‖^2 =
      ∑ k, ⟪col (input A d) j,(b k : Vec V)⟫ ^ 2 := by
    rw [← b.sum_sq_inner_left]
    simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  simp_rw [e]
  rw [sum_comm]
  apply le_trans (sum_le_sum fun k _ => contraction ha hs hd ht hle (b k : Vec V))
  simp_rw [Submodule.norm_coe,b.orthonormal.1]
  simp

theorem mixed (ha : ∀ p, 0 ≤ A p) (hs : ∀ p, A p.swap = A p)
    (hd : ∀ i, 0 < d i) (ht : 0 < t) (hle : ∀ i, degree A i ≤ t * d i)
    (r : ℕ) (H : Mat V) :
    ‖approx (input (A+H) d) (atom d) r‖^2 ≤ 2 * (r * t^2 + ‖input H d‖^2) := by
  obtain ⟨W,hr,h⟩ := col_bound (A+H) hd r
  have aux (x y : Vec V) : ‖W.orthogonalProjectionOnto (x+y)‖^2 ≤
      2 * (‖W.orthogonalProjectionOnto x‖^2 + ‖y‖^2) := by
    rw [map_add]
    apply (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
      (add_le_add le_rfl (W.norm_orthogonalProjectionOnto_apply_le y))) 2).trans
    linarith only [sq_nonneg (‖W.orthogonalProjectionOnto x‖ - ‖y‖)]
  have split (j) : col (input (A+H) d) j = col (input A d) j + col (input H d) j := by
    ext i
    simp [col,input,add_div]
  simp_rw [split] at h
  apply (h.trans (sum_le_sum fun j _ => aux (col (input A d) j) (col (input H d) j))).trans
  rw [← mul_sum,sum_add_distrib,col_norm]
  exact mul_le_mul_of_nonneg_left (add_le_add
    ((rank_control ha hs hd ht hle W).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (sq_nonneg _))) le_rfl) (by norm_num)

end GraphRegularity.Envelope
