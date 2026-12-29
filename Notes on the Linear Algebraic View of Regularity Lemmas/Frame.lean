import Spectral

noncomputable section
namespace Sharp
open Notes Spectral Finset Module
open scoped Classical InnerProductSpace
abbrev E (W : Type*) := EuclideanSpace ℝ W

variable {V W : Type*} [Fintype V] [Fintype W]

theorem rank_eq (Q : Mat V W) :
    Q.rank = finrank ℝ (LinearMap.range Q.toEuclideanLin) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.rank_eq_finrank_range_toLin Q _ _

theorem orthodim (Q : Mat V W) :
    finrank ℝ (LinearMap.ker Q.toEuclideanLin)ᗮ = Q.rank := by
  rw [rank_eq]
  have h := Q.toEuclideanLin.finrank_range_add_finrank_ker
  have u := (LinearMap.ker Q.toEuclideanLin).finrank_add_finrank_orthogonal
  omega

abbrev frame (K : Submodule ℝ (E W)) (i : Fin (finrank ℝ K)) : E W :=
  (stdOrthonormalBasis ℝ K i : E W)

theorem frame_on (K : Submodule ℝ (E W)) : Orthonormal ℝ (frame K) := by
  rw [orthonormal_iff_ite]
  intro i j
  exact (stdOrthonormalBasis ℝ K).inner_eq_ite i j

theorem frame_expansion (K : Submodule ℝ (E W)) {x : E W} (hx : x ∈ K) :
    ∑ i, ⟪frame K i,x⟫_ℝ • frame K i = x := by
  let b := stdOrthonormalBasis ℝ K
  have h := congrArg K.subtype (b.sum_repr ⟨x,hx⟩)
  simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply] at h
  exact h

theorem decompose (Q : Mat V W) (K : Submodule ℝ (E W))
    (hk : (LinearMap.ker Q.toEuclideanLin)ᗮ ≤ K) :
    Q = ∑ i, tens (Q.toEuclideanLin (frame K i)) (frame K i) := by
  let T := Q.toEuclideanLin
  apply Matrix.toEuclideanLin.injective
  ext1 v
  apply ext_inner_left ℝ
  intro u
  rw [← dot_tens, ← dot_tens, (frob V W).comm (tens u v) (∑ _, _), sum_rect]
  rw [dot_tens, ← LinearMap.adjoint_inner_left]
  have hu : T.adjoint u ∈ K := by
    apply hk
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [LinearMap.adjoint_inner_right,show T y = 0 from hy,inner_zero_left]
  have h := congrArg (fun z : E W => ⟪z,v⟫_ℝ) (frame_expansion K hu).symm
  simp only [sum_inner,real_inner_smul_left,LinearMap.adjoint_inner_right] at h
  simpa only [pair] using h

theorem restricted_dot (Q R : Mat V W) (K : Submodule ℝ (E W))
    (hk : (LinearMap.ker Q.toEuclideanLin)ᗮ ≤ K) :
    (frob V W).dot Q R = ∑ i, ⟪Q.toEuclideanLin (frame K i),R.toEuclideanLin (frame K i)⟫_ℝ := by
  conv_lhs => rw [decompose Q K hk, sum_rect]
  exact sum_congr rfl fun _ _ => dot_tens _ _ _

theorem test_upper (Q A : Mat V W) (hc : (frob V W).dot A Q = (frob V W).dot Q Q)
    (K : Submodule ℝ (E W)) (hk : (LinearMap.ker Q.toEuclideanLin)ᗮ ≤ K) :
    (frob V W).dot Q Q ≤ ∑ i, ‖A.toEuclideanLin (frame K i)‖^2 := by
  have hp (u v : E V) : 2 * ⟪u,v⟫_ℝ - ⟪u,u⟫_ℝ ≤ ‖v‖^2 := by
    rw [real_inner_self_eq_norm_sq]
    nlinarith [norm_sub_sq_real u v, sq_nonneg ‖u-v‖]
  rw [(frob V W).comm A Q,restricted_dot Q A K hk,restricted_dot Q Q K hk] at hc
  rw [restricted_dot Q Q K hk]
  have hs := sum_le_sum (s := univ) (fun i _ => hp (Q.toEuclideanLin (frame K i)) (A.toEuclideanLin (frame K i)))
  rw [sum_sub_distrib,← mul_sum,hc] at hs
  linarith
end Sharp
