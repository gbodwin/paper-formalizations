import Band
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace GraphRegularity.Cube
variable {k : ℕ} {t : ℝ}

theorem quad_second (u : Vec (Idx k)) :
    ∑ x, test u x ^ 2 ≤ 18*N k * ‖u‖^2 := by
  have hn := npos k
  have eq : size univ u = ‖u‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
    rfl
  have h := quad_fourth univ u
  rw [Fourth,eq] at h
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : V k => (1:ℝ)) (fun x => test u x ^ 2)
  simp only [one_pow,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one,
    ← pow_mul,show 2*2 = 4 by rfl] at cs
  apply le_of_sq_le_sq _ (by positivity)
  refine cs.trans ?_
  simp only [test,Fintype.sum_prod_type]
  exact (mul_le_mul_of_nonneg_left h hn.le).trans_eq (by ring)

variable {B : Mat (V k)}
abbrev RowBasis (B : Mat (V k)) :=
  OrthonormalBasis (Fin (Module.finrank ℝ (space B))) ℝ (space B)

def projRow (B : Mat (V k)) (x : V k) : space B :=
  (space B).orthogonalProjectionOnto (feat x)

theorem row_sum (b : RowBasis B) (x : V k) (z : space B) :
    ∑ j, test (b j : Vec (Idx k)) x * ⟪b j,z⟫ = test (z : Vec (Idx k)) x := by
  have h := b.sum_inner_mul_inner (projRow B x) z
  simp_rw [projRow,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at h
  have ht (u : Vec (Idx k)) : ⟪feat x,u⟫ = test u x := by
    simp [PiLp.inner_apply,feat,test]
  simp_rw [ht] at h
  exact h

theorem proj_test (x : V k) (z : space B) : ⟪z,projRow B x⟫ = test (z : Vec (Idx k)) x := by
  rw [real_inner_comm,projRow,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  simp [PiLp.inner_apply,feat,test]

theorem proj_norm (b : RowBasis B) (x : V k) :
    ‖projRow B x‖^2 = ∑ j, test (b j : Vec (Idx k)) x ^ 2 := by
  have h := row_sum b x (projRow B x)
  simp_rw [proj_test,← sq] at h
  rw [← real_inner_self_eq_norm_sq,proj_test,h]

theorem proj_second (b : RowBasis B) :
    ∑ p : V k × V k, test (projRow B p.1 : Vec (Idx k)) p.2 ^ 2 ≤
      324*N k^2 * Module.finrank ℝ (space B) := by
  have hn := npos k
  have hp : ∑ x, ‖projRow B x‖^2 ≤ 18*N k * Module.finrank ℝ (space B) := by
    simp_rw [proj_norm b]
    rw [sum_comm]
    have h (j) : ∑ x, test (b j : Vec (Idx k)) x ^ 2 ≤ 18*N k := by
      have e : ‖(b j : Vec (Idx k))‖ = 1 := b.orthonormal.1 j
      simpa only [e,one_pow,mul_one] using quad_second (b j : Vec (Idx k))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using
      sum_le_sum (s := univ) (fun j _ => h j)
  rw [Fintype.sum_prod_type]
  apply le_trans (sum_le_sum (s := univ) (fun x _ => quad_second (projRow B x : Vec (Idx k))))
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 18*N k)).trans_eq (by ring)

end GraphRegularity.Cube
