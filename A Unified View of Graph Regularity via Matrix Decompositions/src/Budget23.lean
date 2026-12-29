import Recut23
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {I U V : Type} [Fintype I] [Fintype U] [Fintype V]
variable {u : U → ℝ} {v : V → ℝ} {r : ℕ}

theorem base_size (hi : Fintype.card I ≤ r) : Fintype.card (I × Bool) ≤ 2*r := by
  rw [Fintype.card_prod,Fintype.card_bool,mul_comm]
  omega

theorem top_size (A : I → Box U V) (h : Laminar (crowds A))
    (hi : Fintype.card I ≤ r) : Fintype.card (↥(crowds A) × Bool) ≤ 2*r := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,mul_comm]
  have := few A h
  omega

theorem base_energy (hu : Prob u) (hv : Prob v) (A : I → Box U V)
    (h : Laminar (crowds A)) (he : energy u v (value A) ≤ 1) :
    energy u v (value (base A h)) ≤ 1 := by
  refine le_trans ?_ he
  unfold energy
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hu.1 x)
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (hv.1 y)
  rw [base_value]
  split
  · exact le_rfl
  · simpa using sq_nonneg (value A (x,y))

theorem top_abs (A : I → Box U V) (h : Laminar (crowds A)) (p : U × V) :
    (∑ k, |(top A h k).atP p|) ≤ |value A p| := by
  rw [top_value A h p (fun z => |z|) abs_zero]
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem top_energy (hu : Prob u) (hv : Prob v) (A : I → Box U V)
    (hi : Fintype.card I ≤ r) (h : Laminar (crowds A))
    (he : energy u v (value A) ≤ 1) :
    Bound u v (value (top A h)) (2*r) := by
  refine ⟨↥(crowds A) × Bool,inferInstance,top A h,?_,rfl,?_⟩
  · exact_mod_cast top_size A h hi
  intro k
  have hb (p : U × V) : |(top A h k).atP p| ≤ (value A p ^ 2+1)/2 := by
    have hk := single_le_sum (f := fun j => |(top A h j).atP p|)
      (fun _ _ => abs_nonneg _) (mem_univ k)
    apply (hk.trans (top_abs A h p)).trans
    nlinarith [sq_nonneg (|value A p|-1),sq_abs (value A p)]
  calc
    _ ≤ ∑ x, ∑ y, u x*v y * ((value A (x,y)^2+1)/2) := sum_le_sum fun x _ =>
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hb _) (mul_nonneg (hu.1 x) (hv.1 y))
    _ = (energy u v (value A)+1)/2 := by
      simp only [← mul_div_assoc,← sum_div,mul_add,mul_one,sum_add_distrib]
      simp only [energy]
      simp only [mul_assoc,← mul_sum,hv.2,mul_one,hu.2]
    _ ≤ 1 := by linarith

theorem top_cap (hu : Prob u) (hv : Prob v) (A : I → Box U V)
    (hi : Fintype.card I ≤ r) (h : Laminar (crowds A))
    {M : ℝ} (hm : ∀ p, |value A p| ≤ M) :
    Bound u v (value (top A h)) (2*r+M) := by
  apply (split_terms hu hv _).mono
  apply add_le_add
  · exact_mod_cast top_size A h hi
  rw [sum_vol]
  calc
    _ ≤ ∑ x, ∑ y, u x*v y*M := sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left ((top_abs A h _).trans (hm _)) (mul_nonneg (hu.1 x) (hv.1 y))
    _ = _ := by simp only [← sum_mul,← mul_sum,hv.2,hu.2,mul_one,one_mul]

theorem base_cap (hu : Prob u) (hv : Prob v) (hr : 0 < r)
    (A : I → Box U V) (hi : Fintype.card I ≤ r) (h : Laminar (crowds A))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ p, quiet A p → |value A p| ≤ C*√r) :
    Bound u v (value (base A h)) ((2+18*(C+1))*↑(2*r:ℕ)) := by
  apply bounded hu hv (by omega) _ (base_size hi) (base_depth A h) hc
  intro p
  rw [base_value]
  split
  next e =>
    apply (hb p e).trans
    apply mul_le_mul_of_nonneg_left _ hc
    exact sqrt_le_sqrt (by exact_mod_cast (show r ≤ 2*r by omega))
  next => rw [abs_zero]; positivity
end Wrap
