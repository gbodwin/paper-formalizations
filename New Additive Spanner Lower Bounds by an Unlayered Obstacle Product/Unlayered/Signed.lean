import Unlayered.Rigidity
import Mathlib.Algebra.BigOperators.Fin
namespace Unlayered.Base
open SimpleGraph Finset
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {x y : V → ℤ} {W : Set (ℤ × ℤ)}
  {s z t : V} {v : ℤ × ℤ} {k n : ℕ}

theorem sign_step (hg : Generated G x y W) (e : G.Adj s z) :
    ∃ (u : ℤ × ℤ) (d : ℝ), u ∈ W ∧ |d| = 1 ∧
    d*u.1 = (x z : ℝ)-x s ∧ d*u.2 = (y z : ℝ)-y s := by
  rcases hg e with h|h
  · exact ⟨_,1,h,by simp,by simp,by simp⟩
  · exact ⟨_,-1,h,by simp,by push_cast;ring,by push_cast;ring⟩

theorem signed_steps (hg : Generated G x y W) (p : G.Walk s t) :
    ∃ n ≤ p.length, ∃ (u : Fin n → ℤ × ℤ) (d : Fin n → ℝ), (∀ j, u j ∈ W) ∧
      (∀ j, |d j| = 1) ∧ ∑ j, d j*(u j).1 = (x t : ℝ)-x s ∧
      ∑ j, d j*(u j).2 = (y t : ℝ)-y s := by
  induction p with
  | nil => exact ⟨0,le_rfl,Fin.elim0,Fin.elim0,(fun j => Fin.elim0 j),(fun j => Fin.elim0 j),by simp,by simp⟩
  | cons e p ih =>
    obtain ⟨n,hn,u,d,hu,hd,hx,hy⟩ := ih
    obtain ⟨w,b,hw,hb,h₁,h₂⟩ := sign_step hg e
    refine ⟨n+1,Nat.succ_le_succ hn,Fin.cons w u,Fin.cons b d,?_,?_,?_,?_⟩
    · intro j;cases j using Fin.cases <;> simp [hw,hu]
    · intro j;cases j using Fin.cases <;> simp [hb,hd]
    · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hx,h₁];ring
    · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hy,h₂];ring

theorem forced (hW : Strong W) (hv : v ∈ W) (hpos : 0 < v.1)
    (u : Fin n → ℤ × ℤ) (d : Fin n → ℝ) (hu : ∀ j, u j ∈ W) (hd : ∀ j, |d j| = 1)
    (hk : 0 < k) (hn : n ≤ k)
    (hx : ∑ j, d j*(u j).1 = (k : ℝ)*v.1)
    (hy : ∑ j, d j*(u j).2 = (k : ℝ)*v.2) :
    ∀ j, u j = v ∧ d j = 1 := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hh (j) : d j ≠ 0 := fun he => by have := hd j;rw [he,abs_zero] at this;norm_num at this
  have hu' : ∀ j, u j = v := by
    have hs := hW v hv n u (fun j => d j / k) hu
    apply fun j => hs ?_ ?_ ?_ j (div_ne_zero (hh j) hp.ne')
    · simp only [abs_div,abs_of_pos hp,hd,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,← mul_div_assoc,mul_one]
      rw [div_le_iff₀ hp,one_mul];exact_mod_cast hn
    · simp only [div_mul_eq_mul_div];simp only [div_eq_mul_inv,← sum_mul,hx];field_simp
    · simp only [div_mul_eq_mul_div];simp only [div_eq_mul_inv,← sum_mul,hy];field_simp
  simp only [hu',← sum_mul] at hx
  have heq := mul_right_cancel₀ (show (v.1 : ℝ) ≠ 0 by exact_mod_cast hpos.ne') hx
  intro j
  refine ⟨hu' j,?_⟩
  have hl (i) : d i ≤ 1 := (le_abs_self _).trans_eq (hd i)
  by_contra h
  have hlt : ∑ i, d i < ∑ _ : Fin n, (1 : ℝ) := sum_lt_sum (fun i _ => hl i)
    ⟨j,mem_univ _,lt_of_le_of_ne (hl j) h⟩
  simp only [heq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hlt
  exact (Nat.cast_le.mpr hn).not_gt hlt
end
end Unlayered.Base
