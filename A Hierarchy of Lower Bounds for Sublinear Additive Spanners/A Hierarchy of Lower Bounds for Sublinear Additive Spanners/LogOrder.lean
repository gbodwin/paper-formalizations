import LogChoice
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Real
variable {k m n : ℕ}
def buffer (k : ℕ) : ℝ := 2^(k+1)+(k:ℝ)+6

theorem budgets (h k : ℕ) :
    (h:ℝ)+9 ≤ Hierarchy.cost (h+6) k ∧
    (Hierarchy.cost (h+6) k:ℝ)≤buffer k*(h+9) ∧ (capacity h k:ℝ)≤buffer k*(h+9) := by
  have p : 1 < (2:ℕ)^(k+1) := one_lt_pow₀ (by decide) (by omega)
  have b : 2≤(2:ℝ)^(k+1) := by exact_mod_cast p
  unfold Hierarchy.cost capacity Radix.need buffer
  rw [Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  refine ⟨by nlinarith,by nlinarith,?_⟩
  rw [pow_succ]
  nlinarith

theorem balanceLog {x y s : ℝ} (hy : 1≤y) (sq : s^2=x*y)
    (large : 30*buffer k*y≤s) :
    ∃ h m : ℕ, 0<m ∧ (capacity h k:ℝ)*y≤log m ∧
    (Hierarchy.cost (h+6) k:ℝ)*log m≤x ∧
    exponent (k+1)*x-(27*buffer k^2+1)*s≤(demand h k:ℝ)*log m := by
  have b : 1≤buffer k := by
    unfold buffer
    have g : 0≤(2:ℝ)^(k+1) := by positivity
    linarith [(Nat.cast_nonneg (α:=ℝ) k)]
  obtain ⟨h,u,v,_⟩ := chooseHeight hy b sq large
  obtain ⟨lo,hi,f⟩ := budgets h k
  obtain ⟨m,p,j,w,a,z⟩ := logWindow hy b (by nlinarith : 3≤s) sq u v lo hi
  refine ⟨h,m,p,(mul_le_mul_of_nonneg_right f (by positivity)).trans j,w,?_⟩
  have g : 1 < (2:ℝ)^(k+1) := one_lt_pow₀ (by norm_num) (by omega)
  have q : 0<exponent (k+1) := by unfold exponent;have := sub_pos.mpr g;positivity
  have e : exponent (k+1)*(Hierarchy.cost (h+6) k:ℝ)=2^(k+1)*((h:ℝ)+9) := by
    rw [Hierarchy.cost,Nat.cast_mul,Nat.cast_sub (by exact_mod_cast g.le)]
    unfold exponent
    push_cast;have := sub_pos.mpr g;field_simp;ring
  have a' := mul_le_mul_of_nonneg_left a q.le
  rw [← mul_assoc,e] at a'
  have o : (2:ℝ)^(k+1)≤buffer k := by unfold buffer;linarith [(Nat.cast_nonneg (α:=ℝ) k)]
  have w1 := (mul_le_mul_of_nonneg_right o (log_nonneg (by exact_mod_cast p : 1≤(m:ℝ)))).trans
    (mul_le_mul_of_nonneg_left z (by positivity))
  have w2 := (mul_le_mul_of_nonneg_right o (by positivity : (0:ℝ)≤h+9)).trans
    ((le_mul_of_one_le_right (by positivity) hy).trans u)
  unfold demand
  push_cast
  linarith

end Tower
end
