import Hierarchy.HighEmulator
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
open scoped Classical
noncomputable section
namespace Hierarchy.Upper.Emulator
variable {K γ d : ℕ}

/-- A monotone integer envelope, without a jump down at the switch. -/
def cap (K γ d : ℕ) : ℝ :=
  max (24*(γ:ℝ)*4^K) (38*K*γ*(d:ℝ)^(1-1/(K:ℝ)))

def integer (K γ d : ℕ) : ℕ := ⌊(d:ℝ) + cap K γ d⌋₊

theorem slope (hk : 2 ≤ K) : (1:ℝ)/2 ≤ 1-1/(K:ℝ) := by
  have h : (2:ℝ) ≤ K := by exact_mod_cast hk
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h]

theorem ordered (γ : ℕ) (hk : 2 ≤ K) : Monotone (integer K γ) := by
  intro i j h
  have le : (i:ℝ) ≤ j := by exact_mod_cast h
  apply Nat.floor_mono
  apply add_le_add le
  apply max_le_max le_rfl
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) le
    (by linarith [slope hk])) (by positivity)

theorem bound (K γ d : ℕ) : (integer K γ d:ℝ) ≤ d + cap K γ d := by
  unfold integer
  exact Nat.floor_le (add_nonneg (by positivity)
    (le_max_of_le_left (by positivity : (0:ℝ) ≤ 24*γ*4^K)))

theorem tail (γ : ℕ) (hk : 2 ≤ K) (hd : 16^K ≤ d) :
    (integer K γ d:ℝ) ≤ d + 38*K*γ*(d:ℝ)^(1-1/(K:ℝ)) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (Nat.one_le_pow K 16 (by decide)).trans hd
  have hh : (4:ℝ)^K ≤ (d:ℝ)^(1-1/(K:ℝ)) := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hd' (slope hk))
    have h : ((4:ℝ)^K)^2 ≤ d := by rw [← pow_mul, mul_comm, pow_mul]; norm_num; exact_mod_cast hd
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr h
  apply (bound K γ d).trans
  apply add_le_add le_rfl
  refine max_le ?_ le_rfl
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (show (24:ℝ) ≤ 38*K by linarith [show (2:ℝ) ≤ K by exact_mod_cast hk])
    (by positivity)) hh (by positivity) (by positivity)

theorem integer_emulator {V : Type} [Fintype V] (G : SimpleGraph V)
    (hg : 0 < γ) (hn : 0 < Fintype.card V) (h : ↑(2*γ+1 : ℕ) ≤ G.egirth) (hk : 2 ≤ K) :
    Monotone (integer K γ) ∧ ∃ D : Edges V, (D.card:ℝ) ≤
      (2*(K:ℝ)+6*γ+11)*(Fintype.card V:ℝ)^((1:ℝ)+1/den γ K) ∧
      Guarantee G D (fun d => integer K γ d) := by
  obtain ⟨D,c,a,b⟩ := theorem_5_15_general G hg hn h hk
  refine ⟨ordered γ hk,D,c,a,?_⟩
  intro x y p
  obtain ⟨n,w,u⟩ := b x y p
  refine ⟨n,w,Nat.cast_le.mpr (Nat.le_floor (u.trans ?_))⟩
  unfold envelope cap
  apply add_le_add le_rfl
  split
  · exact le_max_left _ _
  · exact le_max_right _ _
end Hierarchy.Upper.Emulator
end
