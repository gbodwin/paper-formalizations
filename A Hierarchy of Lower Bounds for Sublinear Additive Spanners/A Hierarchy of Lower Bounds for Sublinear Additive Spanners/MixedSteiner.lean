import EdgesIntro
import Quant211
import Odd2
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Filter
theorem mixedSteiner {k : ℕ} (hk : 0<k) {α : ℝ} (hα : α<exponent (k+1)) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ n : ℕ in atTop, ∀ ε β : ℝ,
      0<ε → ε*(k:ℝ)^2≤1/8 → 1/ε+2≤(n:ℝ)^η → β<threshold k ε/2 →
      ∀ m, (∀ G : Graph (Fin n), ∃ H : Steiner.Net n m,
        Steiner.Approximates G H (fun d => (1+ε)*d+β)) →
        (n:ℝ)^α ≤ (Steiner.budget n m:ℝ) := by
  obtain ⟨η,p,w⟩ := mixed hk hα
  refine ⟨η,p,?_⟩
  filter_upwards [w,eventually_ge_atTop (1:ℕ)] with n g hn
  intro ε β he u l b m h
  have j : (1:ℝ)≤k := by exact_mod_cast hk
  have t : 8≤1/(ε*k:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show (k:ℝ)≤(k:ℝ)^2 by nlinarith) he.le]
  have z : 2≤threshold k ε := by
    unfold threshold
    have a := le_self_pow₀ (by linarith : 1≤1/(ε*k:ℝ)) hk.ne'
    linarith
  apply Steiner.threshold hn _ h
  apply g ε (β+1) he (by linarith) l (by linarith)
  intro d;linarith

theorem bitPrice {n m : ℕ} (hn : 2≤n) (hm : m≤n^2) :
    Steiner.budget n m ≤ m*(13*(n.log2+1)) := by
  have h1 : n + m*2 ≤ n^4 := by
    have b : 4≤n^2 := by nlinarith
    rw [show (4:ℕ)=2+2 by rfl,pow_add]
    nlinarith
  have h2 : Steiner.scale m*n+1≤n^5 := by
    unfold Steiner.scale
    have j : 2*m+2 ≤ n^4 := by
      have b : 4≤n^2 := by nlinarith
      rw [show (4:ℕ)=2+2 by rfl,pow_add]
      nlinarith
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right n j]
  have h : Steiner.width n m ≤ n^13 := by
    rw [show (13:ℕ)=4*2+5 by rfl,pow_add,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) h2
  apply Nat.mul_le_mul_left
  have p : 0<Steiner.width n m := by unfold Steiner.width;positivity
  apply (Nat.log2_lt p.ne').mpr
  rw [mul_comm 13,pow_mul]
  exact h.trans_lt (Nat.pow_lt_pow_left Nat.lt_log2_self (by decide))

end Tower
end
