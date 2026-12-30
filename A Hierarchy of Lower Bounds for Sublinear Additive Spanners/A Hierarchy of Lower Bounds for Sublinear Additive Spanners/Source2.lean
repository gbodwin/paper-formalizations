import Limit2
import Hierarchy.Paper
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

open Filter Real
theorem scaled {k : ℕ} {α : ℝ} (hα : α < exponent (k+1)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, 2 ≤ l → (l:ℝ)+2 ≤ (n:ℝ)^η →
      ∀ f : ℕ → ℝ, f (length (2*l-1) k) < ((length (2*l-1) k + 2*(2*l-1)^k : ℕ) : ℝ) →
      Hard n f ((n:ℝ)^α) := by
  obtain ⟨η,hη,h⟩ := original hα
  refine ⟨η/2,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n e p
  intro l a u
  apply e _ a
  have m : 0<(n:ℝ) := by exact_mod_cast p
  rw [show η=η/2+η/2 by ring,rpow_add m]
  nlinarith [show (2:ℝ) ≤ l by exact_mod_cast a]

theorem sublinear {k : ℕ} (hk : 0 < k) {α c : ℝ} (hα : α < exponent (k+1))
    (hc : c < 2 / (k : ℝ)^power (k+1)) (A p : ℝ) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ,
      (∀ d : ℕ, D ≤ d → f d ≤ d + c * (d : ℝ)^power (k+1) + A * (log (n : ℝ))^p) →
      Hard n f ((n : ℝ)^α) := by
  obtain ⟨η,hη,hbase⟩ := scaled hα
  obtain ⟨δ,hδ,hslack⟩ := slack hk hc
  obtain ⟨R,hR⟩ := eventually_atTop.mp hslack
  filter_upwards [hbase, layer_choice hη (max (max R D) 2), log_error hη hδ A p] with n hn hl he
  obtain ⟨l,hr,_,hu,hb⟩ := hl
  let r := 2*l-1
  have lr : l ≤ r := by unfold r;omega
  have le : (l:ℝ) ≤ r := by exact_mod_cast lr
  have ht := Nat.le_self_pow hk.ne' r
  have hd : D ≤ length r k := by
    unfold length
    exact (show D ≤ r^k by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hpow : (r : ℝ) ≤ (r : ℝ)^k := by exact_mod_cast ht
  have herr : A * (log (n : ℝ))^p ≤ δ * (r : ℝ)^k := by
    apply he.trans
    have := mul_le_mul_of_nonneg_left (show (n : ℝ)^η ≤ 4*(r : ℝ)^k by linarith) hδ.le
    linarith
  intro f h
  apply hn l (by omega) hu f
  change f (length r k) < ((length r k+2*r^k : ℕ):ℝ)
  have ht' := hR r (by omega)
  have hf := h (length r k) hd
  push_cast
  linarith
end Tower
end
