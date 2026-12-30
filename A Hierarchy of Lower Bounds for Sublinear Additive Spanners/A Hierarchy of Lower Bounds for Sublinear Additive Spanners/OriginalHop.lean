import ModLimit
set_option autoImplicit false
open Modular21 Periodic61 Finset
open scoped Classical
noncomputable section
namespace Radix
variable {l h m k t : ℕ}

open Hierarchy Hierarchy.Hop Filter

/-- Original recursive product, k+1 in the notation of the paper.
The constant in the lower bound includes the full conversion loss. -/
theorem theorem46 {α : ℝ} (hα : α < exponent (k+1)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      (2*(k:ℝ)+1)*((2:ℝ)^k*ε) ≤ 1/2 → 1/ε+2 ≤ (n:ℝ)^η →
      ∃ G : Weighted (Fin n), ∀ H β, ((Finset.card H):ℝ) ≤ (n:ℝ)^α →
        G.Hopset H β ε → (1/(4*(2*(k:ℝ)+1)*((2:ℝ)^k*ε)))^(k+1) <
          ((2*(k+1)+1:ℕ):ℝ)*β := by
  obtain ⟨η,hη,ev⟩ := scales hα
  refine ⟨η,hη,?_⟩
  filter_upwards [ev] with n hn
  intro ε he small hu
  let z := (2:ℝ)^k*ε
  let a := 1/((2*(k:ℝ)+1)*z)
  have hz : 0<z := by unfold z;positivity
  have h : 2≤a := (le_div_iff₀ (by positivity)).mpr (by unfold z;linarith)
  let r := ⌊a⌋₊
  have hl : (r:ℝ) ≤ a := Nat.floor_le (by linarith)
  have hr : 2≤r := Nat.le_floor (by push_cast;exact h)
  have z1 : ε ≤ z := le_mul_of_one_le_left he.le (one_le_pow₀ (by norm_num))
  have le : a ≤ 1/ε := one_div_le_one_div_of_le he
    (z1.trans (le_mul_of_one_le_left hz.le (by simp)))
  obtain ⟨v,p,q,c,g,b⟩ := hn r hr (by linarith)
  obtain ⟨G,w⟩ := Ports.padded hr c g
  refine ⟨G,?_⟩
  intro H β j t
  have few : 2*H.card<q := by
    exact_mod_cast (show 2*(H.card:ℝ)<q by linarith)
  have many : (r-1)^(k+1) < (2*(k+1)+1)*β := by
    by_contra! d
    have x := w H β ε few t d
    rw [Nat.add_sub_cancel] at x
    exact (strictGap hr he hl).not_ge x
  have u : a < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have p : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have y : 1/(4*(2*(k:ℝ)+1)*z) ≤ ((r-1:ℕ):ℝ) := by
    rw [show 1/(4*(2*(k:ℝ)+1)*z)=a/4 by unfold a;field_simp,
      Nat.cast_sub (show 1≤r by omega),Nat.cast_one]
    linarith
  exact (pow_le_pow_left₀ (by positivity) y _).trans_lt (by exact_mod_cast many)
end Radix
end
