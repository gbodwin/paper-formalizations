import Order2
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

open Fintype Radix
variable {m k : ℕ}

open Filter
theorem original {α : ℝ} (hα : α < exponent (k+1)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, 2 ≤ l → 4*(l:ℝ)+4 ≤ (n:ℝ)^η →
      ∀ f : ℕ → ℝ, f (length (2*l-1) k) < ((length (2*l-1) k + 2*(2*l-1)^k : ℕ) : ℝ) →
      Hard n f ((n:ℝ)^α) := by
  obtain ⟨h,hh,he⟩ := scale_choice hα
  have hc : 0 < Hierarchy.cost (3*h+6) k := by
    have e : 1 < 2^(k+1) := one_lt_pow₀ (by decide) (by omega)
    unfold Hierarchy.cost; exact Nat.mul_pos (by omega) (by omega)
  have he' : α*Hierarchy.cost (3*h+6) k < demand (3*h) k := by
    rw [show Hierarchy.cost (3*h+6) k = 3*Hierarchy.cost h k by unfold Hierarchy.cost; ring,
      show demand (3*h) k = 3*demand h k by unfold demand; ring]
    push_cast; linarith
  obtain ⟨η,hη,hround⟩ := round_scale hc (by unfold demand; positivity)
    (show 0 < capacity (3*h) k by unfold capacity;omega) he'
  refine ⟨η,hη,?_⟩
  filter_upwards [hround] with n hn
  intro l hl hu f hf
  obtain ⟨m,hv,hq,hg⟩ := hn
  have hm := hg (4*l+4) (by push_cast;exact hu)
  obtain ⟨X,V,cx,cv,q,s,j,b,u⟩ := uniqueFamily hl hm
  obtain ⟨a,_,_,B,_,rfl,split,_⟩ := s
  have mp : 0<m := lt_of_lt_of_le (by positivity) hm
  have : Nonempty V := card_pos_iff.mp (lt_of_lt_of_le
    (by rw [j];positivity) (card_le_of_injective _ a.injective))
  have e : dist l 1 k=length (2*l-1) k := by
    unfold dist length
    rw [Nat.sub_add_cancel (by omega)];ring
  exact lower B split (b.trans hv) (hq.trans (by exact_mod_cast u)) (by rw [e];exact hf)
end Tower
end
