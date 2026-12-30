import ModCounts
import Hierarchy.HopTheorem
set_option autoImplicit false
open Modular21 Periodic61 Finset
open scoped Classical
noncomputable section
namespace Radix
variable {l h m k t : ℕ}

open Hierarchy Hierarchy.Hop Filter

theorem scales {α : ℝ} (hα : α < exponent (k+1)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, 2 ≤ l → (l:ℝ)+2 ≤ (n:ℝ)^η →
      ∃ v p q, Ports.Counts l (k+1) v p q ∧ v ≤ n ∧ 2*(n:ℝ)^α < q := by
  obtain ⟨a,ha,ha'⟩ := exists_between hα
  obtain ⟨h,hh,he⟩ := scale_choice ha'
  have hc : 0 < Hierarchy.cost (3*h+6) k := by
    have e : 1 < 2^(k+1) := one_lt_pow₀ (by decide) (by omega)
    unfold Hierarchy.cost; exact Nat.mul_pos (by omega) (by omega)
  have he' : a*Hierarchy.cost (3*h+6) k < demand (3*h) k := by
    rw [show Hierarchy.cost (3*h+6) k = 3*Hierarchy.cost h k by unfold Hierarchy.cost; ring,
      show demand (3*h) k = 3*demand h k by unfold demand; ring]
    push_cast; linarith
  obtain ⟨η,hη,hround⟩ := round_scale hc (by unfold demand; positivity)
    (show 0 < need (3*h) k by unfold need; omega) he'
  refine ⟨η,hη,?_⟩
  filter_upwards [hround,eventually_ge_atTop (1:ℕ),
    (power_growth (sub_pos.mpr ha)).eventually (eventually_gt_atTop 2)] with n hn hn' hs
  intro r hr hu
  obtain ⟨m,hv,hq,hl⟩ := hn
  have hm := hl (r+2) (by push_cast;exact hu)
  obtain ⟨v,q,c,b,f⟩ := Radix.family hr hm
  refine ⟨v,_,q,c,b.trans hv,?_⟩
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn'
  calc
    _ < (n:ℝ)^(a-α)*(n:ℝ)^α := mul_lt_mul_of_pos_right hs (by positivity)
    _ = (n:ℝ)^a := by rw [← Real.rpow_add hn0,sub_add_cancel]
    _ ≤ _ := hq.trans (by exact_mod_cast f)

theorem strictGap {ε : ℝ} (hl : 2 ≤ l) (he : 0 < ε)
    (a : (l:ℝ) ≤ 1/((2*(k:ℝ)+1)*((2:ℝ)^k*ε))) :
    ε*(Ports.distance l (k+1):ℝ) < 2*((l+1)^k:ℕ) := by
  have e := (le_div_iff₀ (by positivity)).mp a
  have s : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have b : (0:ℝ)<l := by linarith
  have w : ((2*l-1:ℕ):ℝ) ≤ 2*(l:ℝ) := by exact_mod_cast Nat.sub_le (2*l) 1
  unfold Ports.distance
  rw [Nat.add_sub_cancel,show 2*(k+1)-1=2*k+1 by omega,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  calc
    _ ≤ ε*((2*(k:ℝ)+1)*l*(2*(l:ℝ))^k) := by gcongr
    _ = ((l:ℝ)*((2*(k:ℝ)+1)*(2^k*ε)))*(l:ℝ)^k := by rw [mul_pow];ring
    _ ≤ (l:ℝ)^k := mul_le_of_le_one_left (by positivity) e
    _ ≤ ((l:ℝ)+1)^k := by gcongr;linarith
    _ < _ := by push_cast;linarith [show 0<((l:ℝ)+1)^k by positivity]
end Radix
end
