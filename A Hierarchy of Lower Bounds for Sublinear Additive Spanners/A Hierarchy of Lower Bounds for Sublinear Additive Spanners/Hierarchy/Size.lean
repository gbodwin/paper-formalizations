import Hierarchy.Schedule
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {E D : Edges V}
variable {A B : Set V} {x y z : V} {n γ i : ℕ}

open Fintype
variable {K R : ℕ}

def hPower (K : ℕ) := (numerator K : ℝ) / denominator K
def sizeTerm (n K R : ℕ) := (n:ℝ)^exponent (K+1) * ((R:ℝ)+4)^hPower K

theorem den_pos (K : ℕ) : 0 < denominator K := by
  have : 1 < 2^(K+1) := one_lt_pow₀ (by decide) (by omega)
  unfold denominator;omega

theorem h_lt (hk : 1 ≤ K) : hPower K < 3/4 := by
  have he : 4*numerator K < 3*denominator K := by
    unfold numerator denominator
    rw [show K+1 = K-1+2 by omega,pow_add]
    have := growth K hk
    omega
  have hp : (0:ℝ) < denominator K := by exact_mod_cast den_pos K
  unfold hPower
  rw [div_lt_div_iff₀ hp (by norm_num : (0:ℝ)<4), mul_comm]
  exact_mod_cast he

theorem last_quota (hn : 0 < n) (hk : 1 ≤ K) (R : ℕ) :
    quota n R (sizeTerm n K R) (K+1) = 1 := by
  have hz : 0 < sizeTerm n K R := by unfold sizeTerm; positivity
  have hp : (0:ℝ) < denominator K := by exact_mod_cast den_pos K
  have hd : (denominator K:ℝ) = (2:ℝ)^(K+1)-1 := by
    unfold denominator
    rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide))]
    push_cast; rfl
  apply mul_right_cancel₀ (pow_ne_zero (denominator K) hz.ne')
  rw [balance hk _ _ hz,one_mul]
  have he : exponent (K+1)*(denominator K:ℝ) = ((2^(K+1) : ℕ):ℝ) := by
    unfold exponent
    rw [← hd,add_mul,div_mul_cancel₀ _ hp.ne',hd]
    push_cast; ring
  rw [sizeTerm,mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ)),
    he, Real.rpow_natCast,← Real.rpow_mul_natCast (by positivity : 0 ≤ (R:ℝ)+4),
    hPower,div_mul_cancel₀ _ hp.ne',Real.rpow_natCast]

def sizeBound (n K R : ℕ) := (K+2)*n+(K+8)*⌊sizeTerm n K R⌋₊

theorem construct (G : Graph V) (hn : 0 < card V) (hk : 1 ≤ K) (R : ℕ) :
    ∃ D : Edges V, D.card ≤ sizeBound (card V) K R ∧
      Nonempty (Layers G (subgraph G D) K R 1 2) := by
  obtain ⟨A,e,h,t⟩ := schedule G (by unfold sizeTerm;positivity) (last_quota hn hk R).le
  exact build G A e h hk _ t

theorem size_coarse (hn : 0 < n) (K : ℕ) (R : ℕ) :
    (sizeBound n K R : ℝ) ≤ (2*(K:ℝ)+10)*sizeTerm n K R := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : (n:ℝ) ≤ (n:ℝ)^exponent (K+1) := by
    apply Real.self_le_rpow_of_one_le h1
    have : 1 < (2:ℝ)^(K+1) := one_lt_pow₀ (by norm_num) (by omega)
    unfold exponent
    exact le_add_of_nonneg_right (div_nonneg (by norm_num) (sub_nonneg.mpr this.le))
  have hm : (1:ℝ) ≤ ((R:ℝ)+4)^hPower K :=
    Real.one_le_rpow (by linarith) (by unfold hPower; positivity)
  have hs : (n:ℝ) ≤ sizeTerm n K R := he.trans
    (le_mul_of_one_le_right (by positivity) hm)
  have hf := Nat.floor_le (show 0 ≤ sizeTerm n K R by unfold sizeTerm;positivity)
  unfold sizeBound
  push_cast
  linarith [mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (K:ℝ)+8),
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (K:ℝ)+2)]
end
end Hierarchy.Upper
