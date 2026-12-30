import Hierarchy.Global
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
namespace Hierarchy.Upper
variable {V : Type} {G S : Graph V} {x y : V} {γ ℓ K R d : ℕ} {ε : ℝ}

theorem absorb (hk : 2 ≤ K) (he : 0 < ε) (γ : ℕ) :
    24*(((4*(K:ℝ)+11)*γ/ε)^(K-1)) ≤ (((4*(K:ℝ)+448)*γ/ε)^(K-1)) := by
  have hk' : (2:ℝ) ≤ K := by exact_mod_cast hk
  have hz : 0 < (K:ℝ)-1 := by linarith
  let a := 23/((K:ℝ)-1)
  have ha : 0 < a := by unfold a;positivity
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ a by linarith) (K-1)
  rw [Nat.cast_sub (by omega : 1 ≤ K),Nat.cast_one] at hb
  have h : ((K:ℝ)-1)*a = 23 := mul_div_cancel₀ _ hz.ne'
  rw [h] at hb
  have hl : (1+a)*(4*(K:ℝ)+11) ≤ 4*K+448 := by
    unfold a
    field_simp
    linarith
  calc
    _ ≤ (1+a)^(K-1)*(((4*(K:ℝ)+11)*γ/ε)^(K-1)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hb]) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow, ← mul_div_assoc, ← mul_assoc]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hl (by positivity)) he.le) _

theorem affine_epsilon {e : ℕ} (hk : 2 ≤ K) (hg : 0 < γ)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hl : ℓ = ⌈(4*(K:ℝ)+10)*γ/ε⌉₊)
    (h : ℓ*(ℓ-3)*e ≤ (4*K+2)*(ℓ+2)*γ*d + 4*(ℓ+2)*γ*ℓ^K) :
    (e:ℝ) ≤ ε*d + γ*(((4*(K:ℝ)+448)*γ/ε)^(K-1)) := by
  have hg' : (1:ℝ) ≤ γ := by exact_mod_cast hg
  have hk' : (2:ℝ) ≤ K := by exact_mod_cast hk
  have hlo := (div_le_iff₀ he).mp (show (4*(K:ℝ)+10)*γ/ε ≤ ℓ from hl ▸ Nat.le_ceil _)
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ (4*(K:ℝ)+10)*γ/ε by positivity)
  rw [← hl] at hhi
  have hbig : 4*(K:ℝ)+10 ≤ ℓ := by
    exact (le_mul_of_one_le_right (by positivity) hg').trans
      (hlo.trans (mul_le_of_le_one_right (by positivity) he'))
  have h4 : (4:ℝ) ≤ ℓ := by linarith
  have hl' : 4 ≤ ℓ := by exact_mod_cast h4
  have hp : 0 < (ℓ:ℝ)*((ℓ:ℝ)-3) := mul_pos (by positivity) (by linarith)
  have hcoef : (4*(K:ℝ)+2)*(ℓ+2) ≤ (4*K+10)*(ℓ-3) := by linarith
  have h1 : (4*(K:ℝ)+2)*(ℓ+2)*γ ≤ ℓ*(ℓ-3:ℝ)*ε := by
    linarith only [mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (γ:ℝ)),
      mul_le_mul_of_nonneg_right hlo (by linarith : 0 ≤ (ℓ:ℝ)-3)]
  have h2 : 4*((ℓ:ℝ)+2)*γ*(ℓ:ℝ)^K ≤ ℓ*(ℓ-3:ℝ)*(24*γ*(ℓ:ℝ)^(K-1)) := by
    conv_lhs => rw [show K = K-1+1 by omega,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right (show 4*((ℓ:ℝ)+2) ≤ 24*(ℓ-3) by linarith)
      (by positivity : 0 ≤ (γ:ℝ)*ℓ*(ℓ:ℝ)^(K-1))]
  have h3 : (ℓ:ℝ) ≤ (4*(K:ℝ)+11)*γ/ε := by
    apply hhi.le.trans
    rw [div_add_one he.ne',div_le_div_iff_of_pos_right he]
    linarith
  have h4' : 24*(γ:ℝ)*(ℓ:ℝ)^(K-1) ≤ γ*(((4*(K:ℝ)+448)*γ/ε)^(K-1)) := by
    rw [mul_comm 24, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) h3 (K-1)) (by norm_num : (0:ℝ) ≤ 24)).trans (absorb hk he γ)) (by positivity)
  apply le_trans _ (add_le_add_right h4' (ε*d))
  apply le_of_mul_le_mul_left _ hp
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ ℓ)] at h'
  push_cast at h'
  linarith only [h',h2,mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (d:ℝ))]

theorem Layers.epsilon (T : Layers G S K R γ (2*γ)) (hg : 0 < γ) (hk : 2 ≤ K)
    (he : 0 < ε) (he' : ε ≤ 1) (hr : (4*(K:ℝ)+10)*γ/ε ≤ R)
    (w : Walk G.adj x y d) :
    ∃ e, Near S x y (d+e) ∧ (e:ℝ) ≤ ε*d + γ*(((4*(K:ℝ)+448)*γ/ε)^(K-1)) := by
  let l := ⌈(4*(K:ℝ)+10)*γ/ε⌉₊
  have hlo : 4 ≤ l := by
    have hg' : (1:ℝ) ≤ γ := by exact_mod_cast hg
    have h := (div_le_iff₀ he).mp (show (4*(K:ℝ)+10)*γ/ε ≤ l from Nat.le_ceil _)
    have h' : (4:ℝ) ≤ l := by
      nlinarith [mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ l) he']
    exact_mod_cast h'
  have hhi : l ≤ R := Nat.ceil_le.mpr hr
  cases K with
  | zero => omega
  | succ k =>
    obtain ⟨e,p,h⟩ := T.globalBound hg hlo hhi (by omega) _ _ _ w
    exact ⟨e,p,affine_epsilon hk hg he he' rfl h⟩
end Hierarchy.Upper
