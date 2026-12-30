import Envelope36
import Mixed
set_option autoImplicit false
open scoped Classical
open Hierarchy Hierarchy.Upper
noncomputable section
namespace Wide36
variable {K R M l d e : ℕ} {ε : ℝ}

/-- The same factor 24 pays the last block for either affine estimate. -/
theorem absorb (hk : 2 ≤ K) (hp : 0 < ε) (h : ε*l ≤ 4*(K:ℝ)+272) :
    24*(l:ℝ)^(K-1) ≤ ((4*(K:ℝ)+6712)/ε)^(K-1) := by
  have hk' : (2:ℝ) ≤ K := by exact_mod_cast hk
  have hz : 0 < (K:ℝ)-1 := by linarith
  let a := 23/((K:ℝ)-1)
  have ha : 0 < a := by unfold a;positivity
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ a by linarith) (K-1)
  rw [Nat.cast_sub (by omega : 1 ≤ K),Nat.cast_one] at hb
  have h1 : ((K:ℝ)-1)*a = 23 := mul_div_cancel₀ _ hz.ne'
  rw [h1] at hb
  have hl : (1+a)*(4*(K:ℝ)+272) ≤ 4*K+6712 := by
    unfold a
    field_simp
    linarith
  calc
    _ ≤ (1+a)^(K-1)*(l:ℝ)^(K-1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hb]) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity) _ (K-1)
      apply (le_div_iff₀' hp).mpr
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans hl

/-- Choose the ceiling only when its rounding cost is bounded. -/
theorem ceiling (hk : 2 ≤ K) (hp : 0 < ε) (ht : ε ≤ 30)
    (hr : (4*(K:ℝ)+242)/ε ≤ M) :
    ∃ l : ℕ, 4 ≤ l ∧ l ≤ M ∧ ε*l ≤ 4*(K:ℝ)+272 ∧
      (4*(K:ℝ)+2)*(l+2) ≤ (l:ℝ)*(l-3)*ε := by
  let l := ⌈(4*(K:ℝ)+242)/ε⌉₊
  have lo := (div_le_iff₀ hp).mp (show (4*(K:ℝ)+242)/ε ≤ l from Nat.le_ceil _)
  have hi : (l:ℝ) < (4*(K:ℝ)+242)/ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have h : 4*(K:ℝ)+242 ≤ l*30 :=
    lo.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have hk' : (2:ℝ) ≤ K := by exact_mod_cast hk
  have h4 : (4:ℝ) ≤ l := by linarith
  refine ⟨l,by exact_mod_cast h4, Nat.ceil_le.mpr hr,?_,?_⟩
  · have a := (lt_div_iff₀ hp).mp (show (l:ℝ)-1 < (4*(K:ℝ)+242)/ε by linarith)
    linarith
  · have c : (4*(K:ℝ)+2)*(l+2) ≤ (4*K+242)*(l-3) := by linarith
    linarith only [c,mul_le_mul_of_nonneg_right lo (by linarith : (0:ℝ) ≤ l-3)]

theorem scaled (hk : 2 ≤ K) (hp : 0 < ε) (hl : 4 ≤ l)
    (limit : ε*l ≤ 4*(K:ℝ)+272)
    (slope : (4*(K:ℝ)+2)*(l+2) ≤ (l:ℝ)*(l-3)*ε)
    (h : l*(l-3)*e ≤ (4*K+2)*(l+2)*1*d + 4*(l+2)*1*l^K) :
    (e:ℝ) ≤ ε*d + ((4*(K:ℝ)+6712)/ε)^(K-1) := by
  have h4 : (4:ℝ) ≤ l := by exact_mod_cast hl
  have h2 : 4*((l:ℝ)+2)*(l:ℝ)^K ≤ l*(l-3:ℝ)*(24*(l:ℝ)^(K-1)) := by
    conv_lhs => rw [show K = K-1+1 by omega,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right
      (show 4*((l:ℝ)+2) ≤ 24*(l-3) by linarith) (by positivity : 0 ≤ (l:ℝ)^(K-1)*l)]
  apply le_trans _ (add_le_add_right (absorb hk hp limit) (ε*d))
  apply le_of_mul_le_mul_left _ (mul_pos (by positivity) (by linarith) : 0 < (l:ℝ)*(l-3))
  have g := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 3 ≤ l)] at g
  push_cast at g
  linarith only [g,h2,mul_le_mul_of_nonneg_right slope (by positivity : 0 ≤ (d:ℝ))]

variable {V : Type} {G S : Graph V} {x y : V}

/-- For large epsilon the scale-four plateau gives 24d+6·4^K on all walks. -/
theorem walk (T : Layers G S K M 1 2) (hk : 2 ≤ K) (hm : 4 ≤ M)
    (hp : 0 < ε) (he : ε ≤ K)
    (hr : (4*(K:ℝ)+242)/ε ≤ M ∨ 24 ≤ ε)
    (w : Walk G.adj x y d) :
    ∃ e : ℕ, Near S x y (d+e) ∧ (e:ℝ) ≤ ε*d + ((4*(K:ℝ)+6712)/ε)^(K-1) := by
  cases K with
  | zero => omega
  | succ k =>
    by_cases h : 24 ≤ ε
    · obtain ⟨e,p,g⟩ := T.plateau (by decide) (by decide : 4 ≤ 4) hm (by omega) x y d w
      have b : e ≤ 24*d+24*4^k := by
        rw [pow_succ] at g
        omega
      have c : ε*(↑(4:ℕ):ℝ) ≤ 4*((↑(k+1:ℕ)):ℝ)+272 := by norm_num;push_cast at he;linarith
      have u := absorb hk hp c
      have v : (e:ℝ) ≤ 24*d+24*(↑(4:ℕ):ℝ)^k := by exact_mod_cast b
      exact ⟨e,p,v.trans (add_le_add (mul_le_mul_of_nonneg_right h (by positivity)) u)⟩
    obtain ⟨l,hl,hu,limit,slope⟩ := ceiling hk hp (by linarith) (hr.resolve_right h)
    obtain ⟨e,p,g⟩ := T.globalBound (by decide) hl hu (by omega) x y d w
    exact ⟨e,p,scaled hk hp hl limit slope g⟩
end Wide36
end
