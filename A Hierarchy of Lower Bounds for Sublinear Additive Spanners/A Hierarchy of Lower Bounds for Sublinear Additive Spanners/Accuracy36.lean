import Price36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
namespace Adaptive36
variable {V : Type} {G S : Graph V} {K R : ℕ} {ε : ℝ}

theorem absorb (hk : 32 ≤ K) (hp : 0 < ε) (he : 3*ε ≤ 4*K+48) :
    114*gain K^K ≤ ((4*(K:ℝ)+6712)/ε)^(K-1) := by
  have b : (32:ℝ) ≤ K := by exact_mod_cast hk
  have k : (0:ℝ) < K := by linarith
  have g : 0 ≤ gain K := by unfold gain;positivity
  have h : gain K ≤ 5 := by
    unfold gain
    have : 64/(K:ℝ) ≤ 2 := (div_le_iff₀ k).mpr (by linarith)
    linarith
  have f : 570 ≤ (1+600/(K:ℝ))^(K-1) := by
    have a := one_add_mul_le_pow (show (-2:ℝ) ≤ 600/K by
      linarith [show (0:ℝ) ≤ 600/K by positivity]) (K-1)
    rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one] at a
    apply le_trans _ a
    field_simp
    linarith
  have y : ε/K ≤ 2 := (div_le_iff₀ k).mpr (by linarith)
  have r : (1+600/(K:ℝ))*gain K ≤ (4*(K:ℝ)+6712)/ε := by
    apply (le_div_iff₀ hp).mpr
    have a := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 600*(ε/K))
    have e : gain K * ε = 3*ε + 64*(ε/K) := by unfold gain;ring
    rw [add_mul,one_mul,add_mul,e]
    simp only [div_eq_mul_inv] at a y ⊢
    linarith only [a,y,he]
  calc
    _ = (114*gain K)*gain K^(K-1) := by
      rw [mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ K)]
    _ ≤ (1+600/(K:ℝ))^(K-1)*gain K^(K-1) :=
      mul_le_mul_of_nonneg_right (by linarith only [h,f]) (by positivity)
    _ ≤ _ := by rw [← mul_pow];exact pow_le_pow_left₀ (by positivity) r _

def Range (G S : SimpleGraph V) (K R : ℕ) :=
  ∀ ε : ℝ, 0 < ε → 3*ε ≤ 4*K+48 → ((4*(K:ℝ)+242)/ε ≤ R ∨ 24 ≤ ε) →
    Mixed36.Meets G S K 6712 ε

theorem adaptive (T : Frame G S K) (hk : 32 ≤ K) (hp : 0 < ε)
    (he : 3*ε ≤ 4*K+48) (lo : (K:ℝ) ≤ ε) :
    Mixed36.Meets G.simple S.simple K 6712 ε := by
  obtain ⟨c,f,h⟩ := price T hk
  have u := h.trans (absorb hk hp he)
  refine ⟨T.sub,?_⟩
  intro x y xy
  have w := ((shortest_iff (G := G)).mpr ⟨xy,rfl⟩).1
  obtain ⟨e,⟨_,p,l⟩,b⟩ := f _ _ _ w
  obtain ⟨v,hv⟩ := toMathlib (G := S.simple) p
  have d := (SimpleGraph.dist_le v).trans (hv.trans_le l)
  refine ⟨⟨v⟩,?_⟩
  have z := (Nat.cast_le (α := ℝ)).mpr d
  have a := (Nat.cast_le (α := ℝ)).mpr b
  push_cast at a z
  linarith only [a,z,u,mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg (α := ℝ) (G.simple.dist x y))]

end Adaptive36
