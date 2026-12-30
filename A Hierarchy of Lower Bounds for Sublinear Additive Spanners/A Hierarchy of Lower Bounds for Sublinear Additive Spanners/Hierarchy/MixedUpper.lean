import Hierarchy.HighEmulator
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
open Fintype
noncomputable section
variable {V : Type} {G S : SimpleGraph V} {γ K R : ℕ} {ε : ℝ}

theorem Satisfies.mixed (s : Satisfies G S K R γ) (he : 0 < ε) (he' : ε ≤ 1)
    (h : (4*(K:ℝ)+10)*γ/ε ≤ R) :
    Preserves G S (fun d => (1+ε)*d + γ*(((4*(K:ℝ)+448)*γ/ε)^(K-1))) := by
  refine ⟨s.1,?_⟩
  intro x y p
  obtain ⟨u,g⟩ := s.2 _ _ p
  have hl : S.dist x y ≤ G.dist x y + (S.dist x y - G.dist x y) := by omega
  have hl' := (Nat.cast_le (α := ℝ)).mpr hl
  rw [Nat.cast_add] at hl'
  refine ⟨u,?_⟩
  dsimp only
  linarith only [hl',g.mixed ε he he' h]

theorem theorem_5_15_mixed [Fintype V] (G : SimpleGraph V) (hg : 0 < γ)
    (hn : 0 < card V) (h : ↑(2*γ+1 : ℕ) ≤ G.egirth) (hk : 2 ≤ K)
    (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ S : SimpleGraph V, (S.edgeFinset.card:ℝ) ≤
      (2*(K:ℝ)+6*γ+11)*(card V:ℝ)^((1:ℝ)+1/den γ K) *
        (((4*(K:ℝ)+15)*γ/ε)^highH γ K) ∧
      Preserves G S (fun d => (1+ε)*d + γ*(((4*(K:ℝ)+448)*γ/ε)^(K-1))) := by
  let r := ⌈(4*(K:ℝ)+10)*γ/ε⌉₊
  have hr : (4*(K:ℝ)+10)*γ/ε ≤ r := Nat.le_ceil _
  have hg' : (1:ℝ) ≤ γ := by exact_mod_cast hg
  have hr' : 4 ≤ r := by
    have a := (div_le_iff₀ he).mp hr
    have : (4:ℝ) ≤ r := by nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ (r:ℝ)) he']
    exact_mod_cast this
  obtain ⟨S,b,g⟩ := theorem_5_15_spanner G hg hn h hk hr'
  refine ⟨S,b.trans ?_,g.mixed he he' hr⟩
  unfold highSize
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ (by unfold highH;positivity)
  have hu : (r:ℝ) < (4*(K:ℝ)+10)*γ/ε+1 := Nat.ceil_lt_add_one (by positivity)
  push_cast
  apply (le_div_iff₀ he).mpr
  have z := mul_lt_mul_of_pos_right hu he
  rw [add_mul,div_mul_cancel₀ _ he.ne'] at z
  nlinarith

end
end Hierarchy.Upper
