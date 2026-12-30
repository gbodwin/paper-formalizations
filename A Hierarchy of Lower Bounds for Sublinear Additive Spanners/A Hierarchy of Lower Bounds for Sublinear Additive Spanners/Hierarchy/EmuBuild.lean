import Hierarchy.EmuPaths
set_option autoImplicit false
namespace Hierarchy.Upper.Emulator
open scoped Classical
open Fintype
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {γ K : ℕ}

theorem build (h : Girth G γ) (hg : 0 < γ) (hn : 0 < card V) (hk : 1 ≤ K) :
    ∃ D : Edges V, (D.card:ℝ) ≤ highSize (card V) γ K 1 ∧ Nonempty (Plan G D K γ) := by
  obtain ⟨A,E,top,b,c,steps⟩ := sequence h hg hn hk (by decide : 0 < 1)
  let a := growthRate (card V) γ K 1
  let z := ⌊card V*a⌋₊
  let L (i : ℕ) := pairs G (A (i+1)) (A (i+2))
  let P := (Finset.range K).biUnion L
  have cost : P.card ≤ K*z := by
    rw [← Finset.card_range K]
    apply Finset.card_biUnion_le_card_mul
    intro i hi
    simpa [weight,L] using steps (i+1) (by omega) (Finset.mem_range.mp hi)
  choose F bound forest using fun i => Upper.forest G (A (i+1))
  let M := (Finset.range (K+1)).biUnion F
  have size : M.card ≤ (K+1)*card V := by
    rw [← Finset.card_range (K+1)]
    apply Finset.card_biUnion_le_card_mul
    exact fun _ _ => bound _
  let D := E ∪ (M ∪ P)
  have inc : E ⊆ D := Finset.subset_union_left
  refine ⟨D,?_,⟨⟨A,top,?_,?_,?_⟩⟩⟩
  · have ha : 1 ≤ a := rate_ge hn γ K (by decide : 0 < 1)
    have hn' : (card V:ℝ) ≤ card V*a := le_mul_of_one_le_right (by positivity) ha
    have hl : (z:ℝ) ≤ card V*a := Nat.floor_le (by positivity)
    have e := (Nat.cast_le (α := ℝ)).mpr ((Finset.card_union_le E _).trans
      (Nat.add_le_add_left ((Finset.card_union_le M P).trans (Nat.add_le_add size cost)) _))
    push_cast at e
    unfold highSize
    rw [mul_assoc,← rate_size]
    change (D.card:ℝ) ≤ _ * (card V*a)
    change (E.card:ℝ) ≤ _ * (card V*a) at c
    linarith only [e,c,mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ K),
      mul_le_mul_of_nonneg_left hn' (by positivity : (0:ℝ) ≤ K+1),
      show (0:ℝ) ≤ card V*a by positivity,show (0:ℝ) ≤ γ*card V*a by positivity]
  · intro x y n w l
    rcases b x y n w l with g|⟨⟨u,hu,p⟩,⟨v,hv,q⟩⟩
    · exact Or.inl (includeBase inc g)
    exact Or.inr ⟨⟨_,hu,includeBase inc p⟩,⟨_,hv,includeBase inc q⟩⟩
  · rintro (_|i) hi hj x v n m g
    · omega
    have sub : F i ⊆ M := Finset.subset_biUnion_of_mem F (Finset.mem_range.mpr (by omega))
    obtain ⟨u,hu,p⟩ := forest i _ _ _ m g
    exact ⟨u,hu,includeBase (sub.trans (Finset.subset_union_left.trans
      Finset.subset_union_right)) p⟩
  · rintro (_|i) hi hj
    · omega
    have sub : L i ⊆ P := Finset.subset_biUnion_of_mem L (Finset.mem_range.mpr (by omega))
    exact sub.trans (Finset.subset_union_right.trans Finset.subset_union_right)

end
end Hierarchy.Upper.Emulator
