import OnlineReachabilityPreservers.StraitTrim

/-! Independent fitting for the two coordinates. The price of a shared label
depends on the global average, even when that label has large degree. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset

variable {n p M : ℕ} {S T : Finset (Fin p × Fin n)}

def toll (M : ℕ) (X : Finset (Fin n)) (I : Finset (Fin p)) : ℕ :=
  X.card * (M/(n+1)) + I.card * (M/(p+1))

theorem fit_labels (total : S.card + T.card ≤ M)
    {X : Finset (Fin n)} {I : Finset (Fin p)}
    (vx : S.image Prod.snd ∩ T.image Prod.snd ⊆ X)
    (pi : S.image Prod.fst ∩ T.image Prod.fst ⊆ I) :
    ∃ A ⊆ S, ∃ B ⊆ T,
      (A.image Prod.snd).card + (B.image Prod.snd).card ≤ n ∧
      (A.image Prod.fst).card + (B.image Prod.fst).card ≤ p ∧
      S.card + T.card ≤ A.card + B.card + toll M X I := by
  have slots {b : ℕ} (f : Fin p × Fin n → Fin b) (Y : Finset (Fin b))
      (sub : S.image f ∩ T.image f ⊆ Y) :
      (S.image f).card + (T.image f).card ≤ b + Y.card := by
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add (by simpa using card_le_univ (S.image f ∪ T.image f)) (card_le_card sub)
  obtain ⟨U,us,V,vt,vok,cost⟩ := trim_pair total (slots _ X vx)
  have le := Nat.add_le_add (card_le_card us) (card_le_card vt)
  have paths := Nat.add_le_add (card_le_card (image_mono Prod.fst us))
    (card_le_card (image_mono Prod.fst vt))
  obtain ⟨A,au,B,bv,pok,fee⟩ := trim_pair (le.trans total) (paths.trans (slots _ I pi))
  have verts := Nat.add_le_add (card_le_card (image_mono Prod.snd au))
    (card_le_card (image_mono Prod.snd bv))
  exact ⟨A,au.trans us,B,bv.trans vt,verts.trans vok,pok,by unfold toll; omega⟩

end OnlineReachabilityPreservers.Comparison.Separator
