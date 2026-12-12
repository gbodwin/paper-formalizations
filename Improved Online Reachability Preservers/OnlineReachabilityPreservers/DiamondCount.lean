import OnlineReachabilityPreservers.DiamondUnique

/-! Count ordered endpoint pairs, paying for every choice of first step,
second row and terminal vertex. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

theorem diamond_count {S D L : ℕ}
    (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (B : Finset (Fin p × Fin n))
    (start : ∀ t : B, ∃ f : Fin S ↪ Fin n, ∀ h, StrongStep rows t.val.1 (f h) t.val.2)
    (next : ∀ t : B, ∃ g : Fin D ↪ Fin p, ∀ k, t.val.1 ≠ g k ∧
      ∃ h : Fin L ↪ Fin n, ∀ l, Before rows (g k) t.val.2 (h l)) :
    B.card * S * D * L ≤ n*n := by
  choose f hf using start
  choose g hg using next
  choose h hh using fun t k => (hg t k).2
  let F : ((B × Fin S) × Fin D) × Fin L → Fin n × Fin n :=
    fun ⟨⟨⟨t,s⟩,k⟩,l⟩ => (f t s,h t k l)
  have inj : Function.Injective F := by
    rintro ⟨⟨⟨t,s⟩,k⟩,l⟩ ⟨⟨⟨u,r⟩,m⟩,q⟩ same
    obtain ⟨left,right⟩ : f t s = f u r ∧ h t k l = h u m q := Prod.mk.inj same
    have first := hf u r
    have second := hh u m q
    rw [← left] at first
    rw [← right] at second
    have mid := strong_middle free (fun {_ _ _ _} => unique) (hg t k).1 (hg u m).1
      (hf t s) (hh t k l) first second
    have eq : t = u := by
      apply Subtype.ext
      refine Prod.ext ?_ mid
      by_contra diff
      exact listBefore_ne (hf t s).1 (unique diff (hf t s).1.1 first.1.1
        (hf t s).1.2.1 (mid.symm ▸ first.1.2.1))
    subst u
    have a := (f t).injective left
    have b : k = m := by
      apply (g t).injective
      by_contra diff
      exact listBefore_ne second (unique diff (hh t k l).1 second.1 (hh t k l).2.1 second.2.1)
    subst m
    have c := (h t k).injective right
    rw [a,c]
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective F inj

end OnlineReachabilityPreservers.Detour
