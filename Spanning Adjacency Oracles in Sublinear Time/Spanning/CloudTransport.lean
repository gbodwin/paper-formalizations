import Spanning.ExposureWorld

namespace Spanning.Lower.Exposure
open Finset
variable {V : Type} {s h : ℕ} {H : Pins V s} {a b p : PortPair V s}
    {w : World V s} {i : Bool}

def transport (π : Equiv.Perm (PortPair V s)) (ρ : Equiv.Perm V)
    (w : World V s) : World V s := ⟨w.color ∘ ρ.symm, w.M.move π⟩

theorem transport_inj (π : Equiv.Perm (PortPair V s)) (ρ : Equiv.Perm V) :
    Function.Injective (transport π ρ) := by
  apply Function.LeftInverse.injective (g := transport π.symm ρ.symm)
  rintro ⟨c,M⟩
  simp [transport,Function.comp_def,Matching.move_back]

theorem unlocked (fit : Fits H w) (e : ¬ Locked H p) :
    ¬ Locked H (w.M.mate p) := by
  rintro ⟨u,m,t|t⟩
  · apply e
    refine ⟨u,m,Or.inr ?_⟩
    rw [← fit u m,t,w.M.inv]
  · apply e
    refine ⟨u,m,Or.inl ?_⟩
    rw [← w.M.inv u.1,fit u m,t,w.M.inv]

variable [Fintype V]

theorem transport_mem (ab : (a,b) ∈ H) (hw : w ∈ cloud H a b h i)
    (π : Equiv.Perm (PortPair V s)) (ρ : Equiv.Perm V)
    (fixp : ∀ x, Locked H x → π x = x)
    (color : ∀ x, w.color (ρ.symm (π x).1) = w.color x.1) :
    transport π ρ w ∈ cloud H a b h i := by
  obtain ⟨⟨sep,mono,large⟩,fit⟩ := (in_cloud H a b).mp hw
  have fa : π a = a := fixp _ ⟨_,ab,Or.inl rfl⟩
  have fb : π b = b := fixp _ ⟨_,ab,Or.inr rfl⟩
  apply (in_cloud H a b).mpr
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · have ca := color a
    have cb := color b
    rw [fa] at ca
    rw [fb] at cb
    cases i
    · exact fun v => sep (ρ.symm v)
    · change w.color (ρ.symm a.1) ≠ w.color (ρ.symm b.1)
      rwa [ca,cb]
  · intro z za zb
    obtain ⟨x,rfl⟩ := π.surjective z
    change w.color (ρ.symm (π x).1) = w.color (ρ.symm ((w.M.move π).mate (π x)).1)
    rw [w.M.move_pair,color,color]
    exact mono x (fun e => za (e ▸ fa)) (fun e => zb (e ▸ fb))
  · intro v
    apply (large (ρ.symm v)).trans
    apply Finset.card_le_card_of_injOn ρ
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _,by
        change w.color (ρ.symm (ρ z)) = w.color (ρ.symm v)
        rw [ρ.symm_apply_apply]
        exact (mem_filter.mp hz).2⟩
    · exact ρ.injective.injOn
  · intro u m
    have e := w.M.move_pair π u.1
    rw [fit u m,fixp _ ⟨_,m,Or.inl rfl⟩,fixp _ ⟨_,m,Or.inr rfl⟩] at e
    exact e

end Spanning.Lower.Exposure
