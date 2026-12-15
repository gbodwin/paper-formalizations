import OnlineReachabilityPreservers.ZoneJuniperCover

/-! In a matching between two copies of a set, if every edge descends
in rank, at least half the edges can use distinct endpoints even after
identifying the copies. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Juniper
open Finset
variable {X : Type*} [DecidableEq X] {E D : Finset (X × X)}

def Apart (D : Finset (X × X)) : Prop :=
  Set.InjOn Prod.fst (D : Set (X × X)) ∧ Set.InjOn Prod.snd (D : Set (X × X)) ∧
    ∀ e ∈ D, ∀ f ∈ D, e.1 ≠ f.2

theorem halve (rank : X → ℕ) (down : ∀ e ∈ E, rank e.2 < rank e.1)
    (m : BipartitePairMatching E D) :
    ∃ F ⊆ D, Apart F ∧ D.card ≤ 2*F.card := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl|hne
    · exact ⟨∅,Subset.rfl,by simp [Apart],by simp⟩
    obtain ⟨e,he,top⟩ := exists_max_image D (fun t => rank t.1) hne
    have fresh (f) (hf : f ∈ D) : e.1 ≠ f.2 := by
      intro eq
      have lt := (down _ (m.1 hf)).trans_le (top f hf)
      exact lt.ne (congrArg rank eq.symm)
    let N := D.filter fun f => f.1 = e.2
    have few : N.card ≤ 1 := by
      apply card_le_one.mpr
      intro f hf g hg
      exact m.2.1 (mem_filter.mp hf).1 (mem_filter.mp hg).1
        ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm)
    let C := insert e N
    have tiny : C.card ≤ 2 := (card_insert_le ..).trans (by omega)
    have off : e ∉ D \ C := fun h => (mem_sdiff.mp h).2 (mem_insert_self ..)
    have sub : D \ C ⊆ D := sdiff_subset
    have lt : D \ C ⊂ D := ⟨sub,fun h => off (h he)⟩
    obtain ⟨F,inside,h,pay⟩ := ih _ lt
      ⟨sub.trans m.1,m.2.1.mono sub,m.2.2.mono sub⟩
    have full : insert e F ⊆ D := insert_subset he (inside.trans sub)
    refine ⟨insert e F,full,⟨m.2.1.mono full,m.2.2.mono full,?_⟩,?_⟩
    · intro f hf g hg
      have live := full hg
      rcases mem_insert.mp hf with rfl|on
      · exact fresh _ live
      rcases mem_insert.mp hg with rfl|ok
      · exact fun eq => (mem_sdiff.mp (inside on)).2
          (mem_insert_of_mem (mem_filter.mpr ⟨sub (inside on),eq⟩))
      exact h.2.2 _ on _ ok
    rw [card_insert_of_notMem (fun h => off (inside h))]
    have bound : D.card ≤ C.card + (D \ C).card := by
      refine (card_le_card (show D ⊆ C ∪ (D \ C) from ?_)).trans (card_union_le ..)
      intro x hx
      by_cases on : x ∈ C
      · exact mem_union_left _ on
      exact mem_union_right _ (mem_sdiff.mpr ⟨hx,on⟩)
    omega

end OnlineReachabilityPreservers.Juniper
