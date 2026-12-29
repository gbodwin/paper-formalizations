import VFTEmulators.UnionPlan
namespace VFTEmulators.Online.Union
open Finset
noncomputable section
variable {s m d : ℕ} {j k l : Fin s} {r i : Job m} {x y : Node m}

theorem free_iff (w : Trial s m d) :
    (j,x) ∉ (history w).fault (j,r) ↔ x ∉ (part w j).fault r :=
  not_congr mem_tag

theorem offer_iff (w : Trial s m d) :
    (joined s m).offered (history w) (l,r) ((j,x),(k,y)) ↔
    l = j ∧ l = k ∧ (plan m).offered (part w l) r (x,y) := by
  unfold Schedule.offered
  dsimp only
  change ((j,x) ≠ (k,y) ∧ _ ∧ _ ∧ Adj _ (l,(ends r).1) (j,x) ∧
    Adj _ (l,(ends r).2) (k,y)) ↔ _
  rw [(post_slice w l r).adj,(post_slice w l r).adj]
  by_cases h : l = j
  · subst j
    by_cases g : l = k
    · subst k
      simp only [free_iff,ne_eq,Prod.mk.injEq,true_and]
      rfl
    simp [g]
  simp [h]

theorem bonus_iff (w : Trial s m d) :
    s((j,x),(k,y)) ∈ (joined s m).bonus (history w) w.2 (l,r) ↔
    l = j ∧ j = k ∧ s(x,y) ∈ (plan m).bonus (part w l) (sectionTape w.2 l) r := by
  classical
  constructor
  · intro h
    obtain ⟨⟨⟨a0,x0⟩,⟨b0,y0⟩⟩,mem,eq⟩ := mem_image.mp h
    obtain ⟨_,off,hit⟩ := mem_filter.mp mem
    obtain ⟨ha,hb,ok⟩ := (offer_iff w).mp off
    subst a0 b0
    have e : l = j ∧ j = k ∧ s(x0,y0) = s(x,y) := by
      simp only [Sym2.eq_iff,Prod.mk.injEq] at eq ⊢
      grind
    exact ⟨e.1,e.2.1,mem_image.mpr ⟨(x0,y0),mem_filter.mpr ⟨mem_univ _,ok,hit⟩,e.2.2⟩⟩
  · rintro ⟨rfl,rfl,h⟩
    obtain ⟨⟨x0,y0⟩,mem,eq⟩ := mem_image.mp h
    obtain ⟨_,off,hit⟩ := mem_filter.mp mem
    refine mem_image.mpr ⟨((l,x0),(l,y0)),mem_filter.mpr
      ⟨mem_univ _,(offer_iff w).mpr ⟨rfl,rfl,off⟩,hit⟩,?_⟩
    simpa [Sym2.eq_iff] using eq

theorem emulator_slice (w : Trial s m d) (j : Fin s) (r : Job m) :
    Slice j ((joined s m).emulator (history w) w.2 (j,r))
      ((plan m).emulator (part w j) (sectionTape w.2 j) r) := by
  intro x k y
  unfold Schedule.emulator
  rw [mem_union,mem_union,sp_slice w j r x k y]
  constructor
  · rintro (⟨e,h⟩|h)
    · exact ⟨e,.inl h⟩
    obtain ⟨⟨l,i⟩,hi,hb⟩ := mem_biUnion.mp h
    obtain ⟨e,eq,ok⟩ := (bonus_iff w).mp hb
    subst l
    exact ⟨eq,.inr (mem_biUnion.mpr ⟨i,(earlier_iff w).mp hi,ok⟩)⟩
  · rintro ⟨e,h|h⟩
    · exact .inl ⟨e,h⟩
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp h
    exact .inr (mem_biUnion.mpr ⟨(j,i),(earlier_iff w).mpr hi,(bonus_iff w).mpr ⟨rfl,e,hb⟩⟩)

theorem psi_iff (w : Trial s m d) :
    ((j,x),(k,y)) ∈ (joined s m).psi (history w) (l,r) ↔
    l = j ∧ l = k ∧ (x,y) ∈ (plan m).psi (part w l) r := by
  classical
  rw [Schedule.psi,Schedule.psi,mem_filter,mem_filter]
  dsimp only
  change (_ ∧ (j,x) ≠ (k,y) ∧ _ ∧ _ ∧ (j,x) ≠ (l,(ends r).2) ∧ (k,y) ≠ (l,(ends r).1) ∧
    Adj _ (l,(ends r).1) (j,x) ∧ Adj _ (l,(ends r).2) (k,y)) ↔ _
  rw [(sp_slice w l r).adj,(sp_slice w l r).adj]
  by_cases h : l = j
  · subst j
    by_cases g : l = k
    · subst k
      simp only [mem_univ,free_iff,ne_eq,Prod.mk.injEq,true_and]
      rfl
    simp [g]
  simp [h]

end
end VFTEmulators.Online.Union
