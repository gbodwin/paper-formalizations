import InSupport
namespace Better.Branch
open Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Arcs V}
    {S : Finset V} {d : ℕ} {π : Scheme G}

/-- Count Definition 5 itself for the actual scheme. The compensating
paths in Label.splice need only stay inside its directed support. -/
theorem exact_events (src : Sources P S) (hd : Diameter (arcs G) S d)
    (irr : Irredundant G P (directed π P)) :
    (events π P).card ≤ P.card * (S.card * (2*d+1)) := by
  classical
  let H := directed π P
  have le : H ⊆ arcs G := support_sub π P
  obtain ⟨R,⟨L⟩⟩ := support_labels le (support_preserves π P) irr
  let head := fun e : ↥H => e.val.2
  let B := (H.attach ×ˢ H.attach).filter (fun e => head e.1 = head e.2 ∧ e.1 ≠ e.2)
  let charge := fun p : ↥H × ↥H =>
    ((L p.1).d.val, (L p.2).d.val.1, (L p.2).i + d - (L p.1).i)
  have bound : B.card ≤ (P ×ˢ S ×ˢ range (2*d+1)).card := by
    apply card_le_card_of_injOn charge
    · intro p h
      have hh := (mem_filter.mp h).2.1
      have a := (L p.2).offset (L p.1) le src hd (Eq.symm hh)
      exact mem_product.mpr ⟨(L p.1).d.property.1,mem_product.mpr
        ⟨src _ (L p.2).d.property.1,mem_range.mpr (show (L p.2).i+d-(L p.1).i < 2*d+1 by omega)⟩⟩
    · rintro ⟨e,u⟩ h ⟨f,v⟩ k eq
      obtain ⟨h₁,ne⟩ := (mem_filter.mp h).2
      obtain ⟨h₂,nf⟩ := (mem_filter.mp k).2
      change e.val.2 = u.val.2 at h₁
      change f.val.2 = v.val.2 at h₂
      simp only [charge,Prod.mk.injEq] at eq
      obtain ⟨hval,hs,off⟩ := eq
      have he : (L e).d = (L f).d := Subtype.ext hval
      have a := (L e).offset (L u) le src hd h₁
      have b := (L f).offset (L v) le src hd h₂
      have hi : (L e).i = (L f).i := by
        rcases lt_trichotomy (L e).i (L f).i with lt|r|lt
        · exact False.elim (nf ((L e).splice (L f) (L u) (L v) h₁ h₂ he hs lt (by omega)))
        · exact r
        · exact False.elim (ne ((L f).splice (L e) (L v) (L u) h₂ h₁ he.symm hs.symm lt (by omega)))
      have ef := (L e).sameIndex (L f) le he hi
      subst f
      exact Prod.ext rfl ((L u).sameHead (L v) le hs (h₁.symm.trans h₂))
  rw [card_product,card_product,card_range] at bound
  let drop := fun p : ↥H × ↥H => (p.1.val,p.2.val)
  have cover : events π P ⊆ B.image drop := by
    rintro ⟨e,f⟩ h
    obtain ⟨⟨a,b⟩,eq,ne⟩ := (event_iff π P).mp (mem_filter.mp h).2
    exact mem_image.mpr ⟨(⟨e,a⟩,⟨f,b⟩),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_attach _ _,mem_attach _ _⟩,eq,fun ef => ne (congrArg Subtype.val ef)⟩,rfl⟩
  exact (card_le_card cover).trans (card_image_le.trans bound)

theorem zero_events (src : Sources P S) (hd : Diameter (arcs G) S 0)
    (irr : Irredundant G P (directed π P)) : events π P = ∅ := by
  classical
  have le := support_sub π P
  obtain ⟨R,⟨L⟩⟩ := support_labels le (support_preserves π P) irr
  apply eq_empty_of_forall_notMem
  rintro ⟨e,f⟩ h
  obtain ⟨⟨a,b⟩,eq,ne⟩ := (event_iff π P).mp (mem_filter.mp h).2
  let l := L ⟨e,a⟩
  let r := L ⟨f,b⟩
  obtain ⟨m,hm,⟨w⟩⟩ := hd (src _ l.d.property.1) (src _ r.d.property.1)
  have same := w.first.symm.trans ((congrArg w.atV (show 0 = m by omega)).trans w.last)
  exact ne (congrArg Subtype.val (l.sameHead r le same eq))
end Better.Branch
