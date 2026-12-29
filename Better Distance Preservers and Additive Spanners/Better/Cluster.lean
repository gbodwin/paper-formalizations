import Better.Labels

namespace Better
open Finset
variable {V : Type*} {G H P : Arcs V} {S : Finset V} {D : ℕ}

def Diameter (G : Arcs V) (S : Finset V) (D : ℕ) :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → ∃ m ≤ D, Nonempty (Walk G x y m)

def Sources (P : Arcs V) (S : Finset V) := ∀ p ∈ P, p.1 ∈ S

/-- Ordered off-diagonal collisions. -/
theorem collision_bound {A : Type*} [Fintype V] [DecidableEq V] [DecidableEq A]
    (U : Finset A) (f : A → V) :
    U.card ^ 2 ≤ Fintype.card V *
      (((U ×ˢ U).filter (fun e => f e.1 = f e.2 ∧ e.1 ≠ e.2)).card + U.card) := by
  let B := (U ×ˢ U).filter (fun e => f e.1 = f e.2)
  let F := fun v => U.filter (fun a => f a = v)
  have bs : B.card = ∑ v, (F v).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun e => f e.1) (t := univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro v _
    have ee : B.filter (fun e => f e.1 = v) = F v ×ˢ F v := by
      ext e
      simp only [B,F,mem_filter,mem_product]
      grind
    rw [ee,card_product,sq]
  have us : U.card = ∑ v, (F v).card :=
    card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)
  have c : U.card ^ 2 ≤ Fintype.card V * B.card := by
    rw [us,bs]
    simpa using (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v => (F v).card))
  apply le_trans c
  apply Nat.mul_le_mul_left
  have e1 : (B.filter (fun e => ¬e.1 ≠ e.2)).card ≤ U.card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun e h => (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    · intro e he a ha h
      have l := not_not.mp (mem_filter.mp he).2
      have r := not_not.mp (mem_filter.mp ha).2
      exact Prod.ext h (l.symm.trans (h.trans r))
  have e2 := card_filter_add_card_filter_not (s := B) (fun e => e.1 ≠ e.2)
  rw [← e2]
  simpa only [B,filter_filter] using Nat.add_le_add_left e1 (B.filter (fun e => e.1 ≠ e.2)).card

variable {R : Routing G H P}

theorem Label.offset {e f : ↥H} (l : Label R e) (k : Label R f)
    (le : H ⊆ G) (src : Sources P S) (hd : Diameter G S D) (hh : e.val.2 = f.val.2) :
    l.i ≤ k.i + D := by
  obtain ⟨m,hm,⟨w⟩⟩ := hd (src _ l.d.property.1) (src _ k.d.property.1)
  have a := l.shortest le
  rw [hh] at a
  have h := a (w.join (k.toHead.mono le))
  omega

/-- Lemma 8 with explicit constants. Offsets between equal endpoints are
encoded in [0,2D]. The extra 1 covers singleton source sets at D = 0. -/
theorem cluster [Fintype V] (src : Sources P S) (hd : Diameter G S D) :
    ∃ H ⊆ G, Preserves G H P ∧
      H.card ^ 2 ≤ Fintype.card V * (P.card * (S.card * (2*D+1)) + H.card) := by
  classical
  obtain ⟨H,le,hp,R,⟨L⟩⟩ := labelled G P
  refine ⟨H,le,hp,?_⟩
  let head := fun e : ↥H => e.val.2
  let B := (H.attach ×ˢ H.attach).filter (fun e => head e.1 = head e.2 ∧ e.1 ≠ e.2)
  let charge := fun p : ↥H × ↥H =>
    ((L p.1).d.val, (L p.2).d.val.1, (L p.2).i + D - (L p.1).i)
  have bound : B.card ≤ (P ×ˢ S ×ˢ range (2*D+1)).card := by
    apply card_le_card_of_injOn charge
    · intro p h
      have hh := (mem_filter.mp h).2.1
      have a := (L p.2).offset (L p.1) le src hd (Eq.symm hh)
      exact mem_product.mpr ⟨(L p.1).d.property.1,mem_product.mpr
        ⟨src _ (L p.2).d.property.1,mem_range.mpr (show (L p.2).i+D-(L p.1).i < 2*D+1 by omega)⟩⟩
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
  have c := collision_bound H.attach head
  rw [card_attach] at c
  exact c.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right bound _))
end Better
