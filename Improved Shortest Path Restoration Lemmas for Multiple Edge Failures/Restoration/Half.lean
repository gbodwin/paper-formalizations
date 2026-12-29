import Restoration.Gadget

namespace Restoration.Gadget
open Finset
variable {k r : ℕ} {D : Finset (net k r).E}

def first (i : Fin k) (D : Finset (net k r).E) :=
  (net k r).outer.Valid D (2*start r i) (2*(start r i + span r))
def second (i : Fin k) (D : Finset (net k r).E) :=
  (net k r).outer.Valid D (2*(start r i + span r)) (2*start r (i.val+1))

def Live (D : Finset (net k r).E) (i : Fin k) (j : Fin r) : Prop :=
  Sum.inr (i,j) ∉ D

variable {i : Fin k} {j l : Fin r}

theorem cross (hj : Live D i j) :
    (net k r).Travel D (L (i,j)) (R (i,j)) 1 :=
  (net k r).chord hj

theorem left_one (small : D.card ≤ r) (v : first i D) (hj : Live D i j) :
    j.val%2 = 1 := by
  have h := inside i j
  have z := advance r i
  have a := (net k r).protected_walk small h.2.2.1.le (h.2.2.2.1.le.trans h.2.2.2.2)
  have w := (cross hj).join a.rev
  have v' := v.sub (show 2*start r i ≤ 2*L (i,j) by omega)
    (show 2*L (i,j) ≤ 2*(start r i+span r) by omega) le_rfl
    (by change _ ≤ 2*start r k; omega)
  have t := w.bound v'
  have hpos := range_scale j
  by_contra bad
  have eq : j.val%2 = 0 := by omega
  simp only [L,R,Gadget.a,b,eq,↓reduceIte] at t
  omega

theorem right_one (small : D.card ≤ r) (v : second i D) (hj : Live D i j) :
    j.val%2 = 0 := by
  have h := inside i j
  have z := advance r i
  have a := (net k r).protected_walk small h.2.1.le
    (h.2.2.1.le.trans (h.2.2.2.1.le.trans h.2.2.2.2))
  have w := a.rev.join (cross hj)
  have v' := v.sub le_rfl (show 2*(start r i+span r) ≤ 2*R (i,j) by omega)
    (by omega) (by change _ ≤ 2*start r k; omega)
  have t := w.bound v'
  have hpos := range_scale j
  by_contra bad
  simp only [L,R,Gadget.a,b,bad,↓reduceIte] at t
  omega

theorem left_two (small : D.card ≤ r) (v : first i D)
    (hj : Live D i j) (hl : Live D i l) (lt : j < l) : False := by
  have h := inside i j
  have g := inside i l
  have pj := left_one small v hj
  have pl := left_one small v hl
  have inc := scale_strict (show j.val < l.val from lt) (pj.trans pl.symm)
  have hj' := range_scale j
  have hl' := range_scale l
  have z := advance r i
  have le : L (i,j) ≤ L (i,l) := by simp [L,a,pj,pl]; omega
  have rev : R (i,l) ≤ R (i,j) := by simp [R,b,pj,pl]; omega
  have c := (net k r).protected_walk small rev (h.2.2.2.1.le.trans h.2.2.2.2)
  have w := ((cross hj).join c.rev).join (cross hl).rev
  have t := w.bound (v.sub (by omega) (by omega) (by omega)
    (by change _ ≤ 2*start r k; omega))
  simp [L,R,a,b,pj,pl] at t
  omega

theorem right_two (small : D.card ≤ r) (v : second i D)
    (hj : Live D i j) (hl : Live D i l) (lt : j < l) : False := by
  have h := inside i j
  have g := inside i l
  have pj := right_one small v hj
  have pl := right_one small v hl
  have inc := scale_strict (show j.val < l.val from lt) (pj.trans pl.symm)
  have hj' := range_scale j
  have hl' := range_scale l
  have z := advance r i
  have le : L (i,j) ≤ L (i,l) := by simp [L,a,pj,pl]; omega
  have rev : R (i,l) ≤ R (i,j) := by simp [R,b,pj,pl]; omega
  have c := (net k r).protected_walk small le (by change _ ≤ start r k; omega)
  have w := ((cross hl).rev.join c.rev).join (cross hj)
  have t := w.bound (v.sub (by omega) (by omega) (by omega)
    (by change _ ≤ 2*start r k; omega))
  simp [L,R,a,b,pj,pl] at t
  omega

theorem half_bound (v : first i D ∨ second i D) : r ≤ D.card+1 := by
  by_contra! bad
  have small : D.card ≤ r := by omega
  classical
  let S := (univ : Finset (Fin r)).filter (fun j => Live D i j)
  have one : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj l hl
    have lj := (mem_filter.mp hj).2
    have ll := (mem_filter.mp hl).2
    have never : ∀ a b, Live D i a → Live D i b → a < b → False :=
      fun _ _ ha hb => v.elim (fun w => left_two small w ha hb)
        (fun w => right_two small w ha hb)
    exact le_antisymm (le_of_not_gt (never l j ll lj)) (le_of_not_gt (never j l lj ll))
  have sub : (univ \ S).image (fun j => (Sum.inr (i,j) : (net k r).E)) ⊆ D := by
    intro e he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    by_contra h
    exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
  have card := card_le_card sub
  have inj : Function.Injective (fun j : Fin r => (Sum.inr (i,j) : (net k r).E)) :=
    fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2
  rw [card_image_of_injective _ inj, card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin] at card
  omega

end Restoration.Gadget
