import VFTEmulators.Additive
namespace VFTEmulators.Fast
open Finset
variable {n d : ℕ} {G : Graph (Fin n)} {x y : Fin n}

def prior (S : Finset (Fin n)) (y : Fin n) := S.filter (· < y)
def first (S : Finset (Fin n)) (d : ℕ) := S.filter fun y => (prior S y).card < d

theorem first_card (S : Finset (Fin n)) (d : ℕ) :
    (first S d).card = min d S.card := by
  have sub : first S d ⊆ S := filter_subset .. 
  apply le_antisymm
  · refine le_min ?_ (card_le_card sub)
    by_cases h : (first S d).Nonempty
    · obtain ⟨z,hz,top⟩ := exists_max_image _ id h
      have bound := (mem_filter.mp hz).2
      have inc : first S d ⊆ insert z (prior S z) := by
        intro a ha
        exact mem_insert.mpr ((lt_or_eq_of_le (show a ≤ z from top a ha)).imp
          (fun lt => mem_filter.mpr ⟨sub ha,lt⟩) id |>.symm)
      exact (card_le_card inc).trans ((card_insert_le ..).trans bound)
    simp [not_nonempty_iff_eq_empty.mp h]
  by_cases h : (S \ first S d).Nonempty
  · obtain ⟨z,hz,bot⟩ := exists_min_image _ id h
    obtain ⟨zS,out⟩ := mem_sdiff.mp hz
    have lo : d ≤ (prior S z).card :=
      le_of_not_gt fun lt => out (mem_filter.mpr ⟨zS,lt⟩)
    refine (min_le_left ..).trans (lo.trans (card_le_card ?_))
    intro a ha
    obtain ⟨aS,lt⟩ := mem_filter.mp ha
    exact Classical.byContradiction fun no => lt.not_ge (bot a (mem_sdiff.mpr ⟨aS,no⟩))
  exact (min_le_right ..).trans (card_le_card fun a ha => by
    by_contra no
    exact h ⟨a,mem_sdiff.mpr ⟨ha,no⟩⟩)

def row (G : Graph (Fin n)) (d : ℕ) (x : Fin n) := first (nbr G x) d

theorem row_sub (h : y ∈ row G d x) : Adj G x y :=
  mem_nbr.mp (mem_filter.mp h).1

theorem light (h : Adj G x y) (l : ¬dense G d x) : y ∈ row G d x := by
  have e : row G d x = nbr G x := eq_of_subset_of_card_le (filter_subset ..)
    (by rw [row,first_card,min_eq_right (le_of_not_gt l)])
  exact e.symm ▸ mem_nbr.mpr h

def core (G : Graph (Fin n)) (d : ℕ) : Graph (Fin n) :=
  univ.biUnion fun x => (row G d x).image fun y => s(x,y)

theorem core_size (G : Graph (Fin n)) (d : ℕ) : (core G d).card ≤ n*d := by
  unfold core
  refine card_biUnion_le.trans ?_
  have a := sum_le_card_nsmul (univ : Finset (Fin n))
    (fun x => ((row G d x).image fun y => s(x,y)).card) d (fun x _ =>
      card_image_le.trans (by rw [row,first_card]; exact min_le_left ..))
  simpa using a

theorem core_iff : s(x,y) ∈ core G d ↔ y ∈ row G d x ∨ x ∈ row G d y := by
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
    obtain ⟨b,hb,eq⟩ := mem_image.mp ha
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl hb
    · exact .inr hb
  rintro (h|h)
  · exact mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨y,h,rfl⟩⟩
  exact mem_biUnion.mpr ⟨y,mem_univ _,mem_image.mpr ⟨x,h,Sym2.eq_swap⟩⟩
end VFTEmulators.Fast
