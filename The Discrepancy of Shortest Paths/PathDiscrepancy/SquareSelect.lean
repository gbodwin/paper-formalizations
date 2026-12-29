import PathDiscrepancy.PoolCount
import PathDiscrepancy.StraightGrid

namespace PathDiscrepancy.Square
open Finset
variable {t : ℕ} {P : Finset Tag}

theorem select (p : 0 < t) :
    ∃ P : Finset Tag, first t ⊆ P ∧ P ⊆ first t ∪ second t ∧ P.card = (side t)^2 :=
  exists_subsuperset_card_eq subset_union_left (sizes p).1
    ((sizes p).2.trans (card_le_card subset_union_right))

theorem loads (p : 0 < t) (lo : first t ⊆ P) (hi : P ⊆ first t ∪ second t)
    (x : Site) (m : x ∈ sites (side t)) :
    3*t^2 ≤ (pencil (side t) P x).card ∧ (pencil (side t) P x).card ≤ 8448*t^2 := by
  constructor
  · have b : 3*t^2 ≤ (band t (4*t)).card := by nlinarith [band_count t (4*t)]
    exact (b.trans (many m (geometry p).1)).trans (card_le_card (filter_subset_filter _ lo))
  have sub : pencil (side t) P x ⊆
      pencil (side t) (first t) x ∪ pencil (side t) (second t) x := by
    intro l hl
    obtain ⟨e,f⟩ := mem_filter.mp hl
    rcases mem_union.mp (hi e) with a|a
    · exact mem_union_left _ (mem_filter.mpr ⟨a,f⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨a,f⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (few (N := side t) (L := t) (H := 4*t) (r := 256*t^2) x)
      (few (N := side t) (L := 8*t) (H := 64*t) (r := 32*t^2) x)).trans (by nlinarith)))

theorem lengths (p : 0 < t) {l : Tag} (m : l ∈ first t ∪ second t) :
    normal l.1 ∧ 32*t^2 ≤ (row (side t) l).card ∧ (row (side t) l).card ≤ 4096*t^2 := by
  have b : 0 < t^2 := Nat.pow_pos p
  rcases mem_union.mp m with h|h
  · obtain ⟨d,j⟩ := data h
    obtain ⟨x,y,c,_⟩ := bounds d
    exact ⟨⟨x.1,y.1,c⟩,(show 32*t^2 ≤ 256*t^2 by omega).trans j,
      max_len h (by omega) (geometry p).2.2.1⟩
  obtain ⟨d,j⟩ := data h
  obtain ⟨x,y,c,_⟩ := bounds d
  exact ⟨⟨x.1,y.1,c⟩,j,(max_len h (by omega) (geometry p).2.2.2).trans (by omega)⟩

end PathDiscrepancy.Square
