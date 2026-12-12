import OnlineReachabilityPreservers.RavelRelay

/-! Original two-return blocks control the total charge on a repaired family. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p L : ℕ} {rows kept : Fin p → List (Fin n)}

theorem allowance (pos : 0 < L) (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, (kept i).Sublist (rows i)) (free : HalfBridgeFree (Before kept) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture kept P z B) :
    charge kept L ≤ (∑ i, (rows i).length) + 2 * budget rows L := by
  have small : support kept L ⊆ pieceIncidences rows univ := by
    intro z hz
    exact mem_pieceIncidences.mpr ⟨mem_univ _,(sub _).subset (List.mem_toFinset.mp
      (mem_sdiff.mp (mem_filter.mp hz).2).1)⟩
  let f (a : Fin p × Fin n) := 1 + 2*(relay rows L a.1 a.2).card
  have cap : (∑ a ∈ pieceIncidences rows univ, f a) = (∑ i, (rows i).length) + 2 * budget rows L := by
    simp only [f,budget,sum_add_distrib,sum_const,smul_eq_mul,mul_one,pieceIncidences_card ss,← mul_sum]
  refine (sum_le_sum ?_).trans ((sum_le_sum_of_subset (f := f) small).trans_eq cap)
  rintro ⟨i,x⟩ hx
  let s := (lower kept L i x).image Fin.val
  have bound : (s.erase 0).card ≤ 2 * (relay rows L i x).card := by
    refine compress pos (sub i) (ss i) _ _ ?_
    intro j hj
    obtain ⟨ne,hit⟩ := mem_erase.mp hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hit
    exact witness ss sub free unique safe (mem_filter.mp hx).2 hk ne
  have count : s.card ≤ (s.erase 0).card + 1 := by
    by_cases h : 0 ∈ s
    · exact (card_erase_add_one h).symm.le
    simp [erase_eq_of_notMem h]
  change (lower kept L i x).card ≤ 1 + 2 * (relay rows L i x).card
  have size : s.card = (lower kept L i x).card := card_image_of_injective _ Fin.val_injective
  omega

end OnlineReachabilityPreservers.Ravel
