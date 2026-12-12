import OnlineReachabilityPreservers.RavelParity

/-! Matchings on the original paths control the total charge on a repaired family. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p L : ℕ} {rows kept : Fin p → List (Fin n)}

theorem charge_le_load (pos : 0 < L) (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, (kept i).Sublist (rows i)) (free : HalfBridgeFree (Before kept) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture kept P z B) :
    charge kept L ≤ (∑ i, (rows i).length) + 2 * load rows L := by
  have small : support kept L ⊆ pieceIncidences rows univ := by
    intro z hz
    exact mem_pieceIncidences.mpr ⟨mem_univ _,(sub _).subset (List.mem_toFinset.mp
      (mem_sdiff.mp (mem_filter.mp hz).2).1)⟩
  let f (a : Fin p × Fin n) := 1 + 2*width rows L a.1 a.2
  have cap : (∑ a ∈ pieceIncidences rows univ, f a) = (∑ i, (rows i).length) + 2 * load rows L := by
    simp only [f,load,sum_add_distrib,sum_const,smul_eq_mul,mul_one,pieceIncidences_card ss,← mul_sum]
  refine (sum_le_sum ?_).trans ((sum_le_sum_of_subset (f := f) small).trans_eq cap)
  rintro ⟨i,x⟩ hx
  exact bound pos ss sub free unique safe (mem_filter.mp hx).2

end OnlineReachabilityPreservers.Ravel
