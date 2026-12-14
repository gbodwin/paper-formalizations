import OnlineReachabilityPreservers.FallingArea

/-! Count only the middle of the curve, losing all early indices if
necessary. Each remaining index gives an entire band. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Falling
open Finset
open scoped Classical
variable {k s : ℕ}

noncomputable def middle (k s : ℕ) :=
  (Ioc (26*s) (79*s)).filter (Across k (100*s))

theorem remove_prefix (k s : ℕ) :
    (area k (100*s) (79*s)).card ≤ 26*s + (middle k s).card := by
  have inc : area k (100*s) (79*s) ⊆ Ioc 0 (26*s) ∪ middle k s := by
    intro i m
    obtain ⟨e,ok⟩ := mem_filter.mp m
    obtain ⟨lo,hi⟩ := mem_Ioc.mp e
    rcases le_or_gt i (26*s) with h|h
    · exact mem_union_left _ (mem_Ioc.mpr ⟨lo,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hi⟩,ok⟩)
  apply (card_le_card inc).trans
  simpa only [Nat.card_Ioc,Nat.sub_zero] using card_union_le (Ioc 0 (26*s)) (middle k s)

theorem twelve (lo : 6 ≤ k) (hi : k ≤ 8) (large : 5 ≤ s) :
    12*s ≤ (middle k s).card := by
  have h := falling (a:=100*s) (l:=79*s) lo hi (by omega)
  have := remove_prefix k s
  omega

end OnlineReachabilityPreservers.Falling
