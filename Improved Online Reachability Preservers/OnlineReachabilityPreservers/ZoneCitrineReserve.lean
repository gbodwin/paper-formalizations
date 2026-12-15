import OnlineReachabilityPreservers.ZoneCitrinePotential

/-! After removing the reserve and deficient cells, each surviving vertex has T neighbors in the reserve. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Citrine
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open scoped Classical

structure Rich (rows core : Fin p → List (Fin n)) (C : Finset (Fin p)) (T : ℕ) : Prop where
  sub : ∀ i, (core i).Sublist (rows i)
  active : ∀ i y, y ∈ core i → i ∉ C
  many : ∀ i y, y ∈ core i → T ≤ (near rows C y).card

theorem Rich.idle {C : Finset (Fin p)} {T : ℕ} (r : Rich rows core C T)
    (m : j ∈ C) : core j = [] := by
  by_contra e
  obtain ⟨z,on⟩ := List.exists_mem_of_ne_nil _ e
  exact r.active j z on m

theorem clip (ss : ∀ i, (rows i).Nodup) (T : ℕ) :
    ∃ C mid, Rich rows mid C T ∧
      63*(∑ i, (rows i).length) ≤ 64*(∑ i, (mid i).length) + 4096*(n*T) := by
  obtain ⟨C,price,paid⟩ := reserve rows T
  let mid (i) := (rows i).filter fun y => decide (i ∉ C ∧ T ≤ (near rows C y).card)
  have data {i y} (m : y ∈ mid i) : i ∉ C ∧ T ≤ (near rows C y).card :=
    of_decide_eq_true (List.mem_filter.mp m).2
  have sub (i) : (mid i).Sublist (rows i) := List.filter_sublist
  refine ⟨C,mid,⟨sub,fun _ _ m => (data m).1,fun _ _ m => (data m).2⟩,?_⟩
  have pay (i) : 63*(rows i).length ≤ 64*(mid i).length +
      (if i ∈ C then 64*(rows i).length else 0) := by
    split
    · omega
    rename_i off
    have eq : (mid i).toFinset = (rows i).toFinset \ poor rows C T i := by
      ext
      simp [mid,poor,off]
      grind
    have count := card_sdiff_add_card_eq_card (show poor rows C T i ⊆ (rows i).toFinset from
      filter_subset _ _)
    rw [← eq,List.toFinset_card_of_nodup ((sub i).nodup (ss i)),List.toFinset_card_of_nodup (ss i)] at count
    have := paid i off
    omega
  have total := sum_le_sum (s := univ) fun i _ => pay i
  rw [sum_add_distrib,← sum_filter,← mul_sum,← mul_sum,← mul_sum] at total
  simp only [filter_mem_eq_inter,univ_inter] at total
  omega

end OnlineReachabilityPreservers.Detour.Citrine
