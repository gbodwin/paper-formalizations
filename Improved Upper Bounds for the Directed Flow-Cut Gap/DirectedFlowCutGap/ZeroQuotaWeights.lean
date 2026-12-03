import DirectedFlowCutGap.OptimalQuotaCeiling

/-! Zero entries contribute no allowance at any ceiling. Filtering
unneeded zero entries also preserves each sorted top-quota sum. -/
namespace DirectedFlowCutGap.ZeroQuotaWeights

open scoped NNRat
open OptimalQuotaCeiling (reserve largest ceiling reserve_min largest_le_reserve)

private theorem excess_filter {A : Type} (items : List A) (keep : A → Bool) (weight : A → ℚ≥0)
    (zero : ∀ a ∈ items, keep a = false → weight a = 0) (t : ℚ≥0) :
    (((items.filter keep).map weight).map fun w => w-t).sum =
      ((items.map weight).map fun w => w-t).sum := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    have tails := ih (fun a ha => zero a (List.mem_cons_of_mem _ ha))
    cases found : keep item
    · have none : weight item = 0 := zero item List.mem_cons_self found
      simp only [List.filter_cons, found, Bool.false_eq_true, ite_false, List.map_cons,
        List.sum_cons, none, zero_tsub, zero_add]
      exact tails
    · simp only [List.filter_cons, found, ite_true, List.map_cons,List.sum_cons,tails]

theorem largest_filter {A : Type} (items : List A) (keep : A → Bool) (weight : A → ℚ≥0)
    (zero : ∀ a ∈ items, keep a = false → weight a = 0) (quota : Nat) :
    largest quota ((items.filter keep).map weight) = largest quota (items.map weight) := by
  let before := items.map weight
  let after := (items.filter keep).map weight
  have reserveEq (t : ℚ≥0) : reserve quota after t = reserve quota before t := by
    unfold reserve
    rw [excess_filter items keep weight zero t]
  apply le_antisymm
  · exact (largest_le_reserve after quota (ceiling quota before)).trans_eq
      ((reserveEq _).trans (reserve_min before quota))
  · exact (largest_le_reserve before quota (ceiling quota after)).trans_eq
      ((reserveEq _).symm.trans (reserve_min after quota))

end DirectedFlowCutGap.ZeroQuotaWeights
