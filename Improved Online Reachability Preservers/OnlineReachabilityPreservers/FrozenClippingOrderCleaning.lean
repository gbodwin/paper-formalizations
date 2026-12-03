import OnlineReachabilityPreservers.FrozenCappedSubrowMargin

/-! Original-average cleaning with the smaller of two sequential clipping losses. -/

namespace OnlineReachabilityPreservers

open Finset

/-- The second clipping order counts row excess after the degree clip.
Either order keeps the original labels and arrival order. -/
theorem regularization_list_frozen_of_degree_first_clipping_half_mass
    {n p k : ℕ} {half : Bool} (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (loss :
      let M := ∑ i, (paths i).length
      let L := 4 * M / p
      let D := 4 * M / n
      2 * (listDegreeExcess paths D + listLengthExcess (clipListDegrees paths D) L) ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let L := 4 * M / p
  let D := 4 * M / n
  let clipped := clipListDegrees paths D
  let kept (i : Fin p) := (clipped i).take L
  obtain ⟨newDegree,degreeLoss⟩ := clipListDegrees_counts paths D simple
  change (∑ i, (clipped i).length) + listDegreeExcess paths D = M at degreeLoss
  have pathLoss : (∑ i, (kept i).length) + listLengthExcess clipped L = ∑ i, (clipped i).length := by
    rw [listLengthExcess,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show (kept i).length = min L (clipped i).length from List.length_take]
    omega
  have sub (i : Fin p) : (kept i).Sublist (clipped i) := List.take_sublist _ _
  have degree (v : Fin n) : (occurrences (fun i => (kept i).toFinset) v).card ≤ D := by
    apply le_trans _ ((newDegree v).trans_le (min_le_left D _))
    apply card_le_card
    intro i occurs
    simp only [mem_occurrences,List.mem_toFinset] at *
    exact (sub i).subset occurs
  change 2 * (listDegreeExcess paths D + listLengthExcess clipped L) ≤ M at loss
  have mass : M ≤ 2 * (∑ i, (kept i).length) := by omega
  exact regularization_list_frozen_of_capped_subrows_half_mass paths simple allowed hn hp dense long
    kept (fun i => (sub i).trans (clipListDegrees_sublist paths D i))
    (fun _ => List.length_take.trans_le (min_le_left L _)) degree mass

/-- Either exact sequential loss can certify the same four caps at the
original averages. Use the order with the smaller total excess. -/
theorem regularization_list_frozen_of_either_clipping_order_half_mass
    {n p k : ℕ} {half : Bool} (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (loss :
      let M := ∑ i, (paths i).length
      let L := 4 * M / p
      let D := 4 * M / n
      2 * min (listLengthExcess paths L + listDegreeExcess (fun i => (paths i).take L) D)
        (listDegreeExcess paths D + listLengthExcess (clipListDegrees paths D) L) ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let L := 4 * M / p
  let D := 4 * M / n
  let rowFirst := listLengthExcess paths L + listDegreeExcess (fun i => (paths i).take L) D
  let degreeFirst := listDegreeExcess paths D + listLengthExcess (clipListDegrees paths D) L
  change 2 * min rowFirst degreeFirst ≤ M at loss
  rcases le_total rowFirst degreeFirst with row | degree
  · rw [min_eq_left row] at loss
    exact regularization_list_frozen_of_sequential_clipping_half_mass
      paths simple allowed hn hp dense long loss
  · rw [min_eq_right degree] at loss
    exact regularization_list_frozen_of_degree_first_clipping_half_mass
      paths simple allowed hn hp dense long loss

/-- In the literal model the better clipping order gives a distinct
nonempty witness at every cutoff of at least two. -/
theorem regularization_list_frozen_distinct_of_either_clipping_order_half_mass
    {n p k : ℕ} {half : Bool} (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length)
    (loss :
      let M := ∑ i, (paths i).length
      let L := 4 * M / p
      let D := 4 * M / n
      2 * min (listLengthExcess paths L + listDegreeExcess (fun i => (paths i).take L) D)
        (listDegreeExcess paths D + listLengthExcess (clipListDegrees paths D) L) ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧ M ≤ 8 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (retention := 8) paths distinct (fun i => (valid i).1)
    (fun i => (valid i).2) allowed two hn hp dense (by decide)
    (fun long => regularization_list_frozen_of_either_clipping_order_half_mass
      paths (fun i => (valid i).2) allowed hn hp dense long loss)

end OnlineReachabilityPreservers
