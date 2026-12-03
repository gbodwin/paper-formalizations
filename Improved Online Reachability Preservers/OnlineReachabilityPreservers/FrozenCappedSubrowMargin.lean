import OnlineReachabilityPreservers.ComponentSplitCleaning
import OnlineReachabilityPreservers.FrozenCappedRectanglePositiveMargin
import OnlineReachabilityPreservers.FrozenDegreeClipping

/-! Clean at the starting averages when capped subrows retain half the mass. -/

namespace OnlineReachabilityPreservers

open Finset

/-- A half-mass capped restriction on the original labels already pays the
rounded peeling costs. Sublists preserve both bridge conventions. -/
theorem regularization_list_frozen_of_capped_subrows_half_mass
    {n p k : ℕ} {half : Bool} (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (kept : Fin p → List (Fin n)) (sub : ∀ i, (kept i).Sublist (paths i))
    (length : ∀ i, (kept i).length ≤ 4 * (∑ j, (paths j).length) / p)
    (degree : ∀ v, (occurrences (fun i => (kept i).toFinset) v).card ≤ 4 * (∑ j, (paths j).length) / n)
    (mass : (∑ i, (paths i).length) ≤ 2 * (∑ i, (kept i).length)) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let A : Finset (Fin n) := univ
  let B : Finset (Fin p) := univ
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have keptAllowed := localOrderAdmissible_of_sublist simple sub allowed
  have upper : (∑ i, (kept i).length) ≤ M := sum_le_sum (fun i _ => (sub i).length_le)
  have vertexCard : A.card = n := by simp [A]
  have pathCard : B.card = p := by simp [B]
  refine regularization_list_frozen_of_positive_rounded_capped_rectangle kept keptSimple keptAllowed
    hn hp dense long length degree upper A B vertexCard.le pathCard.le ?_
  have charge (q : ℕ) : 4 * (((M - 1) / (4 * q)) * q) ≤ M - 1 := calc
    _ = ((M - 1) / (4 * q)) * (4 * q) := by ring
    _ ≤ M - 1 := Nat.div_mul_le_self _ _
  have mPos : 0 < M := hn.trans_le dense
  rw [vertexCard,pathCard]
  simp only [A,B,inter_univ,List.toFinset_card_of_nodup (keptSimple _)]
  change ((M - 1) / (4 * n)) * n + ((M - 1) / (4 * p)) * p < ∑ i, (kept i).length
  change M ≤ 2 * (∑ i, (kept i).length) at mass
  have vertexCharge := charge n
  have pathCharge := charge p
  omega

/-- Cap row lengths first, then count the remaining degree excess. The two
stages have exact combined loss, and up to half the mass can be discarded. -/
theorem regularization_list_frozen_of_sequential_clipping_half_mass
    {n p k : ℕ} {half : Bool} (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (loss :
      let M := ∑ i, (paths i).length
      let L := 4 * M / p
      let D := 4 * M / n
      2 * (listLengthExcess paths L + listDegreeExcess (fun i => (paths i).take L) D) ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let L := 4 * M / p
  let D := 4 * M / n
  let short (i : Fin p) := (paths i).take L
  let kept := clipListDegrees short D
  have pathLoss : (∑ i, (short i).length) + listLengthExcess paths L = M := by
    unfold M listLengthExcess
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show (short i).length = min L (paths i).length from List.length_take]
    omega
  have clipShort (i) := clipListDegrees_sublist short D i
  obtain ⟨newDegree,degreeLoss⟩ := clipListDegrees_counts short D
    (fun i => (List.take_sublist _ _).nodup (simple i))
  change (∑ i, (kept i).length) + listDegreeExcess short D = ∑ i, (short i).length at degreeLoss
  change 2 * (listLengthExcess paths L + listDegreeExcess short D) ≤ M at loss
  have mass : M ≤ 2 * (∑ i, (kept i).length) := by omega
  exact regularization_list_frozen_of_capped_subrows_half_mass paths simple allowed hn hp dense long
    kept (fun i => (clipShort i).trans (List.take_sublist _ _))
    (fun i => (clipShort i).length_le.trans (List.length_take.trans_le (min_le_left L _)))
    (fun v => (newDegree v).trans_le (min_le_left D _)) mass


/-- At cutoffs of at least two the clipping certificate also gives a
distinct nonempty witness with both original budgets. -/
theorem regularization_list_frozen_distinct_of_sequential_clipping_half_mass
    {n p k : ℕ} {half : Bool} (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (loss :
      let M := ∑ i, (paths i).length
      let L := 4 * M / p
      let D := 4 * M / n
      2 * (listLengthExcess paths L + listDegreeExcess (fun i => (paths i).take L) D) ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧ M ≤ 8 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (retention := 8) paths distinct (fun i => (valid i).1)
    (fun i => (valid i).2) allowed two hn hp dense (by decide)
    (fun long => regularization_list_frozen_of_sequential_clipping_half_mass paths
      (fun i => (valid i).2) allowed hn hp dense long loss)

end OnlineReachabilityPreservers
