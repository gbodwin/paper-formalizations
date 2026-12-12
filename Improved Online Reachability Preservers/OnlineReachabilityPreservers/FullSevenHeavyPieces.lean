import OnlineReachabilityPreservers.FullSevenSurvivorPacking
import OnlineReachabilityPreservers.FullSevenHeavyTrim

/-! Count the pieces of designated parent rows separately. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
variable {I V : Type*} [LinearOrder I] [Fintype I] [DecidableEq V]
    {paths kept : I → List V}

omit [DecidableEq V] in
theorem packed_parent_count (cuts : Finset (PackedBoundary paths)) (A : Finset I) :
    (univ.filter fun j : PackedBlockIndex cuts => j.fst ∈ A).card ≤ A.card + cuts.card := by
  classical
  let d (i : I) := (cuts.filter fun c => c.fst = i).card
  have sum : (∑ i, d i) = cuts.card :=
    (card_eq_sum_card_fiberwise (f := Sigma.fst) (s := cuts) (t := univ)
      (fun _ _ => mem_univ _)).symm
  rw [← sum]
  change (univ.filter fun j : (Σ i, Fin (d i + 1)) => j.fst ∈ A).card ≤ _
  rw [card_eq_sum_ones, sum_filter, Fintype.sum_sigma]
  rw [← show (∑ i, if i ∈ A then 1 else 0 : ℕ) = A.card by simp,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ A <;> simp [hi]

theorem survivor_parent_mass (simple : ∀ i, (kept i).Nodup)
    (sub : ∀ i, (kept i).Sublist (paths i)) (indexes : PackedPathRanks paths)
    (cuts : Finset (PackedBoundary paths)) (A : Finset I) :
    (∑ j ∈ univ.filter (fun j : PackedBlockIndex cuts => j.fst ∈ A),
      (survivorPiece kept indexes cuts j).length) = ∑ i ∈ A, (kept i).length := by
  classical
  let onlyRows (i : I) := if i ∈ A then kept i else []
  have nd (i) : (onlyRows i).Nodup := by
    unfold onlyRows
    split
    · exact simple i
    exact List.nodup_nil
  have below (i) : (onlyRows i).Sublist (paths i) := by
    unfold onlyRows
    split
    · exact sub i
    exact List.nil_sublist _
  have h := survivorPiece_sum nd below indexes cuts
  rw [sum_filter]
  refine Eq.trans (b := ∑ j, (survivorPiece onlyRows indexes cuts j).length) ?_ ?_
  · refine sum_congr rfl fun j _ => ?_
    by_cases hj : j.fst ∈ A <;> simp [onlyRows,survivorPiece,hj]
  rw [h,← show (univ.filter fun i => i ∈ A) = A by simp,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A <;> simp [onlyRows,hi]

end OnlineReachabilityPreservers
