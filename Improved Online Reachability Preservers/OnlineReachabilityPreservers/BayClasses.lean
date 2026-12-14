import OnlineReachabilityPreservers.BaySplit

/-! Count both sorts of departure, using separate restrictions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Bay
open River MixedBlock Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows cut : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
open Quay
variable {M : ℕ}

theorem partition (ss : ∀ i, (rows i).Nodup) (meet : WideMeet rows W)
    (safe : WideSafe rows W) (free : BridgeFree (Before rows) 8) :
    ∃ K, tally rows W = overlap rows W + K ∧
      Fjord.Selection rows W K := by
  classical
  let S (x) := (column rows W x).filter fun i => ¬ Landing rows W x i
  refine ⟨∑ x, (S x).card,?_,?_⟩
  · unfold overlap tally
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => (card_filter_add_card_filter_not ..).symm
  let T (i : Fin p) := univ.filter fun x => i ∈ S x
  have mem (i x) (h : x ∈ T i) : i ∈ column rows W x ∧ ¬Landing rows W x i :=
    mem_filter.mp (mem_filter.mp h).2
  have cross (i x) (h : x ∈ T i) := (mem_column.mp (mem i x h).1).2
  refine ⟨T,fun i x h => List.mem_toFinset.mpr (mem_column.mp (mem i x h).1).1,
    split ss meet safe free (fun i x h => List.mem_toFinset.mpr (mem_column.mp (mem i x h).1).1)
      cross (.inr fun i x h => (mem i x h).2),?_,cross⟩
  simp only [T,card_filter]
  rw [sum_comm]
  simp

theorem middle (ss : ∀ i, (rows i).Nodup) (meet : WideMeet rows W)
    (safe : WideSafe rows W) (free : BridgeFree (Before rows) 8) :
    ∃ A : Fin p → Finset (Fin n), (∀ i, A i ⊆ (rows i).toFinset) ∧
      BridgeFree (Before (marked rows W A)) 8 ∧
      (∑ i, (A i).card) = overlap rows W ∧
      ∀ i, ∀ x ∈ A i, 1 ≤ (rows i).idxOf x/W ∧
        (rows i).idxOf x/W < blocks (rows i).length W - 1 := by
  classical
  let A (i : Fin p) := univ.filter fun x => i ∈ both rows W x
  have mem (i x) (h : x ∈ A i) : i ∈ column rows W x ∧ Landing rows W x i :=
    mem_filter.mp (mem_filter.mp h).2
  refine ⟨A,fun i x h => List.mem_toFinset.mpr (mem_column.mp (mem i x h).1).1,
    split ss meet safe free (fun i x h => List.mem_toFinset.mpr (mem_column.mp (mem i x h).1).1)
      (fun i x h => (mem_column.mp (mem i x h).1).2) (.inl fun i x h => (mem i x h).2),
    ?_,fun i x h => ⟨first (mem_column.mp (mem i x h).1).2,last (mem i x h).2⟩⟩
  simp only [A,card_filter]
  rw [sum_comm]
  simp [overlap]

end OnlineReachabilityPreservers.Bay
