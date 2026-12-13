import OnlineReachabilityPreservers.WindowRangeCut
import OnlineReachabilityPreservers.SpreadCleaning

/-! A multiplicative increase of both intermediate caps costs only a
logarithm at the output averages. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowRange
open Finset RowBand Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p M C r k : ℕ} {rows : Family n p}

theorem thin {E A : Type} [DecidableEq A] {S T : Finset E} {f : E → A}
    (sub : T ⊆ S) (cap : ∀ y, n * projectionFiberCard S f y ≤ 4*(M*r))
    (keep : M ≤ C*S.card) (positive : 0 < C*r) (small : 16*C*r*(T.image f).card ≤ n) :
    4*T.card ≤ S.card := by
  by_cases empty : T = ∅
  · simp [empty]
  have live : 0 < (T.image f).card := card_pos.mpr ((nonempty_iff_ne_empty.mpr empty).image _)
  have h : 0 < n := (Nat.mul_pos (by rw [mul_assoc]; exact Nat.mul_pos (by decide) positive) live).trans_le small
  have count : n*T.card ≤ (T.image f).card * (4*(M*r)) := by
    rw [card_eq_sum_card_fiberwise (f:=f) (t:=T.image f) (fun x hx => mem_image_of_mem _ hx),mul_sum]
    exact (sum_le_sum (fun y _ =>
      (Nat.mul_le_mul_left n (card_le_card (filter_subset_filter _ sub))).trans (cap y))).trans_eq
        (by rw [sum_const,smul_eq_mul])
  apply Nat.le_of_mul_le_mul_left _ h
  calc
    _ = 4*(n*T.card) := by ring
    _ ≤ 4*((T.image f).card * (4*(C*S.card*r))) := Nat.mul_le_mul_left _
      (count.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ keep))))
    _ = 16*C*r*(T.image f).card*S.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ small

theorem spread (ss : ∀ i, (rows i).Nodup) (positive : 0 < C*r)
    (keep : M ≤ C * mass rows) (len : ∀ i, p * (rows i).length ≤ 4*(M*r))
    (deg : ∀ z, n * (occurrences (fun i => (rows i).toFinset) z).card ≤ 4*(M*r)) :
    IncidenceSpread rows (16*C*r) := by
  intro T sub test
  have share : M ≤ C*(pieceIncidences rows univ).card := by
    rwa [pieceIncidences_card ss univ]
  rcases test with a|a
  · rw [← pieceIncidences_card ss univ]
    apply thin sub _ share positive a
    intro i
    rw [projectionFiberCard_row,List.toFinset_card_of_nodup (ss i)]
    exact len i
  rw [← pieceIncidences_card ss univ]
  apply thin sub _ share positive a
  intro v
  rw [projectionFiberCard_vertex]
  exact deg v

end OnlineReachabilityPreservers.WindowRange
