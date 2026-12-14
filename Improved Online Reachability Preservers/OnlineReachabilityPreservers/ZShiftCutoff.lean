import OnlineReachabilityPreservers.ZShiftTransfer
import OnlineReachabilityPreservers.OrderedCutoff

/-! Uniform half-to-half output-average cleaning with the tighter
linear part of the input cutoff. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShiftWidth
open Finset Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p k : ℕ} {rows : Family n p}

def cutoff (k : ℕ) := max (OrderedExpansion.depth k * (OrderedExpansion.depth k + 1) + 1)
  (2*k-2)

theorem compare (lo : 6 ≤ k) : k ≤ cutoff k ∧ cutoff k ≤ OrderedExpansion.inputCutoff k := by
  unfold cutoff OrderedExpansion.inputCutoff OrderedExpansion.span OrderedExpansion.entrance
  omega

theorem strict (range : 9 ≤ k ∧ k ≤ 16 ∨ k = 18) :
    cutoff k < OrderedExpansion.inputCutoff k := by
  rcases range with ⟨_,_⟩|rfl
  · interval_cases k <;> decide
  decide

theorem indexed (ss : ∀ i, (rows i).Nodup) (lo : 6 ≤ k)
    (free : HalfBridgeFree (Before rows) (cutoff k)) (positive : 0 < mass rows) :
    Clean n p k (mass rows) (loss k (OrderedExpansion.depth k)) := by
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card ss univ).symm ▸ positive)
  obtain ⟨⟨i,z⟩,_⟩ := present
  exact transfer ss free (Nat.zero_lt_of_lt z.isLt) (Nat.zero_lt_of_lt i.isLt)
    positive (by unfold OrderedExpansion.depth; omega) (le_max_left ..) lo
    (by unfold OrderedExpansion.depth; omega) (le_max_right ..)

theorem literal (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (lo : 6 ≤ k)
    (free : HalfBridgeFree (Before rows) (cutoff k))
    (hn : 0 < n) (hp : 0 < p) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Family v q,
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧
      HalfBridgeFree (Before out) k ∧ mass rows ≤ 18 * loss k (OrderedExpansion.depth k) * mass out ∧
      mass out ≤ mass rows ∧ listOutputAverageCaps out := by
    have long : p ≤ mass rows := by
      calc
        p = ∑ _i : Fin p, 1 := by simp
        _ ≤ mass rows := sum_le_sum fun i _ => List.length_pos_iff.mpr (ne i)
    have two : 2 ≤ k := by omega
    have pos := hp.trans_le long
    have legal : HalfBridgeFree (Before rows) k := fun _ bound => free (bound.trans (compare lo).1)
    by_cases dense : n ≤ mass rows
    · exact regularization_list_output_average_distinct_of_indexed_budget (half := true)
        two hn hp dense long (distinctPathCount_le_square rows distinct ne ss two legal)
        (indexed ss lo free pos)
    have small : Clean (mass rows) p k (mass rows) (loss k (OrderedExpansion.depth k)) :=
      OrderedExpansion.from_full (Cascade.linear (k := k) (C := 1) pos hp pos (by decide)
        (by rw [one_mul]; exact le_max_left ..)) le_rfl (le_max_left ..)
    have square : p ≤ mass rows ^ 2 := by
      rw [sq]
      exact long.trans (Nat.le_mul_of_pos_right _ pos)
    obtain ⟨v,hv,w⟩ := regularization_list_output_average_distinct_of_indexed_budget
      (half := true) two pos hp le_rfl long square small
    exact ⟨v,hv.trans (by omega),w⟩

end OnlineReachabilityPreservers.ShiftWidth
