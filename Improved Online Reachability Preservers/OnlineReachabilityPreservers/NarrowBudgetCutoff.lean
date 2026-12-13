import OnlineReachabilityPreservers.NarrowBudgetTransfer

/-! Explicit input cutoffs for larger half-bridge targets when p³ ≤ n². -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NarrowBudget
open Finset OrderedExpansion Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p k : ℕ} {rows : Family n p}

def threshold (k : ℕ) := max (depth k*(depth k+1)+1) (span k+4)
def retention (k : ℕ) := transferCost (depth k) (span k) (entrance k) 1

theorem threshold_bounds (k : ℕ) :
    k ≤ threshold k ∧ threshold k ≤ inputCutoff k := by
  constructor
  · exact (show k ≤ span k + 4 by unfold span entrance; omega).trans (le_max_right ..)
  exact max_le_max le_rfl (by omega : span k + 4 ≤ 2*span k+6)

theorem first_thresholds :
    [threshold 9, threshold 10, threshold 11, threshold 12] = [10,12,13,15] ∧
    [inputCutoff 9, inputCutoff 10, inputCutoff 11, inputCutoff 12] = [18,22,24,28] := by
  decide

theorem restricted (ss : ∀ i, (rows i).Nodup) (lo : 7 ≤ k)
    (free : HalfBridgeFree (Before rows) (threshold k)) (positive : 0 < mass rows)
    (room : p^3 ≤ n^2) : Clean n p k (mass rows) (retention k) := by
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card ss univ).symm ▸ positive)
  obtain ⟨⟨i,z⟩,_⟩ := present
  exact NarrowBudget.transfer (g := depth k) (r := entrance k) (h := span k) ss free
    (le_max_left ..) (le_max_left ..) (le_max_right ..) (by unfold span entrance; omega)
    (by unfold depth; omega) (by unfold entrance; omega) (by omega)
    (by unfold span entrance; omega) (by unfold span; omega)
    (Nat.zero_lt_of_lt z.isLt) (Nat.zero_lt_of_lt i.isLt) positive
    (by decide : 0 < 1) (by simpa using room)

theorem restricted_literal (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (lo : 7 ≤ k)
    (free : HalfBridgeFree (Before rows) (threshold k))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (room : p^3 ≤ n^2) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Family v q,
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧
      HalfBridgeFree (Before out) k ∧ mass rows ≤ 18 * retention k * mass out ∧
      mass out ≤ mass rows ∧ listOutputAverageCaps out :=
  regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (k := k)
    (retention := retention k) rows distinct ne ss (show HalfBridgeFree (Before rows) k from
      fun _ bound => free (bound.trans (threshold_bounds k).1)) (by omega) hn hp dense
    (fun _ => restricted ss lo free (hn.trans_le dense) room)

end OnlineReachabilityPreservers.NarrowBudget
