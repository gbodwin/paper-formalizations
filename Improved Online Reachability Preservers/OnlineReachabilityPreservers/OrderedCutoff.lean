import OnlineReachabilityPreservers.OrderedTransfer

/-! The comparison is between two different half cutoffs. The four
degree and length bounds refer to the averages of the resulting family. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OrderedExpansion
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k W : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a b c d : Fin p} {x y z t u v : Fin n}
open Comparison RowBand

def depth (k : ℕ) := max 2 ((k-5)/2)
def entrance (k : ℕ) := max 2 (k-depth k-4)
def span (k : ℕ) := k + entrance k - 6
def inputCutoff (k : ℕ) := max (depth k*(depth k+1)+1) (2*span k+6)
def loss (k : ℕ) := transferLoss (depth k) (span k) (entrance k)

theorem monotone_bound (lo : 7 ≤ k) : k ≤ inputCutoff k := by
  unfold inputCutoff span entrance
  omega

/-- The threshold is strictly smaller than the previous
(k−4)(k−3)+1 for every target cutoff k from seven onwards. -/
theorem improvement (lo : 7 ≤ k) : inputCutoff k < (k-4)*(k-3)+1 := by
  have depthBound : depth k < k-4 := by unfold depth; omega
  have pos : 0 < k-4 := by omega
  apply max_lt
  · apply Nat.add_lt_add_right
    exact Nat.mul_lt_mul_of_lt_of_le depthBound (by omega) (by omega)
  by_cases small : k ≤ 9
  · interval_cases k <;> decide
  have cap : 2*span k+6 ≤ 4*k-18 := by unfold span entrance depth; omega
  apply cap.trans_lt
  have lower : 6 ≤ k-4 := by omega
  have := Nat.mul_le_mul_right (k-3) lower
  omega

theorem indexed (ss : ∀ i, (rows i).Nodup) (lo : 7 ≤ k)
    (free : HalfBridgeFree (Before rows) (inputCutoff k)) (positive : 0 < mass rows) :
    Clean n p k (mass rows) (loss k) := by
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card ss univ).symm ▸ positive)
  obtain ⟨⟨i,z⟩,_⟩ := present
  exact transfer (g := depth k) (r := entrance k) (h := span k) ss free (le_max_left ..)
    (le_max_left ..) (le_max_right ..) (by unfold span entrance; omega)
    (by unfold depth; omega) (by unfold entrance; omega) (by omega)
    (by unfold span entrance; omega) (by unfold span; omega)
    (Nat.zero_lt_of_lt z.isLt) (Nat.zero_lt_of_lt i.isLt) positive

theorem literal (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (lo : 7 ≤ k)
    (free : HalfBridgeFree (Before rows) (inputCutoff k))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Family v q,
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧
      HalfBridgeFree (Before out) k ∧ mass rows ≤ 18 * loss k * mass out ∧
      mass out ≤ mass rows ∧ listOutputAverageCaps out :=
  regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (k := k)
    (retention := loss k) rows distinct ne ss (show HalfBridgeFree (Before rows) k from
      fun _ bound => free (bound.trans (monotone_bound lo))) (by omega) hn hp dense
    (fun _ => indexed ss lo free (hn.trans_le dense))

end OnlineReachabilityPreservers.OrderedExpansion
