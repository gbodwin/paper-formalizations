import OnlineReachabilityPreservers.CornerPlay
import OnlineReachabilityPreservers.SeparatorComparison

/-! A new test for the half benchmark of Lemma 39. The cost is
polynomial in both the requested depth and the exclusion cutoff. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Corner
open Finset Separator
local notation "Before" => SourceAudit.BeforeIn
variable {n p k B j t M C : ℕ} {rows : Family n p}

/-- A common set of starting incidences of relative size strictly
greater than 1 − 1/t, with the adaptive extension property. -/
def Broad (rows : Family n p) (k j t : ℕ) : Prop :=
  ∃ A ⊆ pieceIncidences rows univ, t*mass rows < t*A.card + mass rows ∧
    Play rows k j A ∅ ∅

def charge (k j t : ℕ) := t * (j * price (j*k))

theorem broad (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B)
    (gap : charge k j t * B < mass rows) : Broad rows k j t := by
  obtain ⟨A,sub,bound,play⟩ := supply ss full j
  refine ⟨A,sub,?_,play⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_left t bound)
  rw [mul_add]
  exact Nat.add_lt_add_left (by simpa only [charge,mul_assoc] using gap) _

/-- This sufficient condition is stated at the literal half maximum.
The retained full family stays within both budgets at its own averages. -/
theorem witness (hn : 0 < n) (hp : 0 < p) (two : 2 ≤ k)
    (half : HalfMaximum n p k M) (lit : LiteralHalf k rows)
    (top : mass rows = M) (fail : ¬ Broad rows k j t) :
    ∃ T, Witness n p k T ∧ T ≤ M ∧
      M ≤ ((charge k j t + 1)*(18*fullFixedCutoffLoss k))*T := by
  obtain ⟨B,full,_,_⟩ := full_exists hn hp k
  have upper : M ≤ charge k j t * B := by
    rw [← top]
    exact le_of_not_gt fun h => fail (broad (fun i => (lit.2.1 i).2) full h)
  obtain ⟨T,good,low,high⟩ := envelope hn hp two half full
  refine ⟨T,good,low.trans (min_le_left ..),?_⟩
  rw [mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left _ high)
  rcases le_total M B with a|a
  · rw [min_eq_left a]
    exact Nat.le_mul_of_pos_left _ (by omega)
  · rw [min_eq_right a]
    exact upper.trans (Nat.mul_le_mul_right _ (by omega))

/-- Ask for the ratio only on short simultaneous maximizers
with a large common set for j successive bridge requests. -/
def Test (k j t C : ℕ) : Prop :=
  ∀ ⦃n p B : ℕ⦄, 0 < n → 0 < p → FullMaximum n p k B →
    ∀ rows : Family n p, LiteralHalf k rows →
      (∀ other : Family n p, (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) k →
        mass other ≤ mass rows) →
      Short rows → Broad rows k j t → mass rows ≤ C*B

theorem short (h : Test k j t C) : ShortTest k (max C (charge k j t)) := by
  intro n p B hn hp full rows lit top tight
  by_cases ok : Broad rows k j t
  · exact (h hn hp full rows lit top tight ok).trans (Nat.mul_le_mul_right _ (le_max_left ..))
  exact (le_of_not_gt fun gap => ok (broad (fun i => (lit.2.1 i).2) full gap)).trans
    (Nat.mul_le_mul_right _ (le_max_right ..))

theorem printed_iff (three : 3 ≤ k) (j t : ℕ) :
    (∃ C, Printed k C) ↔ ∃ C, Test k j t C := by
  rw [printed_iff_short three]
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun _ _ _ hn hp full _ lit top tight _ => h hn hp full _ lit top tight⟩
  · rintro ⟨C,h⟩
    exact ⟨_,short h⟩

end OnlineReachabilityPreservers.Comparison.Corner
