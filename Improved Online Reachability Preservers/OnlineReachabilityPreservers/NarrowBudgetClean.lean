import OnlineReachabilityPreservers.NarrowBudgetFlat
import OnlineReachabilityPreservers.OutputAverageDistinctCleaning

/-! Half exclusion through six, seven or eight. In a path budget
p ≤ R^(4/3) n^(2/3) the constant depends only on k and R. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NarrowBudget
open Finset Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p k R : ℕ}

def loss (k R : ℕ) := max 2 (flatLoss k R) * RowBand.loss k 1

theorem indexed (lo : 6 ≤ k) (hi : k ≤ 8) (hr : 0 < R) (room : p^3 ≤ R^4*n^2)
    (hn : 0 < n) (hp : 0 < p) (rows : Family n p) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) k) (positive : 0 < mass rows) :
    Clean n p k (mass rows) (loss k R) := by
  by_cases long : p ≤ mass rows
  · exact (flat ss free lo hn hp long hr room).clean long positive lo hi
  have pos : 0 < loss k R := Nat.mul_pos (by omega) (RowBand.loss_pos ..)
  have pay : mass rows ≤ loss k R * max n p :=
    (show mass rows ≤ max n p by omega).trans (Nat.le_mul_of_pos_left _ pos)
  obtain ⟨v,hv,q,hq,out,nd,ok,low,cap,caps⟩ :=
    Cascade.linear (k:=k) hn hp positive pos pay
  exact ⟨v,hv,q,hq,out,nd,ok.halfFree,low,cap,caps⟩

theorem literal (lo : 6 ≤ k) (hi : k ≤ 8) (hr : 0 < R) (room : p^3 ≤ R^4*n^2)
    (hn : 0 < n) (hp : 0 < p) (rows : Family n p) (distinct : Function.Injective rows)
    (path : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (dense : n ≤ mass rows) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Family v q, Function.Injective out ∧ (∀ i, out i ≠ []) ∧
      (∀ i, (out i).Nodup) ∧ HalfBridgeFree (Before out) k ∧
      mass rows ≤ (18*loss k R)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out := by
  exact regularization_list_output_average_distinct_of_indexed_with_retention
    (half:=true) (retention:=loss k R) rows distinct (fun i => (path i).1) (fun i => (path i).2)
    free (by omega) hn hp dense
    (fun _ => indexed lo hi hr room hn hp rows (fun i => (path i).2) free (hn.trans_le dense))

end OnlineReachabilityPreservers.NarrowBudget
