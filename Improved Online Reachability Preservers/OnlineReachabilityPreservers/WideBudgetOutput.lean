import OnlineReachabilityPreservers.WideBudgetScaled
import OnlineReachabilityPreservers.OutputAverageDistinctCleaning

/-! Output averages at the exact exponent 25/18 and below it by
any fixed factor. The loss is linear in the scale parameter r. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WideBudget
open Finset
variable {n p k r : ℕ}

def loss (k r : ℕ) := cost (11*(k-4+6)*r)

theorem output (large : 6 ≤ k) (hr : 0 < r) (aspect : n^25 ≤ r^60*p^18)
    (hn : 0 < n) (hp : 0 < p) (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (SourceAudit.BeforeIn rows) k)
    (pos : 0 < ∑ i, (rows i).length) :
    RowBand.Clean n p k (∑ i, (rows i).length) (loss k r) := by
  let h := k-4
  have base : 10000*(h-1) ≤ (11*(h+6))^4 := calc
    _ ≤ 11^4*(h+6) := by omega
    _ ≤ 11^4*(h+6)^4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
    _ = _ := by ring
  have room : (10000*(h-1))^15*n^25 ≤ (11*(h+6)*r)^60*p^18 := calc
    _ ≤ ((11*(h+6))^4)^15*(r^60*p^18) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left base _) aspect
    _ = _ := by ring
  have eq : h+4 = k := by unfold h; omega
  change RowBand.Clean n p k _ (cost (11*(h+6)*r))
  rw [← eq] at ok ⊢
  exact scaled rows ss ok (by omega) hn hp pos (Nat.le_mul_of_pos_right _ hr) room

theorem output_literal (large : 6 ≤ k) (hr : 0 < r) (aspect : n^25 ≤ r^60*p^18)
    (hn : 0 < n) (hp : 0 < p) (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (path : ∀ i, rows i ≠ [] ∧ (rows i).Nodup)
    (ok : HalfBridgeFree (SourceAudit.BeforeIn rows) k) (dense : n ≤ ∑ i, (rows i).length) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧
      HalfBridgeFree (SourceAudit.BeforeIn out) k ∧
      (∑ i, (rows i).length) ≤ (18*loss k r)*(∑ i, (out i).length) ∧
      (∑ i, (out i).length) ≤ (∑ i, (rows i).length) ∧ listOutputAverageCaps out := by
  exact regularization_list_output_average_distinct_of_indexed_with_retention
    (half:=true) (retention:=loss k r) rows distinct (fun i => (path i).1) (fun i => (path i).2)
    ok (by omega) hn hp dense
    (fun _ => output large hr aspect hn hp rows (fun i => (path i).2) ok (hn.trans_le dense))

end OnlineReachabilityPreservers.WideBudget
