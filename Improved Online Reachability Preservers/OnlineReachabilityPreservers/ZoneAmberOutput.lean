import OnlineReachabilityPreservers.ZoneAmberPrune

/-! Sparse screened triangles suffice for both budgets and all four caps at output averages. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Amber
open Finset HalfCrossing Yew Zinnia
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}
variable {core : Fin p → List (Fin n)} {B r : ℕ}

theorem output (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (sub : ∀ i, (core i).Sublist (rows i)) (one : Unique core)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    (paid : (∑ i, (rows i).length) + r*(6*B) ≤ r*(∑ i, (core i).length))
    (few : Sparse core B) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 392*(12*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  have ok := localOrderAdmissible_of_sublist (half := true) (k := 6) ss sub free
  obtain ⟨kept,part,share,none⟩ := prune (fun i => (sub i).nodup (ss i)) one ok few
  have bound := paid.trans (Nat.mul_le_mul_left r share)
  rw [mul_add,← mul_assoc r 12,mul_comm r 12] at bound
  exact regularization_list_output_average_half_six_of_triangle_interval_repair rows kept ss free
    (fun i => (part i).trans (sub i))
    (fun {i j _ _} ij a b c d => one ij ((part i).subset a) ((part j).subset b)
      ((part i).subset c) ((part j).subset d))
    (safe none) hn hp dense long (Nat.le_of_add_le_add_right bound)

theorem output_literal (ext : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (sub : ∀ i, (core i).Sublist (rows i)) (one : Unique core)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (paid : (∑ i, (rows i).length) + r*(6*B) ≤ r*(∑ i, (core i).length))
    (few : Sparse core B) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*(392*(12*r)))*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean :=
  regularization_list_output_average_distinct_of_indexed_with_retention
    (half := true) (k := 6) (retention := 392*(12*r)) rows ext ne ss free (by decide) hn hp dense
    (fun long => output ss free sub one hn hp dense long paid few)

end OnlineReachabilityPreservers.Amber
