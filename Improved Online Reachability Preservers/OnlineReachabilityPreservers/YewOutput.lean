import OnlineReachabilityPreservers.YewFrozen

/-! At output averages any fixed positive share after paying for the packing suffices. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Yew
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

variable {core : Fin p → List (Fin n)} {B r : ℕ}

theorem output (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (sub : ∀ i, (core i).Sublist (rows i)) (one : Unique core)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    (paid : (∑ i, (rows i).length) + r*(6*B) ≤ r*(∑ i, (core i).length))
    (test : Test core B) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨kept,part,unique,safe,mass⟩ := test.keep ss free sub one
  have size := paid.trans (Nat.mul_le_mul_left r mass)
  rw [mul_add] at size
  exact regularization_list_output_average_half_six_of_triangle_interval_repair rows kept ss free
    part (fun {_ _ _ _} h => unique h) safe hn hp dense long (Nat.le_of_add_le_add_right size)

theorem output_literal (ext : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (sub : ∀ i, (core i).Sublist (rows i)) (one : Unique core)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (paid : (∑ i, (rows i).length) + r*(6*B) ≤ r*(∑ i, (core i).length))
    (test : Test core B) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*(392*r))*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean :=
  regularization_list_output_average_distinct_of_indexed_with_retention
    (half := true) (k := 6) (retention := 392*r) rows ext ne ss free (by decide) hn hp dense
    (fun long => output ss free sub one hn hp dense long paid test)

end OnlineReachabilityPreservers.Yew
