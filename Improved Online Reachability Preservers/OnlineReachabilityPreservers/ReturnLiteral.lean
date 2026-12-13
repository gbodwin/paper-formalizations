import OnlineReachabilityPreservers.ReturnAspect
import OnlineReachabilityPreservers.OutputAverageDistinctCleaning

/-! The same logarithmic bounds for distinct nonempty paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h r : ℕ}

theorem fourth_output_literal (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (ne : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) (h+4)) (large : 2 ≤ h)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧
      HalfBridgeFree (Before out) (h+4) ∧
      M ≤ (18*logLoss h (factor n p M h))*(∑ i, (out i).length) ∧
      (∑ i, (out i).length) ≤ M ∧ listOutputAverageCaps out :=
  regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (k := h+4)
    rows distinct ne ss free (by omega) hn hp dense
    (fun _ => fourth_output rows ss free large (hn.trans_le dense))

theorem aspect_output_literal (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (ne : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) (h+4)) (large : 2 ≤ h)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (pr : 0 < r) (aspect : n^25 ≤ r^60*p^18) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧
      HalfBridgeFree (Before out) (h+4) ∧
      M ≤ (18*aspectLoss h r)*(∑ i, (out i).length) ∧
      (∑ i, (out i).length) ≤ M ∧ listOutputAverageCaps out :=
  regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (k := h+4)
    rows distinct ne ss free (by omega) hn hp dense
    (fun _ => aspect_output rows ss free large (hn.trans_le dense) pr aspect)

end OnlineReachabilityPreservers.Detour.Interior
