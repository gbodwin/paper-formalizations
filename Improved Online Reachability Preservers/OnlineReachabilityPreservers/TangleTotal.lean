import OnlineReachabilityPreservers.TangleCensus
import OnlineReachabilityPreservers.TangleObstruction

/-! No cover data are needed for this sufficient test. Sum the weights
of all exceptional simple returns on the original long paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tangle
open Finset SharedBins Raffle
local notation "Before" => SourceAudit.BeforeIn
variable {n p k : ℕ} {rows : Fin p → List (Fin n)}

def full (rows : Fin p → List (Fin n)) (i : longRows rows) := rows i.val

noncomputable def total (rows : Fin p → List (Fin n)) (k : ℕ) :=
  ∑ t ∈ returns (lengthsOf rows) (full rows) k,
    seeds n p / factor (fun i => lengthsOf rows i / (4*mass rows/p)) t.2

theorem passes (small : 1600*total rows k ≤ 11*seeds n p*mass rows) : Passes rows k := by
  let T := returns (lengthsOf rows) (full rows) k
  refine ⟨full rows,T,inferInstance,(fun t => t.val.2),(fun t => t.val.1.1),
    (fun t => t.val.1.2.1),fun _ => List.Sublist.refl _,fun t => simple t,?_,covers ..⟩
  have no : missing (lengthsOf rows) (4*mass rows/p) (full rows) = 0 :=
    sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (Nat.sub_le _ _)
  unfold Allow cost
  rw [no,mul_zero,zero_add]
  unfold total at small
  rw [← T.sum_coe_sort (fun t => seeds n p /
    factor (fun i => lengthsOf rows i / (4*mass rows/p)) t.2)] at small
  rwa [← mul_assoc]

theorem census (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (small : 1600*total rows k ≤ 11*seeds n p*mass rows) :
    Cascade.Result n p k (mass rows) :=
  Tangle.indexed ss free two hn hp dense long (passes small)

theorem lower_bound (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (bad : ¬ Cascade.Result n p k (mass rows)) :
    11*seeds n p*mass rows < 1600*total rows k :=
  lt_of_not_ge fun low => bad (census ss free two hn hp dense long low)

end OnlineReachabilityPreservers.Tangle
