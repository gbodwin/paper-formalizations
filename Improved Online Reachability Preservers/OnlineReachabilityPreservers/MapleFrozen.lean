import OnlineReachabilityPreservers.MaplePressure

/-! Clean at the starting averages from packing bounds. The full case uses the mass of a full input. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Maple
open Finset Birch Larch
local notation "Before" => SourceAudit.BeforeIn
open scoped Sigma.Lex
variable {n p k q d b C : ℕ} {half : Bool} {paths : Fin p → List (Fin n)}

theorem distinct (ext : Function.Injective paths) (ne : ∀ i, paths i ≠ []) (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length)
    (free : localOrderAdmissible half k paths) (two : 2 ≤ k)
    (enough : 61 ≤ 96*rate q d) (pos : 0 < d)
    (test : Limited (defects paths half k) (∑ i, (paths i).length) q d) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ l ≤ p, ∃ clean : Fin l → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧ M ≤ 120*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed paths ext ne ss free two hn hp dense
    (by decide) (fun long => indexed ss hn hp dense long enough pos test)

theorem half_test (ss : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (meet : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (test : Six (defects paths true 6) (∑ i, (paths i).length)) :
    Limited (defects paths true 6) (∑ i, (paths i).length) 8 20 := by
  refine half_limit ?_ test
  intro e m
  have := Birch.lengths m (half_safe ss free meet)
  omega

theorem half_clean (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (free : HalfBridgeFree (Before paths) 6)
    (meet : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (test : Six (defects paths true 6) (∑ i, (paths i).length)) :
    Clean paths true 6 :=
  indexed ss hn hp dense long nine (by decide) (half_test ss free meet test)

theorem half_failure (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (fail : ¬ Clean paths true 6) :
    Persists paths true 6 8 20 :=
  Maple.necessary ss hn hp dense long nine (by decide) fail

theorem full_test (ss : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 8)
    (meet : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (test : Eight (defects paths false 8) (∑ i, (paths i).length)) :
    Limited (defects paths false 8) (∑ i, (paths i).length) 12 120 := by
  refine full_limit ?_ test
  intro e m
  have := Birch.lengths m (full_safe ss free meet)
  omega

theorem full_clean (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (free : BridgeFree (Before paths) 8)
    (meet : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (test : Eight (defects paths false 8) (∑ i, (paths i).length)) :
    Clean paths false 8 :=
  indexed ss hn hp dense long thirteen (by decide) (full_test ss free meet test)

theorem full_failure (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (fail : ¬ Clean paths false 8) :
    Persists paths false 8 12 120 :=
  Maple.necessary ss hn hp dense long thirteen (by decide) fail


end OnlineReachabilityPreservers.Maple
