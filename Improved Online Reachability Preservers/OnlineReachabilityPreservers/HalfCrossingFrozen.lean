import OnlineReachabilityPreservers.HalfCrossingArrival
import OnlineReachabilityPreservers.HalfCrossingSplit
import OnlineReachabilityPreservers.DetourHalfFrozen

/-! Two tests for half exclusion at the original cutoff and starting
averages. Neither test assumes that the split paths obey half exclusion. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.HalfCrossing
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k D W : ℕ}

/-- Check arrivals on the degree copies and backward crossings in
the unsplit copied rows. Only the latter test uses the path width. -/
structure Tests (core : Fin p → List (Fin n)) (k D W : ℕ) : Prop where
  one : Unique (splitListVertices core D)
  arrivals : ArrivalTest (splitListVertices core D) (·.fst) k
  returns : ∀ i x, x ∈ splitListVertices core D i →
    ¬ Cross (splitListVertices core D) W i x (k-4)

theorem Tests.legal {core : Fin p → List (Fin n)} (pass : Tests core k D W)
    (nd : ∀ i, (core i).Nodup) (free : HalfBridgeFree (Before core) k) :
    HalfBridgeFree (Before (listRegularizedPaths core D W)) k := by
  let copies := splitListVertices core D
  let T (i) := (copies i).toFinset
  have valid : HalfBridgeFree (Before copies) k :=
    copies_free free (fun {i _ _} step => splitListVertices_step (nd i) step) pass.arrivals
  have all : marked copies W T = splitListPaths copies W := by
    funext j
    exact List.filter_eq_self.mpr fun x hx => decide_eq_true (List.mem_toFinset.mpr
      (mem_localPathBlock.mp hx).1)
  have legal := split (T := T) (W := W) (h := k-4) (fun i => splitListVertices_simple core D i (nd i))
    pass.one valid (by omega) (fun i x m => pass.returns i x (List.mem_toFinset.mp m))
  rw [all] at legal
  exact legal

theorem half_frozen (rows core : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (sub : ∀ i, (core i).Sublist (rows i))
    (share : 4*(∑ i, (rows i).length) ≤ 7*∑ i, (core i).length)
    (safe : let M := ∑ i, (rows i).length
      Tests core k (4*M/n) (4*M/p)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) k ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have legal : HalfBridgeFree (Before core) k :=
    localOrderAdmissible_of_sublist (paths := rows) (kept := core) (half := true) (k := k)
      ss sub free
  have nd (i) := (sub i).nodup (ss i)
  exact Detour.frozen_of_safe_blocks (half := true) (h := k) core nd
    (Tests.legal safe nd legal)
    hn hp dense long (sum_le_sum fun i _ => (sub i).length_le) share

theorem half_frozen_literal (rows core : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (two : 2 ≤ k) (ne : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (sub : ∀ i, (core i).Sublist (rows i))
    (share : 4*(∑ i, (rows i).length) ≤ 7*∑ i, (core i).length)
    (safe : let M := ∑ i, (rows i).length
      Tests core k (4*M/n) (4*M/p)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) k ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := true) (k := k)
    rows distinct ne ss free (by omega) hn hp dense (by decide)
    (fun long => half_frozen rows core ss free hn hp dense long sub share safe)

end OnlineReachabilityPreservers.HalfCrossing
