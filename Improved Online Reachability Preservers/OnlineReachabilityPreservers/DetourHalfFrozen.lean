import OnlineReachabilityPreservers.DetourBlocks
import OnlineReachabilityPreservers.DetourFrozen

/-! Half exclusion at the original cutoff on a sufficiently large core. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k : ℕ}

theorem half_frozen (rows core : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (pos : 0 < h) (range : k ≤ h+4) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (sub : ∀ i, (core i).Sublist (rows i))
    (share : 4*(∑ i, (rows i).length) ≤ 7*∑ i, (core i).length) (safe : NoCycle core h) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) k ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have legal : HalfBridgeFree (Before core) k :=
    localOrderAdmissible_of_sublist (paths := rows) (kept := core) (half := true) (k := k)
      ss sub free
  have nd (i) := (sub i).nodup (ss i)
  exact frozen_of_safe_blocks (half := true) (h := k) core nd
    (half_blocks nd legal (fun j two small => safe.directed j two (by omega)) _ _)
    hn hp dense long (sum_le_sum fun i _ => (sub i).length_le) share

theorem half_frozen_literal (rows core : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (two : 2 ≤ k) (ne : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup)
    (pos : 0 < h) (range : k ≤ h+4) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (sub : ∀ i, (core i).Sublist (rows i))
    (share : 4*(∑ i, (rows i).length) ≤ 7*∑ i, (core i).length) (safe : NoCycle core h) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) k ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := true) (k := k)
    rows distinct ne ss free (by omega) hn hp dense (by decide)
    (fun long => half_frozen rows core ss pos range free hn hp dense long sub share safe)

end OnlineReachabilityPreservers.Detour
