import OnlineReachabilityPreservers.GladeCore

/-! Original-average cleaning from a total reversible comparison budget.
No fourth- or fifth-power density condition is imposed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Glade
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ}

theorem regularization_list_frozen_half_return_budget (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (pos : 0 < h) (free : HalfBridgeFree (Before rows) (h+4))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (budget : Budget rows h) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨kept,sub,share,ok⟩ := core ss budget
  exact half_frozen (h := h) rows kept ss pos (by omega) free hn hp dense long sub share ok

theorem regularization_list_frozen_half_return_budget_distinct (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (ne : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup)
    (pos : 0 < h) (free : HalfBridgeFree (Before rows) (h+4))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (budget : Budget rows h) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨kept,sub,share,ok⟩ := core ss budget
  exact half_frozen_literal (h := h) rows kept distinct (by omega) ne ss pos (by omega) free hn hp dense sub share ok

theorem regularization_list_frozen_full_return_budget (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (pos : 0 < h) (free : BridgeFree (Before rows) (h+5))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (budget : Budget rows h) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨kept,sub,share,ok⟩ := core ss budget
  exact frozen (h := h) rows kept ss pos free hn hp dense long sub share ok

theorem regularization_list_frozen_full_return_budget_distinct (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (ne : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup)
    (pos : 0 < h) (free : BridgeFree (Before rows) (h+5))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (budget : Budget rows h) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨kept,sub,share,ok⟩ := core ss budget
  exact frozen_literal (h := h) rows kept distinct ne ss pos free hn hp dense sub share ok

end OnlineReachabilityPreservers.Detour.Glade
