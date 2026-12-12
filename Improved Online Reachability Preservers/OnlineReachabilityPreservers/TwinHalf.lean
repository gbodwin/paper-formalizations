import OnlineReachabilityPreservers.TwinPurge

/-! Original-average cleaning at any half cutoff of at least six. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Twin
open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ}

theorem regularization_list_frozen_half_quartic_quadratic (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4))
    (hn : 0 < n) (hp : 0 < p) (dense : 30*n*(h+1) ≤ ∑ i, (rows i).length)
    (long : 30*p*h ≤ ∑ i, (rows i).length)
    (volume : 30 * (23*h^2) * 60^3 * n^3 * p^2 ≤ (∑ i, (rows i).length)^4) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨kept,sub,share,ok⟩ := purge rows ss large free hn hp dense long volume
  have tall := (Nat.le_mul_of_pos_right (30*n) (by omega : 0 < h+1)).trans dense
  have wide := (Nat.le_mul_of_pos_right (30*p) (by omega : 0 < h)).trans long
  exact half_frozen (h := h) rows kept ss (by omega) (by omega) free hn hp
    (by omega) (by omega) sub (by omega) ok

theorem regularization_list_frozen_half_quartic_quadratic_distinct (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4))
    (hn : 0 < n) (hp : 0 < p) (dense : 30*n*(h+1) ≤ ∑ i, (rows i).length)
    (long : 30*p*h ≤ ∑ i, (rows i).length)
    (volume : 30 * (23*h^2) * 60^3 * n^3 * p^2 ≤ (∑ i, (rows i).length)^4) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨kept,sub,share,ok⟩ := purge rows ss large free hn hp dense long volume
  have tall := (Nat.le_mul_of_pos_right (30*n) (by omega : 0 < h+1)).trans dense
  have wide := (Nat.le_mul_of_pos_right (30*p) (by omega : 0 < h)).trans long
  exact half_frozen_literal (h := h) rows kept distinct (by omega) ne ss (by omega) (by omega) free hn hp
    (by omega) sub (by omega) ok

end OnlineReachabilityPreservers.Detour.Twin
