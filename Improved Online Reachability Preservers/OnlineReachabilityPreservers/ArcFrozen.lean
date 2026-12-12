import OnlineReachabilityPreservers.ArcPurge
import OnlineReachabilityPreservers.ArcSix

/-! Original-average half-six cleaning with two different sufficient conditions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Arc
open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ}

theorem regularization_list_frozen_half_six_cubic (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : 20*n ≤ ∑ i, (rows i).length)
    (long : 20*p ≤ ∑ i, (rows i).length)
    (volume : 320 * 40^2 * n^3 * p ≤ (∑ i, (rows i).length)^3) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨kept,sub,share,ok⟩ := purge rows ss free hn hp dense long volume
  exact half_frozen rows kept ss (by decide) (by decide) free hn hp
    (by omega) (by omega) sub (by omega) ok

theorem regularization_list_frozen_half_six_cubic_distinct (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : 20*n ≤ ∑ i, (rows i).length)
    (long : 20*p ≤ ∑ i, (rows i).length)
    (volume : 320 * 40^2 * n^3 * p ≤ (∑ i, (rows i).length)^3) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨kept,sub,share,ok⟩ := purge rows ss free hn hp dense long volume
  exact half_frozen_literal rows kept distinct (by decide) ne ss (by decide) (by decide) free hn hp
    (by omega) sub (by omega) ok

theorem regularization_list_frozen_half_six_dense_distinct (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : 300*n ≤ ∑ i, (rows i).length) (long : 100*p ≤ ∑ i, (rows i).length)
    (volume : 6400 * 200^3 * n^3 * p^2 ≤ (∑ i, (rows i).length)^4)
    (safe : HalfBridgeFree (Before (splitListVertices rows (4*(∑ i, (rows i).length)/n))) 6) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 12*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  exact regularization_list_frozen_distinct_of_indexed (half := true) (k := 6)
    rows distinct ne ss free (by decide) hn hp (by omega) (by decide)
    (fun _ => regularization_list_frozen_half_six_dense rows ss hn hp dense long volume safe)

end OnlineReachabilityPreservers.Detour.Arc
