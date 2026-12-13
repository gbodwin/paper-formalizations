import OnlineReachabilityPreservers.ReturnHalf
import OnlineReachabilityPreservers.ReturnPrice

/-! A packing condition for the starting averages in Lemma 23. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ}

theorem regularization_list_frozen_half_packing (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4))
    (hn : 0 < n) (hp : 0 < p) (dense : 11*n*(h+6) ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    {T R : ℕ} (pos : 0 < T) (small : NoPacking rows h T R)
    (test : Test n p (∑ i, (rows i).length) h T R) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨E,w,fee,cov,budget⟩ := certificate ss small test
  exact regularization_list_frozen_half_cover rows ss large free hn hp dense long pos cov budget

theorem regularization_list_frozen_half_packing_distinct (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4))
    (hn : 0 < n) (hp : 0 < p) (dense : 11*n*(h+6) ≤ ∑ i, (rows i).length)
    {T R : ℕ} (pos : 0 < T) (small : NoPacking rows h T R)
    (test : Test n p (∑ i, (rows i).length) h T R) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨E,w,fee,cov,budget⟩ := certificate ss small test
  exact regularization_list_frozen_half_cover_distinct rows distinct ne ss large free hn hp dense pos cov budget

end OnlineReachabilityPreservers.Detour.Interior
