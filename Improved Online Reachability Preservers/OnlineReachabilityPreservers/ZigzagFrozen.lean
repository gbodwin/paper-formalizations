import OnlineReachabilityPreservers.ZigzagEarliest
import OnlineReachabilityPreservers.DetourHalfFrozen

/-! Starting averages. Both exclusions retain their input cutoff.
The full case measures mass against a full input. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.DescendingReturn
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L T : ℕ} {rows : Fin p → List (Fin n)}
  {E : Finset (Fin p × Fin n)} {B : Finset (Fin p × Fin n × Fin n)}

def Within (rows : Fin p → List (Fin n)) (h D L T : ℕ)
    (B : Finset (Fin p × Fin n × Fin n)) (E : Finset (Fin p × Fin n)) :=
  0 < T*D*L*D ∧ 7*loss rows h D L T B E ≤ 3*(∑ i, (rows i).length)

theorem Cover.core (cov : Cover rows h T B E)
    (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) (h+4))
    (large : 2 ≤ h) (fit : Within rows h D L T B E) :
    ∃ core : Fin p → List (Fin n), (∀ i, (core i).Sublist (rows i)) ∧
      4*(∑ i, (rows i).length) ≤ 7*(∑ i, (core i).length) ∧ NoCycle core h := by
  obtain ⟨core,sub,pay,safe⟩ := cov.prune ss ok large fit.1
  exact ⟨core,sub,by have := fit.2; omega,safe⟩

variable (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ok : HalfBridgeFree (Before rows) (h+4)) (full : BridgeFree (Before rows) (h+5))
    (cov : Cover rows h T B E) (fit : Within rows h D L T B E)

include ss large hn hp dense cov fit

include ok long in
theorem half_start :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨core,sub,pay,safe⟩ := cov.core ss ok large fit
  exact Detour.half_frozen rows core ss (by omega) le_rfl ok hn hp dense long sub pay safe

include ok distinct ne in
theorem literal_half_start :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨core,sub,pay,safe⟩ := cov.core ss ok large fit
  exact Detour.half_frozen_literal rows core distinct (by omega) ne ss (by omega) le_rfl ok
    hn hp dense sub pay safe

include full long in
theorem full_start :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨core,sub,pay,safe⟩ := cov.core ss (fun _ le => full.halfFree (by omega)) large fit
  exact Detour.frozen rows core ss (by omega) full hn hp dense long sub pay safe

include full distinct ne in
theorem literal_full_start :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨core,sub,pay,safe⟩ := cov.core ss (fun _ le => full.halfFree (by omega)) large fit
  exact Detour.frozen_literal rows core distinct ne ss (by omega) full hn hp dense sub pay safe

end OnlineReachabilityPreservers.DescendingReturn
