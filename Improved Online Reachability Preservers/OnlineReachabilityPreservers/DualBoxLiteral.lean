import OnlineReachabilityPreservers.DualBoxFrozen

/-! Literal half-three benchmarks and both orientations of the power test. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.DualBox
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M : ℕ}

/-- Low mass, the symmetric estimate, or a lifted box in either orientation. -/
def Range (n p M : ℕ) : Prop :=
  M ≤ 8*max n p ∨ M^6 ≤ 512*(n*p)^3*max n p ∨ LiftedPowerRange n p M ∨ LiftedPowerRange p n M

theorem literal (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup) (half : HalfBridgeFree (Before paths) 3)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (density : Range n p (∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ t ≤ p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      BridgeFree (Before clean) 3 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  intro M
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v,hv,q,hq,out,inj,nd,free,rest⟩ :=
      regularization_literal_half_full_all_of_low_mass paths distinct valid half (by decide) hn hp dense low
    exact ⟨v,hv,q,hq,out,inj,nd,free 3,rest⟩
  rcases density with h|h|h|h
  · exact (low h).elim
  · obtain ⟨v,hv,q,hq,out,inj,nd,free,rest⟩ :=
      regularization_literal_half_full_all_of_symmetric_density paths distinct valid half (by decide) hn hp dense h
    exact ⟨v,hv,q,hq,out,inj,nd,free 3,rest⟩
  · obtain ⟨v,hv,q,hq,out,inj,nd,free,rest⟩ :=
      regularization_literal_half_full_all_of_lifted_power_range paths distinct valid half (by decide) hn hp dense h
    exact ⟨v,hv,q,hq,out,inj,nd,free 3,rest⟩
  exact reverse_power hn hp (by omega) (by omega) h

/-- The reference mass is attained at both exact budgets before applying the test. -/
theorem extremal (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      Range n p M →
      ∃ v ≤ n, ∃ t ≤ p, ∃ clean : Fin t → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
        BridgeFree (Before clean) 3 ∧
        M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨paths,inj,valid,half,maximal,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := 3) true hp feasible
  exact ⟨paths,inj,valid,half,maximal,literal paths inj valid half hn hp dense⟩

end OnlineReachabilityPreservers.DualBox
