import OnlineReachabilityPreservers.FountainContrast

/-! The sufficient input bound cannot be deduced just from the two
averages and half-bridge exclusion. These same examples admit cleaning
with the original averages. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

theorem half_six_relay_budget_unbounded_at_large_averages (D H k : ℕ) (two : 2 ≤ k) :
    ∃ n p : ℕ, 0 < n ∧ 0 < p ∧ ∃ paths : Fin p → List (Fin n),
      Function.Injective paths ∧ (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧
      HalfBridgeFree (Before paths) k ∧
      let M := ∑ i, (paths i).length
      (H+1)*max n p ≤ M ∧ D*M < Ravel.budget paths (M/p) ∧
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
        HalfBridgeFree (Before clean) k ∧ M ≤ 9*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨n,p,hn,hp,paths,inj,well,free,dense,high,_,clean⟩ :=
    half_six_relay_budget_unbounded_with_small_matching D H k two
  exact ⟨n,p,hn,hp,paths,inj,well,free,dense,high,clean⟩

end OnlineReachabilityPreservers
