import OnlineReachabilityPreservers.BirchWidth
import OnlineReachabilityPreservers.FrozenDistinctCleaning

/-! Cleaning at the two original averages, for indexed and distinct inputs. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Birch
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [LinearOrder V] {rows : I → List V}
open scoped Sigma.Lex
variable {n p k r d : ℕ} {half : Bool} {paths : Fin p → List (Fin n)}

theorem regularization_list_frozen_of_split_budget (paths : Fin p → List (Fin n))
    (ss : ∀ i, (paths i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (budget : Budget paths half k) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 120*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  have dv : 0 < D := (four_average_width hn dense).1
  have di : 0 < L := (four_average_width hp long).1
  obtain ⟨A,B,va,pb,U,inc,pay⟩ := budget
  obtain ⟨mass,width,degree⟩ := regularization_list_mass_caps paths ss D L dv di
  exact peel (listRegularizedPaths_simple paths ss D L) hn hp dense long width degree
    mass.le va pb inc pay

theorem regularization_list_frozen_of_split_budget_distinct (paths : Fin p → List (Fin n))
    (distinct : Function.Injective paths) (ne : ∀ i, paths i ≠ [])
    (ss : ∀ i, (paths i).Nodup) (free : localOrderAdmissible half k paths) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (budget : Budget paths half k) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 120*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed paths distinct ne ss free two hn hp dense
    (by decide) (fun long => regularization_list_frozen_of_split_budget paths ss hn hp dense long budget)

end OnlineReachabilityPreservers.Birch
