import OnlineReachabilityPreservers.GladePairs

/-! A global allowance across all paths, with optional preliminary deletions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Glade
open Finset
variable {V I : Type*} [LinearOrder V] [Fintype I] {rows : I → List V} {h : ℕ}

def Budget (rows : I → List V) (h : ℕ) : Prop :=
  let M := ∑ i, (rows i).length
  ∃ mid, (∀ i, List.Sublist (mid i) (rows i)) ∧
    168*(M - ∑ i, (mid i).length) + 7*(∑ i, weight (pairs mid h i)) ≤ 72*M

theorem total (rows : I → List V) (h : ℕ) :
    (∑ i, weight (pairs rows h i)) ≤
      3*(∑ i, (rows i).length) + 7*∑ i, (pairs rows h i).card := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => (min_le_left ..).trans ?_
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (support_bound rows h i)) le_rfl

theorem of_count (few : 49*(∑ i, (pairs rows h i).card) ≤ 51*(∑ i, (rows i).length)) :
    Budget rows h := by
  refine ⟨rows,fun _ => List.Sublist.refl _,?_⟩
  have := total rows h
  omega

theorem of_near (near : Grove.Near rows h) : Budget rows h := by
  obtain ⟨mid,sub,mass,forest⟩ := near
  have upper : (∑ i, (mid i).length) ≤ ∑ i, (rows i).length :=
    sum_le_sum fun i _ => (sub i).length_le
  have cnt := sum_le_sum (s := univ) fun i _ => forest_bound forest i
  have := total mid h
  exact ⟨mid,sub,by omega⟩

end OnlineReachabilityPreservers.Detour.Glade
