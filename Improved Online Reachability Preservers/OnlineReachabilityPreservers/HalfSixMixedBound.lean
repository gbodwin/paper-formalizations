import OnlineReachabilityPreservers.HalfSixMixedSample

/-! Eighth-root loss in the number of mixed incidence sets per retained cell. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset IncidenceSample
local notation "Before" => SourceAudit.BeforeIn

theorem regularization_list_output_average_half_six_of_mixed_count {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (pos : 0 < r)
    (few : let base := removeOppositeIntersections paths
           2*(mixedSets base).card ≤ r^8*(∑ i, (base i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(392*(4*r))*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨D,safe,paid⟩ := pruned_mixed_sample simple free pos few
  exact regularization_list_output_average_half_six_of_arrival_triangle_cover paths simple
    free hn hp dense long D safe paid

theorem regularization_literal_output_average_half_six_of_mixed_count {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (pos : 0 < r)
    (few : let base := removeOppositeIntersections paths
           2*(mixedSets base).card ≤ r^8*(∑ i, (base i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(7056*(4*r))*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨D,safe,paid⟩ := pruned_mixed_sample (fun i => (valid i).2) free pos few
  exact regularization_literal_output_average_half_six_of_arrival_triangle_cover paths distinct valid
    free hn hp dense D safe paid

end OnlineReachabilityPreservers
