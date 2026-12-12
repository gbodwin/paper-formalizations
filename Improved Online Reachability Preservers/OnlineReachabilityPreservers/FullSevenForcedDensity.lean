import OnlineReachabilityPreservers.FullSevenForcedFrozen
import OnlineReachabilityPreservers.OppositeLinkDensitySix

/-! Remove the explicit intersection hypothesis in the high-mass regime. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- When the stated vertex and mass bounds hold, full-seven cleaning preserves both budgets and all starting-average caps. -/
theorem regularization_list_frozen_full_seven_of_opposite_link_density {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (width : ℕ) (limit : n<(width+1)*width^2) (mass : 7*width*n≤(∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ BridgeFree (Before rows) 7 ∧
      M≤294*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows := by
  have three : BridgeFree (Before paths) 3 := fun _ h => free (by omega)
  have six : HalfBridgeFree (Before paths) 6 := fun _ h => free.halfFree (by omega)
  let E := Nat.card (oppositeLinkGraph paths three).edgeSet
  have edgeBound : E≤width*n := by
    simpa only [E,Fintype.card_fin,Nat.add_sub_cancel] using
      halfSixFullThree_oppositeLinkGraph_edges_le three six (width+1)
        (by simpa only [Fintype.card_fin,Nat.add_sub_cancel] using limit)
  have loss : (∑ i, (paths i).length)≤(∑ i, (removeOppositeIntersections paths i).length)+E :=
    removeOppositeIntersections_mass_with_link_count three simple
  have enough : 7*E ≤ ∑ i, (paths i).length :=
    (Nat.mul_le_mul_left 7 edgeBound).trans (by simpa only [Nat.mul_assoc] using mass)
  exact regularization_list_frozen_full_seven_of_linear_core paths (removeOppositeIntersections paths)
    simple free (removeOppositeIntersections_sublist paths)
    (fun {_ _ _ _} ne => removeOppositeIntersections_unique simple free.halfFree (by decide) ne)
    hn hp dense long (by omega)

/-- The density condition also gives a distinct nonempty witness for distinct nonempty input rows. -/
theorem regularization_literal_frozen_full_seven_of_opposite_link_density {n p : ℕ} (paths : Fin p → List (Fin n))
    (distinct : Function.Injective paths) (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (width : ℕ) (limit : n<(width+1)*width^2) (mass : 7*width*n≤(∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      Function.Injective rows ∧ (∀ i, rows i≠[]) ∧ (∀ i, (rows i).Nodup) ∧ BridgeFree (Before rows) 7 ∧
      M≤294*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 294)
    paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense
    (by decide) fun long =>
      regularization_list_frozen_full_seven_of_opposite_link_density paths (fun i => (valid i).2)
        free hn hp dense long width limit mass

end OnlineReachabilityPreservers
