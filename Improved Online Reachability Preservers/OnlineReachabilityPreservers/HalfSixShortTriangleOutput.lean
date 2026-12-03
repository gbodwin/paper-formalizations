import OnlineReachabilityPreservers.FullSevenTriangleRowCover
import OnlineReachabilityPreservers.HalfSixRepairOutputAverage

/-! Output-average half-six cleaning after pruning short rows on directed triangles. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- A row cover of the directed triangles in the pruned family suffices
if trimming its rows after their first vertices costs at most one sixth
of the original mass. -/
theorem regularization_list_output_average_half_six_of_pruned_triangle_row_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (selected : Finset (Fin p))
    (hit : ∀ c : DirectedRowTriangle (removeOppositeIntersections paths), ∃ i, c.row i ∈ selected)
    (budget : 6*(∑ i ∈ selected, ((removeOppositeIntersections paths i).length-1)) ≤ ∑ i, (paths i).length)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤1176*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  have sub₁ (i : Fin p) := removeOppositeIntersections_sublist paths i
  have prunedSimple (i : Fin p) := (sub₁ i).nodup (simple i)
  obtain ⟨deleted,triangleFree,cost⟩ :=
    exists_triangle_erasure_of_row_cover pruned prunedSimple selected hit
  let kept := erasePieceIncidences pruned deleted
  have sub₂ (i : Fin p) := erasePieceIncidences_sublist pruned deleted i
  have safe₀ : FullThreeTerminalsAndRowsAvoidDirectedTriangles kept :=
    fun _ c => (triangleFree.false c).elim
  have safe := safe₀.arrivalTrianglesSafe.intervalTrianglesSafe
  have uniq {a b x y} (different : a ≠ b) (xa : x ∈ kept a) (xb : x ∈ kept b)
      (ya : y ∈ kept a) (yb : y ∈ kept b) : x = y :=
    removeOppositeIntersections_unique simple free (by decide) different
      ((sub₂ a).subset xa) ((sub₂ b).subset xb) ((sub₂ a).subset ya) ((sub₂ b).subset yb)
  have paid : 6*deleted.card ≤ M := by rwa [cost]
  have prunedMass : M ≤ 2*(∑ i, (pruned i).length) :=
    removeOppositeIntersections_mass simple free (by decide)
  have mass : (∑ i, (kept i).length)+(pieceIncidences pruned univ ∩ deleted).card =
      ∑ i, (pruned i).length :=
    erasePieceIncidences_mass_add_loss prunedSimple univ deleted
  have trueCost : (pieceIncidences pruned univ ∩ deleted).card ≤ deleted.card :=
    card_le_card inter_subset_right
  have keptEnough : M ≤ 3*(∑ i, (kept i).length) := by omega
  exact regularization_list_output_average_half_six_of_triangle_interval_repair (r := 3)
    paths kept simple free (fun i => (sub₂ i).trans (sub₁ i))
    (fun {_ _ _ _} => uniq) safe hn hp dense long keptEnough

/-- It suffices that each directed triangle in the pruned family
has a row of length at most one plus a sixth of the original mean path
length, rounded down. -/
theorem regularization_list_output_average_half_six_of_pruned_short_triangle {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6)
    (hit : let M := ∑ i, (paths i).length
      ∀ c : DirectedRowTriangle (removeOppositeIntersections paths),
        ∃ i, (removeOppositeIntersections paths (c.row i)).length ≤ M/(6*p)+1)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤1176*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  let t := M/(6*p)
  let selected := (univ : Finset (Fin p)).filter (fun i => (pruned i).length ≤ t+1)
  have covers (c : DirectedRowTriangle pruned) : ∃ i, c.row i ∈ selected := by
    obtain ⟨i,short⟩ := hit c
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,short⟩⟩
  have halves : (∑ i ∈ selected, ((pruned i).length-1)) ≤ p*t := by
    calc
      _ ≤ ∑ _ ∈ selected, t := sum_le_sum fun i on =>
        (Nat.sub_le_sub_right (mem_filter.mp on).2 1).trans_eq (Nat.add_sub_cancel t 1)
      _ = selected.card*t := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using card_le_card (subset_univ selected))
  have paid : 6*(∑ i ∈ selected, ((pruned i).length-1)) ≤ M :=
    (Nat.mul_le_mul_left 6 halves).trans ((show 6*(p*t)=t*(6*p) by ac_rfl).le.trans
      (Nat.div_mul_le_self M (6*p)))
  exact regularization_list_output_average_half_six_of_pruned_triangle_row_cover
    paths simple free selected covers paid hn hp dense long

/-- The pruned short-row triangle condition also gives a distinct
nonempty witness with its own average caps. -/
theorem regularization_literal_output_average_half_six_of_pruned_short_triangle {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i≠[])
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hit : let M := ∑ i, (paths i).length
      ∀ c : DirectedRowTriangle (removeOppositeIntersections paths),
        ∃ i, (removeOppositeIntersections paths (c.row i)).length ≤ M/(6*p)+1)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤21168*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,cleanNonempty,cleanSimple,allowed,retain,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (retention := 1176)
      paths distinct nonempty simple free (by decide) hn hp dense (fun long =>
        regularization_list_output_average_half_six_of_pruned_short_triangle
          paths simple free hit hn hp dense long)
  norm_num at retain
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨cleanNonempty i,cleanSimple i⟩,allowed,retain,upper,caps⟩

end OnlineReachabilityPreservers
