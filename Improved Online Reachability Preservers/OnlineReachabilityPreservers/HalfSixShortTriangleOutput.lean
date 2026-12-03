import OnlineReachabilityPreservers.FullSevenTriangleRowCover
import OnlineReachabilityPreservers.HalfSixArrivalTriangleCover
import OnlineReachabilityPreservers.HalfSixTriangleRepairBudgets

/-! Output-average half-six cleaning after pruning short rows on directed triangles. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- After pruning and trimming a row cover, the survivor mass pays for
half the original incidences and half an incidence per originally
nonempty row, less the trimmed tail incidences. -/
theorem exists_half_six_restriction_of_pruned_triangle_row_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (selected : Finset (Fin p))
    (hit : ∀ c : DirectedRowTriangle (removeOppositeIntersections paths), ∃ i, c.row i ∈ selected) :
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ ⦃a b x y⦄, a≠b → x∈kept a → x∈kept b → y∈kept a → y∈kept b → x=y) ∧
      IsEmpty (DirectedRowTriangle kept) ∧
      (∑ i, (paths i).length) + (nonemptyTriangleRepairRows paths).card ≤
        2*(∑ i, (kept i).length) + 2*(∑ i ∈ selected, ((removeOppositeIntersections paths i).length-1)) := by
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  have sub₁ (i : Fin p) := removeOppositeIntersections_sublist paths i
  have prunedSimple (i : Fin p) := (sub₁ i).nodup (simple i)
  obtain ⟨deleted,triangleFree,cost⟩ :=
    exists_triangle_erasure_of_row_cover pruned prunedSimple selected hit
  let kept := erasePieceIncidences pruned deleted
  have sub₂ (i : Fin p) := erasePieceIncidences_sublist pruned deleted i
  have uniq {a b x y} (different : a ≠ b) (xa : x ∈ kept a) (xb : x ∈ kept b)
      (ya : y ∈ kept a) (yb : y ∈ kept b) : x = y :=
    removeOppositeIntersections_unique simple free (by decide) different
      ((sub₂ a).subset xa) ((sub₂ b).subset xb) ((sub₂ a).subset ya) ((sub₂ b).subset yb)
  have prunedMass : M + (nonemptyTriangleRepairRows paths).card ≤ 2*(∑ i, (pruned i).length) :=
    removeOppositeIntersections_mass_with_nonempty_paths simple free (by decide)
  have mass : (∑ i, (kept i).length)+(pieceIncidences pruned univ ∩ deleted).card =
      ∑ i, (pruned i).length :=
    erasePieceIncidences_mass_add_loss prunedSimple univ deleted
  have trueCost : (pieceIncidences pruned univ ∩ deleted).card ≤ deleted.card :=
    card_le_card inter_subset_right
  refine ⟨kept,fun i => (sub₂ i).trans (sub₁ i),fun {_ _ _ _} => uniq,triangleFree,?_⟩
  change M + (nonemptyTriangleRepairRows paths).card ≤
    2*(∑ i, (kept i).length) + 2*(∑ i ∈ selected, ((pruned i).length-1))
  omega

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
  obtain ⟨kept,sub,uniq,triangleFree,mass⟩ :=
    exists_half_six_restriction_of_pruned_triangle_row_cover paths simple free selected hit
  have safe : FullThreeTerminalsAndRowsAvoidDirectedTriangles kept := fun _ c => (triangleFree.false c).elim
  exact regularization_list_output_average_half_six_of_triangle_interval_repair (r := 3)
    paths kept simple free sub (fun {_ _ _ _} diff xa xb ya yb => uniq diff xa xb ya yb) safe.arrivalTrianglesSafe.intervalTrianglesSafe
    hn hp dense long (by omega)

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

/-- The additional retained mass from nonempty original rows can pay a triangle row cover
without losing the half-mass bound. -/
theorem regularization_list_output_average_half_six_of_pruned_triangle_nonempty_row_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (selected : Finset (Fin p))
    (hit : ∀ c : DirectedRowTriangle (removeOppositeIntersections paths), ∃ i, c.row i ∈ selected)
    (budget : 2*(∑ i ∈ selected, ((removeOppositeIntersections paths i).length-1)) ≤
      (nonemptyTriangleRepairRows paths).card)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤784*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨kept,sub,uniq,triangleFree,mass⟩ :=
    exists_half_six_restriction_of_pruned_triangle_row_cover paths simple free selected hit
  have safe : FullThreeTerminalsAndRowsAvoidDirectedTriangles kept := fun _ c => (triangleFree.false c).elim
  exact regularization_list_output_average_half_six_of_triangle_interval_repair (r := 2)
    paths kept simple free sub (fun {_ _ _ _} diff xa xb ya yb => uniq diff xa xb ya yb) safe.arrivalTrianglesSafe.intervalTrianglesSafe
    hn hp dense long (by omega)

/-- The half-mass repair also gives distinct nonempty output. -/
theorem regularization_literal_output_average_half_six_of_pruned_triangle_nonempty_row_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i≠[])
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (selected : Finset (Fin p))
    (hit : ∀ c : DirectedRowTriangle (removeOppositeIntersections paths), ∃ i, c.row i ∈ selected)
    (budget : 2*(∑ i ∈ selected, ((removeOppositeIntersections paths i).length-1)) ≤
      (nonemptyTriangleRepairRows paths).card)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤14112*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,valid,allowed,retain,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (retention := 784)
      paths distinct nonempty simple free (by decide) hn hp dense (fun long =>
        regularization_list_output_average_half_six_of_pruned_triangle_nonempty_row_budget
          paths simple free selected hit budget hn hp dense long)
  norm_num at retain
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,valid i⟩,allowed,retain,upper,caps⟩

/-- The same exact trim costs can pay the original-average
half-six witness when pruning has enough nonempty-row reserve. -/
theorem regularization_list_frozen_half_six_of_pruned_triangle_row_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (selected : Finset (Fin p))
    (hit : ∀ c : DirectedRowTriangle (removeOppositeIntersections paths), ∃ i, c.row i ∈ selected)
    (budget : (∑ i, (paths i).length) +
      24*(∑ i ∈ selected, ((removeOppositeIntersections paths i).length-1)) ≤
        12*(nonemptyTriangleRepairRows paths).card)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨kept,sub,uniq,triangleFree,mass⟩ :=
    exists_half_six_restriction_of_pruned_triangle_row_cover paths simple free selected hit
  have safe : FullThreeTerminalsAndRowsAvoidDirectedTriangles kept := fun _ c => (triangleFree.false c).elim
  exact regularization_list_frozen_half_six_of_triangle_repair_support paths kept simple free sub
    (fun {_ _ _ _} diff xa xb ya yb => uniq diff xa xb ya yb) safe hn hp dense long (Or.inl (by omega))

/-- The original-average row-cover guarantee also holds for distinct
nonempty input and output rows. -/
theorem regularization_literal_frozen_half_six_of_pruned_triangle_row_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i ≠ [])
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (selected : Finset (Fin p))
    (hit : ∀ c : DirectedRowTriangle (removeOppositeIntersections paths), ∃ i, c.row i ∈ selected)
    (budget : (∑ i, (paths i).length) +
      24*(∑ i ∈ selected, ((removeOppositeIntersections paths i).length-1)) ≤
        12*(nonemptyTriangleRepairRows paths).card)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,valid,allowed,retain,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 288)
      paths distinct nonempty simple free (by decide) hn hp dense (by decide) (fun long =>
        regularization_list_frozen_half_six_of_pruned_triangle_row_cover
          paths simple free selected hit budget hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,valid i⟩,allowed,retain,upper,caps⟩

/-- The selected rows meet one of the two triangles in every backward
terminal pattern and in every return interval obstruction. -/
def HalfSixIntervalTriangleRowCover {n p : ℕ} (paths : Fin p → List (Fin n))
    (selected : Finset (Fin p)) : Prop :=
  (∀ v (pattern : HalfSixTerminalPattern paths v), pattern.cycle 2 < pattern.cycle 0 →
    ∃ i ∈ selected, pattern.triangle.UsesRow i ∨ ∃ j, pattern.cycle j = i) ∧
  (∀ (b : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths) (j : Fin 3),
    b.UsesReturnInterval (cycle.row j) (cycle.vertex j) (cycle.vertex (j+1)) →
    ∃ i ∈ selected, b.UsesRow i ∨ ∃ k, cycle.row k = i)

/-- Erasing the tails of a row cover suffices for both interval split tests. -/
theorem exists_interval_triangle_erasure_of_row_cover {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (selected : Finset (Fin p))
    (cover : HalfSixIntervalTriangleRowCover paths selected) :
    ∃ deleted : Finset (Fin p × Fin n),
      HalfSixIntervalTrianglesSafe (erasePieceIncidences paths deleted) ∧
      deleted.card = ∑ i ∈ selected, ((paths i).length-1) := by
  obtain ⟨deleted,noStep,cost⟩ := exists_tail_erasure_on_rows paths simple selected
  let kept := erasePieceIncidences paths deleted
  have survives {i x y} (step : Before paths i x y) (start : (i,x) ∉ deleted) (finish : (i,y) ∉ deleted) :
      Before kept i x y :=
    (listBefore_sublist_iff (simple i) (erasePieceIncidences_sublist paths deleted i)
      (mem_erasePieceIncidences.mpr ⟨step.1,start⟩) (mem_erasePieceIncidences.mpr ⟨step.2.1,finish⟩)).mpr step
  have hit (b : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths)
      (chosen : ∃ i ∈ selected, b.UsesRow i ∨ ∃ j, cycle.row j = i) :
      ¬(b.AvoidsDeletedIncidences deleted ∧ cycle.AvoidsDeletedIncidences deleted) := by
    rintro ⟨bridgeSurvives,cycleSurvives⟩
    rcases chosen with ⟨i,on,(river | ⟨j,arc⟩) | ⟨j,row⟩⟩
    · exact noStep _ (river ▸ on) _ _ (survives b.riverStep bridgeSurvives.1.1 bridgeSurvives.1.2)
    · exact noStep _ (arc ▸ on) _ _ (survives (b.arcStep j) (bridgeSurvives.2 j).1 (bridgeSurvives.2 j).2)
    · exact noStep _ (row ▸ on) _ _ (survives (cycle.step j) (cycleSurvives j).1 (cycleSurvives j).2)
  refine ⟨deleted,(halfSixIntervalTriangleIncidenceCover_iff_erase paths simple deleted).mp ⟨?_,?_⟩,cost⟩
  · intro v pattern backwards
    exact hit pattern.triangle (DirectedRowTriangle.ofTerminalPattern pattern) (cover.1 v pattern backwards)
  · intro b cycle j intersects
    exact hit b cycle (cover.2 b cycle j intersects)

/-- After opposite pruning, charge only rows meeting the patterns that obstruct the
half-six interval split. The additional mass from nonempty original rows pays for
up to half an extra tail incidence per originally nonempty row. -/
theorem regularization_list_output_average_half_six_of_pruned_interval_row_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (selected : Finset (Fin p))
    (cover : HalfSixIntervalTriangleRowCover (removeOppositeIntersections paths) selected)
    (budget : 6*(∑ i ∈ selected, ((removeOppositeIntersections paths i).length-1)) ≤
      (∑ i, (paths i).length) + 3*(nonemptyTriangleRepairRows paths).card)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤1176*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  let pruned := removeOppositeIntersections paths
  have prunedSimple (i : Fin p) : (pruned i).Nodup :=
    (removeOppositeIntersections_sublist paths i).nodup (simple i)
  obtain ⟨deleted,safe,cost⟩ := exists_interval_triangle_erasure_of_row_cover pruned prunedSimple selected cover
  have prunedMass := removeOppositeIntersections_mass_with_nonempty_paths simple free (by decide : 3≤6)
  have occupiedCost : (pieceIncidences pruned univ ∩ deleted).card ≤ deleted.card :=
    card_le_card inter_subset_right
  apply regularization_list_output_average_half_six_of_interval_safe_pruned_erasure (r := 3)
    paths simple free hn hp dense long deleted safe
  change (∑ i, (paths i).length) + 3*(pieceIncidences pruned univ ∩ deleted).card ≤
    3*(∑ i, (pruned i).length)
  change 6*(∑ i ∈ selected, ((pruned i).length-1)) ≤
    (∑ i, (paths i).length) + 3*(nonemptyTriangleRepairRows paths).card at budget
  change (∑ i, (paths i).length) + (nonemptyTriangleRepairRows paths).card ≤
    2*(∑ i, (pruned i).length) at prunedMass
  omega

/-- The interval cover with the same tail budget also gives distinct nonempty rows. -/
theorem regularization_literal_output_average_half_six_of_pruned_interval_row_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i≠[])
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (selected : Finset (Fin p))
    (cover : HalfSixIntervalTriangleRowCover (removeOppositeIntersections paths) selected)
    (budget : 6*(∑ i ∈ selected, ((removeOppositeIntersections paths i).length-1)) ≤
      (∑ i, (paths i).length) + 3*(nonemptyTriangleRepairRows paths).card)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤21168*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,cleanNonempty,cleanSimple,allowed,retain,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (retention := 1176)
      paths distinct nonempty simple free (by decide) hn hp dense (fun long =>
        regularization_list_output_average_half_six_of_pruned_interval_row_cover
          paths simple free selected cover budget hn hp dense long)
  norm_num at retain
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨cleanNonempty i,cleanSimple i⟩,allowed,retain,upper,caps⟩

namespace SourceAudit

/-- After opposite pruning, a genuine directed triangle can remain with no
selected row needed for either interval obstruction. -/
theorem benignHalfSixSharedRowPaths_interval_row_cover_gap :
    let pruned := removeOppositeIntersections benignHalfSixSharedRowPaths
    HalfSixIntervalTriangleRowCover pruned ∅ ∧ Nonempty (DirectedRowTriangle pruned) := by
  have simple : ∀ i, (benignHalfSixSharedRowPaths i).Nodup := by decide
  have noOpposite : ∀ i j : Fin 5, j < i → ∀ x y : Fin 6,
      Before benignHalfSixSharedRowPaths i x y → ¬Before benignHalfSixSharedRowPaths j y x := by
    unfold SourceAudit.BeforeIn
    decide
  have unchanged : removeOppositeIntersections benignHalfSixSharedRowPaths = benignHalfSixSharedRowPaths := by
    funext i
    refine (removeOppositeIntersections_sublist _ i).eq_of_length_le ((simple i).length_le_of_subset ?_)
    intro v onRow
    refine (removeOppositeIntersections_mem _ _ _).mpr ⟨onRow,?_⟩
    rintro ⟨j,earlier,u,outgoing,incoming⟩
    exact noOpposite i j earlier v u outgoing (removeOppositeIntersections_before simple incoming)
  dsimp only
  rw [unchanged]
  have safe := benignHalfSixSharedRowPaths_interval_safe
  constructor
  · exact ⟨fun v pattern backwards => (not_lt_of_ge (safe.1 v pattern) backwards).elim,
      fun b cycle j obstruction => (safe.2 b cycle j obstruction).elim⟩
  · by_contra! empty
    exact benignHalfSixSharedRowPaths_not_row_separated fun _ cycle _ => (empty.false cycle).elim

end SourceAudit

/-- An interval row cover pays for the original-average caps when its tail
cost fits either dense support budget. -/
theorem regularization_list_frozen_half_six_of_pruned_interval_row_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (selected : Finset (Fin p))
    (cover : HalfSixIntervalTriangleRowCover (removeOppositeIntersections paths) selected)
    (budget : let M := ∑ i, (paths i).length
      let C := ∑ i ∈ selected, ((removeOppositeIntersections paths i).length-1)
      let q₀ := (nonemptyTriangleRepairRows paths).card
      M+24*C≤12*q₀ ∨ (2*q₀≤p ∧ 12*C≤M+6*q₀))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let q₀ := (nonemptyTriangleRepairRows paths).card
  let pruned := removeOppositeIntersections paths
  let C := ∑ i ∈ selected, ((pruned i).length-1)
  have toOriginal (i : Fin p) := removeOppositeIntersections_sublist paths i
  have prunedSimple (i : Fin p) := (toOriginal i).nodup (simple i)
  obtain ⟨deleted,safe,cost⟩ := exists_interval_triangle_erasure_of_row_cover pruned prunedSimple selected cover
  let kept := erasePieceIncidences pruned deleted
  have toPruned (i : Fin p) := erasePieceIncidences_sublist pruned deleted i
  have sub (i : Fin p) : (kept i).Sublist (paths i) := (toPruned i).trans (toOriginal i)
  have unique {a b x y} (different : a≠b) (xa : x∈kept a) (xb : x∈kept b) (ya : y∈kept a) (yb : y∈kept b) : x=y :=
    removeOppositeIntersections_unique simple free (by decide) different
      ((toPruned a).subset xa) ((toPruned b).subset xb) ((toPruned a).subset ya) ((toPruned b).subset yb)
  have occupiedCost : (pieceIncidences pruned univ ∩ deleted).card ≤ C :=
    (card_le_card inter_subset_right).trans_eq cost
  have mass : (∑ i, (kept i).length)+(pieceIncidences pruned univ ∩ deleted).card =
      ∑ i, (pruned i).length := erasePieceIncidences_mass_add_loss prunedSimple univ deleted
  have prunedMass : M+q₀≤2*(∑ i, (pruned i).length) :=
    removeOppositeIntersections_mass_with_nonempty_paths simple free (by decide)
  refine regularization_list_frozen_half_six_of_interval_repair_support paths kept simple free sub
    (fun {_ _ _ _} => unique) safe hn hp dense long ?_
  change 13*M≤24*(∑ i, (kept i).length) ∨
    (2*(nonemptyTriangleRepairRows kept).card≤p ∧ 5*M≤12*(∑ i, (kept i).length))
  change M+24*C≤12*q₀ ∨ (2*q₀≤p ∧ 12*C≤M+6*q₀) at budget
  rcases budget with enough | ⟨few, enough⟩
  · exact Or.inl (by omega)
  · have active : (nonemptyTriangleRepairRows kept).card≤q₀ := by
      apply card_le_card
      intro i live
      simp only [nonemptyTriangleRepairRows,mem_filter,mem_univ,true_and] at live ⊢
      intro empty
      exact live (List.sublist_nil.mp (empty ▸ sub i))
    exact Or.inr ⟨by omega,by omega⟩

/-- The original-average interval row cover also gives distinct nonempty
output for distinct nonempty input. -/
theorem regularization_literal_frozen_half_six_of_pruned_interval_row_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i≠[])
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6) (selected : Finset (Fin p))
    (cover : HalfSixIntervalTriangleRowCover (removeOppositeIntersections paths) selected)
    (budget : (∑ i, (paths i).length) + 24*(∑ i ∈ selected, ((removeOppositeIntersections paths i).length-1)) ≤ 12*p)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  have allActive : (nonemptyTriangleRepairRows paths).card=p := by simp [nonemptyTriangleRepairRows,nonempty]
  obtain ⟨v,vFit,q,qFit,clean,injective,live,valid,allowed,retain,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 288)
      paths distinct nonempty simple free (by decide) hn hp dense (by decide) (fun long =>
        regularization_list_frozen_half_six_of_pruned_interval_row_cover paths simple free selected cover
          (Or.inl (by rwa [allActive])) hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,valid i⟩,allowed,retain,upper,caps⟩

/-- A backward terminal pattern must use a width-one row. A return
interval can also use width three on its shared comparison row. -/
def HalfSixIntervalPrefixWidths {n p : ℕ} (paths : Fin p → List (Fin n)) (width : Fin p → ℕ) : Prop :=
  (∀ v (pattern : HalfSixTerminalPattern paths v), pattern.cycle 2 < pattern.cycle 0 →
    ∃ i, width i ≤ 1 ∧ (pattern.triangle.UsesRow i ∨ ∃ j, pattern.cycle j = i)) ∧
  (∀ (b : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths) (j : Fin 3),
    b.UsesReturnInterval (cycle.row j) (cycle.vertex j) (cycle.vertex (j+1)) →
    width (cycle.row j) ≤ 3 ∨ ∃ i, width i ≤ 1 ∧ (b.UsesRow i ∨ ∃ k, cycle.row k = i))

/-- The prescribed prefixes eliminate every obstruction to the half-six interval split. -/
theorem halfSixIntervalTrianglesSafe_of_prefix_widths {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (width : Fin p → ℕ) (cover : HalfSixIntervalPrefixWidths paths width) :
    HalfSixIntervalTrianglesSafe (fun i => (paths i).take (width i)) := by
  let kept (i : Fin p) := (paths i).take (width i)
  have lift {i x y} (step : Before kept i x y) : Before paths i x y :=
    listBefore_of_sublist (simple i) (List.take_sublist _ _) step
  let oldBridge (b : Bridge (Before kept) 1) := b.mapPaths id Function.injective_id (fun _ _ _ step => lift step)
  let oldCycle (c : DirectedRowTriangle kept) : DirectedRowTriangle paths :=
    ⟨c.row,c.distinctRows,c.vertex,fun i => lift (c.step i)⟩
  have noStep {i x y} (widthOne : width i ≤ 1) (step : Before kept i x y) : False := by
    have bound := List.idxOf_lt_length_of_mem step.2.1
    have widthBound : (kept i).length ≤ width i := List.length_take.trans_le (Nat.min_le_left _ _)
    have forward := step.2.2
    omega
  have noSelectedComparison (b : Bridge (Before kept) 1) (cycle : DirectedRowTriangle kept)
      (chosen : ∃ i, width i ≤ 1 ∧ ((oldBridge b).UsesRow i ∨ ∃ j, (oldCycle cycle).row j = i)) : False := by
    rcases chosen with ⟨i,short,(river | ⟨j,arc⟩) | ⟨j,row⟩⟩
    · exact noStep (river ▸ short) b.riverStep
    · exact noStep (arc ▸ short) (b.arcStep j)
    · exact noStep (row ▸ short) (cycle.step j)
  constructor
  · intro v pattern
    by_contra! backward
    let original : HalfSixTerminalPattern paths v :=
      { pattern with triangle := oldBridge pattern.triangle
                     outStep := lift pattern.outStep
                     middleStep := lift pattern.middleStep
                     inStep := lift pattern.inStep }
    exact noSelectedComparison pattern.triangle (DirectedRowTriangle.ofTerminalPattern pattern)
      (cover.1 v original backward)
  · intro b cycle j obstruction
    have original : (oldBridge b).UsesReturnInterval ((oldCycle cycle).row j)
        ((oldCycle cycle).vertex j) ((oldCycle cycle).vertex (j+1)) := by
      rcases obstruction with ⟨i,owned,left,right⟩ | ⟨owned,first,middle,last⟩
      · exact Or.inl ⟨i,owned,lift left,lift right⟩
      · exact Or.inr ⟨owned,lift first,lift middle,lift last⟩
    rcases cover.2 (oldBridge b) (oldCycle cycle) j original with short | chosen
    · have noFour {i x y z w} (widthThree : width i ≤ 3)
          (first : Before kept i x y) (middle : Before kept i y z) (last : Before kept i z w) : False := by
        have a := first.2.2
        have c := middle.2.2
        have d := last.2.2
        have fit := List.idxOf_lt_length_of_mem last.2.1
        have widthBound : (kept i).length ≤ width i := List.length_take.trans_le (Nat.min_le_left _ _)
        omega
      rcases obstruction with ⟨i,owned,left,right⟩ | ⟨_,first,middle,last⟩
      · exact noFour short left (owned ▸ b.arcStep i) right
      · exact noFour short first middle last
    · exact noSelectedComparison b cycle chosen

/-- The charged prefix erasure gives an output-average witness from any
retained fraction certified after opposite pruning. -/
theorem regularization_list_output_average_half_six_of_pruned_prefix_widths {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (width : Fin p → ℕ)
    (cover : HalfSixIntervalPrefixWidths (removeOppositeIntersections paths) width)
    (charge : let M := ∑ i, (paths i).length
      let pruned := removeOppositeIntersections paths
      M+r*(∑ i, ((pruned i).length-width i))≤r*(∑ i, (pruned i).length))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(392*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  let pruned := removeOppositeIntersections paths
  have prunedSimple (i : Fin p) := (removeOppositeIntersections_sublist paths i).nodup (simple i)
  obtain ⟨deleted,retained,cost⟩ := exists_prefix_erasure_of_widths pruned prunedSimple width
  have safe : HalfSixIntervalTrianglesSafe (erasePieceIncidences pruned deleted) := by
    rw [funext retained]
    exact halfSixIntervalTrianglesSafe_of_prefix_widths pruned prunedSimple width cover
  have charged : (pieceIncidences pruned univ ∩ deleted).card ≤ ∑ i, ((pruned i).length-width i) :=
    (card_le_card inter_subset_right).trans_eq cost
  exact regularization_list_output_average_half_six_of_interval_safe_pruned_erasure paths simple free
    hn hp dense long deleted safe ((Nat.add_le_add_left (Nat.mul_le_mul_left r charged) _).trans charge)

/-- The same prefix certificate gives distinct nonempty output from distinct nonempty input. -/
theorem regularization_literal_output_average_half_six_of_pruned_prefix_widths {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i≠[])
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6) (width : Fin p → ℕ)
    (cover : HalfSixIntervalPrefixWidths (removeOppositeIntersections paths) width)
    (charge : let M := ∑ i, (paths i).length
      let pruned := removeOppositeIntersections paths
      M+r*(∑ i, ((pruned i).length-width i))≤r*(∑ i, (pruned i).length))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(7056*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,valid,allowed,retain,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (retention := 392*r)
      paths distinct nonempty simple free (by decide) hn hp dense (fun long =>
        regularization_list_output_average_half_six_of_pruned_prefix_widths paths simple free width cover
          charge hn hp dense long)
  rw [show 18*(392*r)=7056*r by ring] at retain
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,valid i⟩,allowed,retain,upper,caps⟩

namespace SourceAudit

private def prefixIntervalExample (i : Fin 5) : List (Fin 10) :=
  ![[0,4,6],[2,4,7],[1,0,2,3],[3,5,8],[5,1,9]] i

set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 6000000 in
private theorem prefixIntervalExample_halfFree (cutoff : ℕ) : HalfBridgeFree (Before prefixIntervalExample) cutoff := by
  have endRows : ∀ (r a : Fin 5) (x y v : Fin 10), a < r →
      Before prefixIntervalExample r x v → Before prefixIntervalExample a y v →
      r=1 ∧ a=0 ∧ x=2 ∧ y=0 := by
    unfold BeforeIn
    decide +kernel
  have startRow : ∀ (a : Fin 5) (v : Fin 10), a ≠ 1 → Before prefixIntervalExample a 2 v → a=2 := by
    unfold BeforeIn
    decide +kernel
  have nextToLastRow : ∀ (a : Fin 5) (v : Fin 10), Before prefixIntervalExample a v 0 → a=2 := by
    unfold BeforeIn
    decide +kernel
  intro d _ b earlier
  have finish := b.arcStep (Fin.last d)
  rw [Fin.succ_last] at finish
  obtain ⟨river,last,start,beforeEnd⟩ := endRows _ _ _ _ _ earlier b.riverStep finish
  have first := startRow _ _ (river ▸ (b.river_ne_arc 0).symm) (start ▸ b.arcStep 0)
  have positive : 0<d := by
    by_contra! zero
    have only : Fin.last d=0 := Fin.ext (by simp; omega)
    rw [only,first] at last
    exact (by decide : (2 : Fin 5) ≠ 0) last
  let penultimate : Fin (d+1) := ⟨d-1,by omega⟩
  have endsHere : penultimate.succ=(Fin.last d).castSucc := Fin.ext (by simp [penultimate]; omega)
  have penStep := b.arcStep penultimate
  rw [endsHere,beforeEnd] at penStep
  have penRow := nextToLastRow _ _ penStep
  have same : penultimate=0 := b.distinctArcs (penRow.trans first.symm)
  rw [same,first,Fin.castSucc_zero,start] at penStep
  exact (by unfold BeforeIn; decide : ¬Before prefixIntervalExample 2 2 0) penStep

/-- The width-three rule can trim one incidence where every tail-cover
choice trims at least two, even with half exclusion at all sizes. -/
theorem prefixIntervalExample_charge_gap :
    ∃ paths : Fin 5 → List (Fin 10), (∀ i, (paths i).Nodup) ∧
      (∀ cutoff, HalfBridgeFree (Before paths) cutoff) ∧ removeOppositeIntersections paths = paths ∧
      HalfSixIntervalPrefixWidths paths (fun _ => 3) ∧ (∑ i, ((paths i).length-3))=1 ∧
      ∀ selected, HalfSixIntervalTriangleRowCover paths selected →
        2≤∑ i ∈ selected, ((paths i).length-1) := by
  have simple : ∀ i, (prefixIntervalExample i).Nodup := by decide
  have noOpposite : ∀ (i j : Fin 5), j < i → ∀ x y : Fin 10,
      Before prefixIntervalExample i x y → ¬Before prefixIntervalExample j y x := by
    unfold BeforeIn
    decide +kernel
  have unchanged : removeOppositeIntersections prefixIntervalExample = prefixIntervalExample := by
    funext i
    refine (removeOppositeIntersections_sublist _ i).eq_of_length_le ((simple i).length_le_of_subset ?_)
    intro v onRow
    refine (removeOppositeIntersections_mem _ _ _).mpr ⟨onRow,?_⟩
    rintro ⟨j,earlier,u,outgoing,incoming⟩
    exact noOpposite i j earlier v u outgoing (removeOppositeIntersections_before simple incoming)
  refine ⟨prefixIntervalExample,simple,prefixIntervalExample_halfFree,unchanged,⟨?_,?_⟩,by decide,?_⟩
  · intro _ pattern _
    let cycleRows := univ.image pattern.cycle
    let bridgeArcs := univ.image pattern.triangle.arc
    have cycleCount : cycleRows.card=3 := by
      simp [cycleRows,card_image_of_injective _ pattern.distinctCycleRows]
    have arcCount : bridgeArcs.card=2 := by
      simp [bridgeArcs,card_image_of_injective _ pattern.triangle.distinctArcs]
    have separate : Disjoint cycleRows bridgeArcs := disjoint_left.mpr fun _ inCycle inBridge => by
      obtain ⟨i,_,equal⟩ := mem_image.mp inCycle
      obtain ⟨j,_,equal'⟩ := mem_image.mp inBridge
      exact pattern.arc_ne_cycle j i (equal'.trans equal.symm)
    have riverOutside : pattern.triangle.river ∉ cycleRows ∪ bridgeArcs := by
      intro member
      rcases mem_union.mp member with onCycle | onBridge
      · obtain ⟨i,_,eq⟩ := mem_image.mp onCycle
        exact pattern.river_ne_cycle i eq.symm
      · obtain ⟨i,_,eq⟩ := mem_image.mp onBridge
        exact pattern.triangle.river_ne_arc i eq.symm
    have room := card_le_univ (insert pattern.triangle.river (cycleRows ∪ bridgeArcs))
    rw [card_insert_of_notMem riverOutside,card_union_of_disjoint separate,cycleCount,arcCount] at room
    simp at room
  · exact fun _ _ _ _ => Or.inl (Nat.le_refl _)
  · intro selected cover
    have first : Before prefixIntervalExample 2 0 2 := by unfold BeforeIn; decide
    have second : Before prefixIntervalExample 1 2 4 := by unfold BeforeIn; decide
    have river : Before prefixIntervalExample 0 0 4 := by unfold BeforeIn; decide
    let bridge := threeListBridge (by decide) (by decide) (by decide) first second river
    let cycle : DirectedRowTriangle prefixIntervalExample := DirectedRowTriangle.ofSteps
      (a := 2) (b := 3) (c := 4) (x := 1) (y := 3) (z := 5) (by decide) (by decide) (by decide)
      (by unfold BeforeIn; decide) (by unfold BeforeIn; decide) (by unfold BeforeIn; decide)
    have obstruction : bridge.UsesReturnInterval (cycle.row 0) (cycle.vertex 0) (cycle.vertex (0+1)) :=
      Or.inl ⟨0,rfl,by change Before prefixIntervalExample 2 1 0; unfold BeforeIn; decide,
        by change Before prefixIntervalExample 2 2 3; unfold BeforeIn; decide⟩
    obtain ⟨i,chosen,_⟩ := cover.2 bridge cycle 0 obstruction
    have lower : ∀ j, 2≤(prefixIntervalExample j).length-1 := by decide
    exact (lower i).trans (single_le_sum (f := fun j => (prefixIntervalExample j).length-1)
      (fun _ _ => Nat.zero_le _) chosen)

end SourceAudit

end OnlineReachabilityPreservers
