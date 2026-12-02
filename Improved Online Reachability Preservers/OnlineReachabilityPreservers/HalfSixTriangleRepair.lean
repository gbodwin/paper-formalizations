import OnlineReachabilityPreservers.HalfSixDisjointTriangles

/-! Remove the terminal and row overlaps that can obstruct half-six cleaning. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Vertices occurring both as a full three-bridge terminal and on a
directed triangle on three distinct rows. -/
noncomputable def fullThreeSharedTerminals {I V : Type*} [DecidableEq V] [Fintype V]
    (paths : I → List V) : Finset V := by
  classical
  exact univ.filter fun v =>
    (∃ b : Bridge (Before paths) 1, b.vertex 2=v) ∧
    ∃ (cycle : DirectedRowTriangle paths) (j : Fin 3), cycle.vertex j=v

/-- Rows supporting both a full three-bridge and a directed triangle on
three distinct rows. -/
noncomputable def fullThreeSharedRows {I V : Type*} [DecidableEq V] [Fintype I]
    (paths : I → List V) : Finset I := by
  classical
  exact univ.filter fun i =>
    (∃ b : Bridge (Before paths) 1, b.UsesRow i) ∧
    ∃ (cycle : DirectedRowTriangle paths) (j : Fin 3), cycle.row j=i

/-- Sources of comparisons on directed three-row triangles that are
shared terminals or lie on shared supporting rows. -/
noncomputable def fullThreeTriangleOverlapSources {I V : Type*}
    [DecidableEq V] [Fintype I] [Fintype V] (paths : I → List V) (i : I) : Finset V := by
  classical
  exact univ.filter fun v =>
    (i∈fullThreeSharedRows paths ∨ v∈fullThreeSharedTerminals paths) ∧
      ∃ (cycle : DirectedRowTriangle paths) (j : Fin 3), cycle.row j=i ∧ cycle.vertex j=v

theorem fullThreeTriangleOverlapSources_subset {I V : Type*}
    [DecidableEq V] [Fintype I] [Fintype V] (paths : I → List V) (i : I) :
    fullThreeTriangleOverlapSources paths i⊆(paths i).toFinset := by
  classical
  intro v present
  obtain ⟨cycle,j,sameRow,sameVertex⟩ := (mem_filter.mp present).2.2
  apply List.mem_toFinset.mpr
  rw [← sameRow,← sameVertex]
  exact (cycle.step j).1

/-- Omit the selected sources, preserving the order of every surviving
comparison. Other incidences on shared rows and at shared vertices remain. -/
noncomputable def omitFullThreeTriangleOverlaps {I V : Type*}
    [DecidableEq V] [Fintype I] [Fintype V] (paths : I → List V) (i : I) : List V :=
  (paths i).filter fun v => decide (v∉fullThreeTriangleOverlapSources paths i)

theorem omitFullThreeTriangleOverlaps_sublist {I V : Type*}
    [DecidableEq V] [Fintype I] [Fintype V] (paths : I → List V) (i : I) :
    (omitFullThreeTriangleOverlaps paths i).Sublist (paths i) := List.filter_sublist

private theorem omitFullThreeTriangleOverlaps_mem {I V : Type*}
    [DecidableEq V] [Fintype I] [Fintype V] {paths : I → List V} {i : I} {v : V} :
    v∈omitFullThreeTriangleOverlaps paths i ↔ v∈paths i ∧ v∉fullThreeTriangleOverlapSources paths i := by
  simp [omitFullThreeTriangleOverlaps]

/-- The retained rows have no full three-bridge terminal or supporting
row shared with a directed three-row triangle. -/
theorem omitFullThreeTriangleOverlaps_avoids {I V : Type*}
    [DecidableEq V] [Fintype I] [Fintype V] (paths : I → List V) (simple : ∀ i, (paths i).Nodup) :
    FullThreeTerminalsAndRowsAvoidDirectedTriangles (omitFullThreeTriangleOverlaps paths) := by
  classical
  intro bridge cycle
  have original {i x y} (h : Before (omitFullThreeTriangleOverlaps paths) i x y) : Before paths i x y :=
    listBefore_of_sublist (simple i) (omitFullThreeTriangleOverlaps_sublist paths i) h
  let oldBridge := bridge.mapPaths id Function.injective_id (fun _ _ _ h => original h)
  let oldCycle : DirectedRowTriangle paths :=
    ⟨cycle.row,cycle.distinctRows,cycle.vertex,fun j => original (cycle.step j)⟩
  have surviving (j : Fin 3) :
      cycle.vertex j∉fullThreeTriangleOverlapSources paths (cycle.row j) :=
    (omitFullThreeTriangleOverlaps_mem.mp (cycle.step j).1).2
  constructor
  · intro j same
    have shared : cycle.vertex j∈fullThreeSharedTerminals paths :=
      mem_filter.mpr ⟨mem_univ _,⟨oldBridge,same⟩,⟨oldCycle,j,rfl⟩⟩
    exact surviving j (mem_filter.mpr ⟨mem_univ _,Or.inr shared,⟨oldCycle,j,rfl,rfl⟩⟩)
  · intro j uses
    have shared : cycle.row j∈fullThreeSharedRows paths :=
      mem_filter.mpr ⟨mem_univ _,⟨oldBridge,uses⟩,⟨oldCycle,j,rfl⟩⟩
    exact surviving j (mem_filter.mpr ⟨mem_univ _,Or.inl shared,⟨oldCycle,j,rfl,rfl⟩⟩)

/-- Count each omitted row incidence once, regardless of how many
triangles require its omission. -/
noncomputable def fullThreeTriangleOverlapCharge {I V : Type*}
    [DecidableEq V] [Fintype I] [Fintype V] (paths : I → List V) : ℕ :=
  ∑ i, (fullThreeTriangleOverlapSources paths i).card

/-- The repair discards exactly the charged incidences of simple rows. -/
theorem omitFullThreeTriangleOverlaps_mass {I V : Type*}
    [DecidableEq V] [Fintype I] [Fintype V] (paths : I → List V) (simple : ∀ i, (paths i).Nodup) :
    (∑ i, (omitFullThreeTriangleOverlaps paths i).length)+fullThreeTriangleOverlapCharge paths=
      ∑ i, (paths i).length := by
  classical
  unfold fullThreeTriangleOverlapCharge
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have keptSimple := (omitFullThreeTriangleOverlaps_sublist paths i).nodup (simple i)
  have keptSet : (omitFullThreeTriangleOverlaps paths i).toFinset =
      (paths i).toFinset \ fullThreeTriangleOverlapSources paths i := by
    ext v
    simp [omitFullThreeTriangleOverlaps_mem]
  rw [← List.toFinset_card_of_nodup keptSimple,keptSet,← List.toFinset_card_of_nodup (simple i)]
  exact card_sdiff_add_card_eq_card (fullThreeTriangleOverlapSources_subset paths i)

/-- A repaired unique-intersection sublist family pays for both original
budgets and all four starting-average caps if it retains nine sixteenths. -/
theorem regularization_list_frozen_half_six_of_triangle_repair_mass {n p : ℕ}
    (paths kept : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (sub : ∀ i, (kept i).Sublist (paths i))
    (unique : ∀ {a b x y}, a≠b → x∈kept a → x∈kept b → y∈kept a → y∈kept b → x=y)
    (safe : FullThreeTerminalsAndRowsAvoidDirectedTriangles kept)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (retained : 9*(∑ i, (paths i).length)≤16*(∑ i, (kept i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤104*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows := by
  let M := ∑ i, (paths i).length
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have keptFree : HalfBridgeFree (Before kept) 6 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  have split := listRegularizedPaths_halfFree_six_of_disjoint_triangles keptSimple keptFree
    (fun {_ _ _ _} => unique) safe (4*M/n) (4*M/p)
  exact regularization_list_frozen_after_quadratic_width_trim (half := true) (k := 6)
    kept keptSimple split hn hp dense long (by simp) (by simp)
    (sum_le_sum (fun i _ => (sub i).length_le)) retained

/-- After opposite pruning, omit the selected comparison sources. If
both operations retain the prescribed mass,
half-six cleaning retains at least one 104th of the original mass. -/
theorem regularization_list_frozen_half_six_of_triangle_overlap_charge {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (charge : let pruned := removeOppositeIntersections paths
      9*(∑ i, (paths i).length)+16*fullThreeTriangleOverlapCharge pruned≤16*(∑ i, (pruned i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤104*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows := by
  let pruned := removeOppositeIntersections paths
  let kept := omitFullThreeTriangleOverlaps pruned
  have prunedSimple (i : Fin p) : (pruned i).Nodup :=
    (removeOppositeIntersections_sublist paths i).nodup (simple i)
  have retained := omitFullThreeTriangleOverlaps_mass pruned prunedSimple
  have toPruned (i : Fin p) : (kept i).Sublist (pruned i) := omitFullThreeTriangleOverlaps_sublist pruned i
  have uniq {a b x y} (different : a≠b) (xa : x∈kept a) (xb : x∈kept b) (ya : y∈kept a) (yb : y∈kept b) : x=y :=
    removeOppositeIntersections_unique simple free (by decide) different
      ((toPruned a).subset xa) ((toPruned b).subset xb) ((toPruned a).subset ya) ((toPruned b).subset yb)
  refine regularization_list_frozen_half_six_of_triangle_repair_mass paths kept simple free
    (fun i => (toPruned i).trans (removeOppositeIntersections_sublist paths i))
    (fun {_ _ _ _} => uniq) (omitFullThreeTriangleOverlaps_avoids pruned prunedSimple) hn hp dense long ?_
  change 9*(∑ i, (paths i).length)+16*fullThreeTriangleOverlapCharge pruned≤16*(∑ i, (pruned i).length) at charge
  change (∑ i, (kept i).length)+fullThreeTriangleOverlapCharge pruned=(∑ i, (pruned i).length) at retained
  omega

/-- The overlap-charge bound also gives a distinct nonempty cleaned
witness when the original input rows are distinct and nonempty. -/
theorem regularization_literal_frozen_half_six_of_triangle_overlap_charge {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (charge : let pruned := removeOppositeIntersections paths
      9*(∑ i, (paths i).length)+16*fullThreeTriangleOverlapCharge pruned≤16*(∑ i, (pruned i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      Function.Injective rows ∧ (∀ i, rows i≠[] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤104*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows := by
  obtain ⟨v,vFit,q,qFit,rows,oneToOne,nonempty,simple,rowsFree,retention,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_six_of_triangle_overlap_charge paths (fun i => (valid i).2)
        free hn hp dense long charge)
  exact ⟨v,vFit,q,qFit,rows,oneToOne,fun i => ⟨nonempty i,simple i⟩,rowsFree,retention,upper,caps⟩

end OnlineReachabilityPreservers
