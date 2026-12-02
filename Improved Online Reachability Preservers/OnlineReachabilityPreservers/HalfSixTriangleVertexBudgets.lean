import OnlineReachabilityPreservers.CommonPartitionCleaning
import OnlineReachabilityPreservers.FrozenVertexSupportTrimming
import OnlineReachabilityPreservers.HalfSixTriangleRepairBudgets

/-! A smaller vertex support can pay for larger deletions in half-six triangle repair. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- A supplied triangle repair on at most half the original vertex budget
can retain five twelfths of the mass and still pay the original caps. -/
theorem regularization_list_frozen_half_six_of_triangle_repair_few_vertices {n p : ℕ}
    (paths kept : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (sub : ∀ i, (kept i).Sublist (paths i))
    (unique : ∀ {a b x y}, a≠b → x∈kept a → x∈kept b → y∈kept a → y∈kept b → x=y)
    (safe : FullThreeTerminalsAndRowsAvoidDirectedTriangles kept)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (few : 2*(activeListVertices kept).card≤n)
    (retained : 5*(∑ i, (paths i).length)≤12*(∑ i, (kept i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤288*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows := by
  let M := ∑ i, (paths i).length
  by_cases low : M≤8*max n p
  · obtain ⟨v,vFit,q,qFit,rows,rowsSimple,full,lower,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,rows,rowsSimple,full.halfFree,by omega,upper,caps⟩
  let A := activeListVertices kept
  let B := activeListIndices kept
  let active := activeListPaths kept
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have keptFree : HalfBridgeFree (Before kept) 6 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  have activeSimple := activeListPaths_simple kept keptSimple
  have activeFree : HalfBridgeFree (Before active) 6 := restrictListPaths_halfFree keptSimple keptFree A B
  have activeUnique {i j : B} {x y : A} (ne : i≠j)
      (xi : x∈active i) (xj : x∈active j) (yi : y∈active i) (yj : y∈active j) : x=y :=
    restrictListPaths_unique (fun {_ _ _ _} => unique) A B ne xi xj yi yj
  have activeSafe : FullThreeTerminalsAndRowsAvoidDirectedTriangles active :=
    safe.of_projection Subtype.val Subtype.val_injective Subtype.val
      (fun {i _ _} => restrictListPaths_step (keptSimple i.val))
  have activeMass := activeListPaths_mass kept keptSimple
  have upper : (∑ i : B, (active i).length)≤M :=
    activeMass.le.trans (sum_le_sum fun i _ => (sub i).length_le)
  have vertexRoom : 8*n≤M := by have bound := le_max_left n p; omega
  have rowRoom : 8*p≤M := by have bound := le_max_right n p; omega
  have fitB : Fintype.card B≤p := by simpa only [Fintype.card_coe,Fintype.card_fin] using card_le_univ B
  have widths := listRegularizedPaths_halfFree_six_of_disjoint_triangles activeSimple activeFree
    (fun {_ _ _ _} => activeUnique) activeSafe (4*M/n) (4*M/p)
  exact regularization_list_frozen_after_dense_width_trims_of_few_vertices (half := true) (k := 6)
    active activeSimple widths hn hp vertexRoom rowRoom (by simpa only [Fintype.card_coe] using few)
    fitB upper (by rw [activeMass]; exact retained)

/-- The row-support and total-mass tests remain available. If the
canonical repair occupies at most half the original vertices, it also
suffices that the exact retained mass be at least five twelfths. -/
def halfSixTriangleRepairFitsEitherSupport {n p : ℕ} (paths : Fin p → List (Fin n)) : Prop :=
  halfSixTriangleRepairFitsOriginalSupports paths ∨
    let M := ∑ i, (paths i).length
    let pruned := removeOppositeIntersections paths
    let K := ∑ i, (pruned i).length
    let C := fullThreeTriangleOverlapCharge pruned
    let kept := omitFullThreeTriangleOverlaps pruned
    2*(activeListVertices kept).card≤n ∧ 5*M+12*C≤12*K

/-- Any of the total-mass, smaller-row-support or smaller-vertex-support
charge tests gives an indexed witness at the original caps. -/
theorem regularization_list_frozen_half_six_of_triangle_repair_either_support {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (charge : halfSixTriangleRepairFitsEitherSupport paths) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤288*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows := by
  rcases charge with earlier | ⟨few,paid⟩
  · exact regularization_list_frozen_half_six_of_triangle_repair_support_charge paths simple free hn hp dense long earlier
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  let kept := omitFullThreeTriangleOverlaps pruned
  let C := fullThreeTriangleOverlapCharge pruned
  let K := ∑ i, (pruned i).length
  have prunedSimple (i : Fin p) : (pruned i).Nodup :=
    (removeOppositeIntersections_sublist paths i).nodup (simple i)
  have mass : (∑ i, (kept i).length)+C=K := omitFullThreeTriangleOverlaps_mass pruned prunedSimple
  have toPruned (i : Fin p) : (kept i).Sublist (pruned i) := omitFullThreeTriangleOverlaps_sublist pruned i
  have unique {a b x y} (different : a≠b) (xa : x∈kept a) (xb : x∈kept b) (ya : y∈kept a) (yb : y∈kept b) : x=y :=
    removeOppositeIntersections_unique simple free (by decide) different
      ((toPruned a).subset xa) ((toPruned b).subset xb) ((toPruned a).subset ya) ((toPruned b).subset yb)
  refine regularization_list_frozen_half_six_of_triangle_repair_few_vertices paths kept simple free
    (fun i => (toPruned i).trans (removeOppositeIntersections_sublist paths i))
    (fun {_ _ _ _} => unique) (omitFullThreeTriangleOverlaps_avoids pruned prunedSimple) hn hp dense long few ?_
  change 5*M+12*C≤12*K at paid
  change 5*M≤12*(∑ i, (kept i).length)
  omega

/-- The smaller-vertex-support charge test is available for distinct
nonempty input and gives a distinct nonempty witness. -/
theorem regularization_literal_frozen_half_six_of_triangle_repair_either_support {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (charge : halfSixTriangleRepairFitsEitherSupport paths) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      Function.Injective rows ∧ (∀ i, rows i≠[] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤288*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows := by
  obtain ⟨v,vFit,q,qFit,rows,oneToOne,nonempty,simple,rowsFree,retention,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_six_of_triangle_repair_either_support paths (fun i => (valid i).2)
        free hn hp dense long charge)
  exact ⟨v,vFit,q,qFit,rows,oneToOne,fun i => ⟨nonempty i,simple i⟩,rowsFree,retention,upper,caps⟩

end OnlineReachabilityPreservers
