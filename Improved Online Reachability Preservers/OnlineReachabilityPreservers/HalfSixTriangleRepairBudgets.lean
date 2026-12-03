import OnlineReachabilityPreservers.FrozenMatchedPartners
import OnlineReachabilityPreservers.HalfSixTriangleRepair

/-! A smaller row support can pay for larger deletions in half-six triangle repair. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- The row labels that still carry an incidence after the repair. -/
def nonemptyTriangleRepairRows {V : Type*} {p : ℕ} (kept : Fin p → List V) : Finset (Fin p) :=
  univ.filter fun i => kept i≠[]

private theorem nonemptyTriangleRepairRows_mass {V : Type*} {p : ℕ} (kept : Fin p → List V) :
    (∑ i : nonemptyTriangleRepairRows kept, (kept i.val).length)=∑ i, (kept i).length := by
  rw [(nonemptyTriangleRepairRows kept).sum_coe_sort (fun i => (kept i).length)]
  unfold nonemptyTriangleRepairRows
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases nonempty : kept i≠[]
  · simp [nonempty]
  · have empty : kept i=[] := not_ne_iff.mp nonempty
    simp [empty]

/-- An interval-safe repaired sublist family can pay for the original
caps by keeping thirteen twenty-fourths of the mass, or by keeping
five twelfths in at most half the original row budget. -/
theorem regularization_list_frozen_half_six_of_interval_repair_support {n p : ℕ}
    (paths kept : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (sub : ∀ i, (kept i).Sublist (paths i))
    (unique : ∀ {a b x y}, a≠b → x∈kept a → x∈kept b → y∈kept a → y∈kept b → x=y)
    (safe : HalfSixIntervalTrianglesSafe kept)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (retained : let M := ∑ i, (paths i).length
      let K := ∑ i, (kept i).length
      13*M≤24*K ∨ (2*(nonemptyTriangleRepairRows kept).card≤p ∧ 5*M≤12*K)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤288*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows := by
  let M := ∑ i, (paths i).length
  by_cases low : M≤8*max n p
  · obtain ⟨v,vFit,q,qFit,rows,rowsSimple,full,lower,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,rows,rowsSimple,full.halfFree,by omega,upper,caps⟩
  let live := nonemptyTriangleRepairRows kept
  let active (i : live) := kept i.val
  have activeSimple (i : live) : (active i).Nodup := (sub i.val).nodup (simple i.val)
  have activeFree : HalfBridgeFree (Before active) 6 := by
    intro k size bridge earlier
    exact free size (bridge.mapPaths Subtype.val Subtype.val_injective
      (fun i _ _ h => listBefore_of_sublist (simple i.val) (sub i.val) h)) earlier
  have activeUnique {a b : live} {x y} (different : a≠b)
      (xa : x∈active a) (xb : x∈active b) (ya : y∈active a) (yb : y∈active b) : x=y :=
    unique (fun equal => different (Subtype.ext equal)) xa xb ya yb
  have activeSafe : HalfSixIntervalTrianglesSafe active :=
    safe.of_projection (OrderEmbedding.subtype (fun i => i∈live)) id (fun {_ _ _} h => h)
  have activeMass : (∑ i : live, (active i).length)=∑ i, (kept i).length :=
    nonemptyTriangleRepairRows_mass kept
  have upper : (∑ i : live, (active i).length)≤M :=
    activeMass.le.trans (sum_le_sum fun i _ => (sub i).length_le)
  have vertexRoom : 8*n≤M := by have bound := le_max_left n p; omega
  have rowRoom : 8*p≤M := by have bound := le_max_right n p; omega
  have rowsFit : Fintype.card live≤p := by simpa only [Fintype.card_coe,Fintype.card_fin] using card_le_univ live
  have widths := listRegularizedPaths_halfFree_six_of_triangle_intervals activeSimple activeFree
    (fun {_ _ _ _} => activeUnique) activeSafe (4*M/n) (4*M/p)
  exact regularization_list_frozen_after_dense_width_trims (half := true) (k := 6)
    active activeSimple widths hn hp vertexRoom rowRoom (by simp) rowsFit upper
    (by rw [activeMass,Fintype.card_coe]; exact retained)

/-- Full separation of triangles also suffices for the two support tests. -/
theorem regularization_list_frozen_half_six_of_triangle_repair_support {n p : ℕ}
    (paths kept : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (sub : ∀ i, (kept i).Sublist (paths i))
    (unique : ∀ {a b x y}, a≠b → x∈kept a → x∈kept b → y∈kept a → y∈kept b → x=y)
    (safe : FullThreeTerminalsAndRowsAvoidDirectedTriangles kept)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (retained : let M := ∑ i, (paths i).length
      let K := ∑ i, (kept i).length
      13*M≤24*K ∨ (2*(nonemptyTriangleRepairRows kept).card≤p ∧ 5*M≤12*K)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤288*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows :=
  regularization_list_frozen_half_six_of_interval_repair_support paths kept simple free sub
    (fun {_ _ _ _} => unique) safe.arrivalTrianglesSafe.intervalTrianglesSafe hn hp dense long retained

/-- Check the exact triangular deletion charge and the number of rows
that retain at least one incidence. -/
def halfSixTriangleRepairFitsOriginalSupports {n p : ℕ} (paths : Fin p → List (Fin n)) : Prop :=
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  let K := ∑ i, (pruned i).length
  let C := fullThreeTriangleOverlapCharge pruned
  let kept := omitFullThreeTriangleOverlaps pruned
  13*M+24*C≤24*K ∨ (2*(nonemptyTriangleRepairRows kept).card≤p ∧ 5*M+12*C≤12*K)

/-- The two charge tests give an indexed half-six witness with both
original budgets and all four original-average caps. -/
theorem regularization_list_frozen_half_six_of_triangle_repair_support_charge {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (charge : halfSixTriangleRepairFitsOriginalSupports paths) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤288*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows := by
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  let kept := omitFullThreeTriangleOverlaps pruned
  let C := fullThreeTriangleOverlapCharge pruned
  let K := ∑ i, (pruned i).length
  have prunedSimple (i : Fin p) : (pruned i).Nodup :=
    (removeOppositeIntersections_sublist paths i).nodup (simple i)
  have mass : (∑ i, (kept i).length)+C=K :=
    omitFullThreeTriangleOverlaps_mass pruned prunedSimple
  have toPruned (i : Fin p) : (kept i).Sublist (pruned i) := omitFullThreeTriangleOverlaps_sublist pruned i
  have uniq {a b x y} (different : a≠b) (xa : x∈kept a) (xb : x∈kept b) (ya : y∈kept a) (yb : y∈kept b) : x=y :=
    removeOppositeIntersections_unique simple free (by decide) different
      ((toPruned a).subset xa) ((toPruned b).subset xb) ((toPruned a).subset ya) ((toPruned b).subset yb)
  refine regularization_list_frozen_half_six_of_triangle_repair_support paths kept simple free
    (fun i => (toPruned i).trans (removeOppositeIntersections_sublist paths i))
    (fun {_ _ _ _} => uniq) (omitFullThreeTriangleOverlaps_avoids pruned prunedSimple) hn hp dense long ?_
  change 13*M+24*C≤24*K ∨ (2*(nonemptyTriangleRepairRows kept).card≤p ∧ 5*M+12*C≤12*K) at charge
  change 13*M≤24*(∑ i, (kept i).length) ∨
    (2*(nonemptyTriangleRepairRows kept).card≤p ∧ 5*M≤12*(∑ i, (kept i).length))
  rcases charge with first | ⟨few,second⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨few,by omega⟩

/-- The same support and charge tests give a distinct nonempty witness
from distinct nonempty simple input rows. -/
theorem regularization_literal_frozen_half_six_of_triangle_repair_support_charge {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (charge : halfSixTriangleRepairFitsOriginalSupports paths) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      Function.Injective rows ∧ (∀ i, rows i≠[] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤288*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows := by
  obtain ⟨v,vFit,q,qFit,rows,oneToOne,nonempty,simple,rowsFree,retention,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_six_of_triangle_repair_support_charge paths (fun i => (valid i).2)
        free hn hp dense long charge)
  exact ⟨v,vFit,q,qFit,rows,oneToOne,fun i => ⟨nonempty i,simple i⟩,rowsFree,retention,upper,caps⟩

/-- The last-vertex credit in opposite pruning gives a sufficient
triangle-repair test from the number of nonempty original rows. -/
theorem halfSixTriangleRepairFitsOriginalSupports_of_nonempty_rows {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (budget : let M := ∑ i, (paths i).length
      let pruned := removeOppositeIntersections paths
      let C := fullThreeTriangleOverlapCharge pruned
      let q := (nonemptyTriangleRepairRows paths).card
      let kept := omitFullThreeTriangleOverlaps pruned
      M+24*C≤12*q ∨ (2*(nonemptyTriangleRepairRows kept).card≤p ∧ 12*C≤M+6*q)) :
    halfSixTriangleRepairFitsOriginalSupports paths := by
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  let K := ∑ i, (pruned i).length
  let C := fullThreeTriangleOverlapCharge pruned
  let q := (nonemptyTriangleRepairRows paths).card
  let kept := omitFullThreeTriangleOverlaps pruned
  have survives : M+q≤2*K := removeOppositeIntersections_mass_with_nonempty_paths simple free (by decide)
  change M+24*C≤12*q ∨ (2*(nonemptyTriangleRepairRows kept).card≤p ∧ 12*C≤M+6*q) at budget
  change 13*M+24*C≤24*K ∨ (2*(nonemptyTriangleRepairRows kept).card≤p ∧ 5*M+12*C≤12*K)
  rcases budget with first | ⟨few,second⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨few,by omega⟩

/-- A family with the triangle separation already present has zero
additional deletion charge. -/
theorem fullThreeTriangleOverlapCharge_eq_zero_of_avoid {I V : Type*}
    [DecidableEq V] [Fintype I] [Fintype V] {paths : I → List V}
    (avoid : FullThreeTerminalsAndRowsAvoidDirectedTriangles paths) :
    fullThreeTriangleOverlapCharge paths=0 := by
  classical
  have noSources (i : I) : fullThreeTriangleOverlapSources paths i=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v source
    obtain ⟨_ , shared,cycle,j,sameRow,sameVertex⟩ := mem_filter.mp source
    rcases shared with row | terminal
    · obtain ⟨b,uses⟩ := (mem_filter.mp row).2.1
      exact (avoid b cycle).2 j (by rw [sameRow]; exact uses)
    · obtain ⟨b,ends⟩ := (mem_filter.mp terminal).2.1
      exact (avoid b cycle).1 j (ends.trans sameVertex.symm)
  simp only [fullThreeTriangleOverlapCharge,noSources,card_empty,sum_const_zero]

/-- When the pruned rows already satisfy the triangle condition,
mean length at most twelve on the nonempty original rows suffices
for all four original-average caps. -/
theorem regularization_list_frozen_half_six_of_pruned_triangles_and_many_rows {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (avoid : FullThreeTerminalsAndRowsAvoidDirectedTriangles (removeOppositeIntersections paths))
    (many : (∑ i, (paths i).length)≤12*(nonemptyTriangleRepairRows paths).card) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤288*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows := by
  apply regularization_list_frozen_half_six_of_triangle_repair_support_charge paths simple free hn hp dense long
  apply halfSixTriangleRepairFitsOriginalSupports_of_nonempty_rows paths simple free
  left
  simpa only [fullThreeTriangleOverlapCharge_eq_zero_of_avoid avoid,mul_zero,add_zero] using many

/-- For distinct nonempty input rows, the same mean-length and triangle
conditions give a distinct nonempty frozen witness. -/
theorem regularization_literal_frozen_half_six_of_pruned_triangles_and_many_rows {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (avoid : FullThreeTerminalsAndRowsAvoidDirectedTriangles (removeOppositeIntersections paths))
    (many : (∑ i, (paths i).length)≤12*p) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      Function.Injective rows ∧ (∀ i, rows i≠[] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤288*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows := by
  have count : (nonemptyTriangleRepairRows paths).card=p := by simp [nonemptyTriangleRepairRows,fun i => (valid i).1]
  obtain ⟨v,vFit,q,qFit,rows,oneToOne,nonempty,simple,rowsFree,retention,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_six_of_pruned_triangles_and_many_rows paths (fun i => (valid i).2)
        free hn hp dense long avoid (by rwa [count]))
  exact ⟨v,vFit,q,qFit,rows,oneToOne,fun i => ⟨nonempty i,simple i⟩,rowsFree,retention,upper,caps⟩

/-- A charged source has a strict successor in its row, so the last
vertex of each simple nonempty row survives the triangle repair. -/
theorem omitFullThreeTriangleOverlaps_getLast_mem {I V : Type*}
    [DecidableEq V] [Fintype I] [Fintype V] {paths : I → List V} {i : I}
    (simple : (paths i).Nodup) (present : paths i≠[]) :
    (paths i).getLast present∈omitFullThreeTriangleOverlaps paths i := by
  classical
  let last := (paths i).getLast present
  have notCharged : last∉fullThreeTriangleOverlapSources paths i := by
    intro charged
    obtain ⟨cycle,j,sameRow,sameVertex⟩ := (mem_filter.mp charged).2.2
    have step : Before paths i last (cycle.vertex (j+1)) := by
      rw [← sameRow,← sameVertex]
      exact cycle.step j
    have lastPosition : (paths i).idxOf last=(paths i).length-1 := by
      simp only [last,List.getLast_eq_getElem,simple.idxOf_getElem]
    have earlier := step.2.2
    rw [lastPosition] at earlier
    have beforeEnd := List.idxOf_lt_length_of_mem step.2.1
    omega
  change last∈(paths i).filter _
  exact List.mem_filter.mpr ⟨List.getLast_mem present,decide_eq_true_eq.mpr notCharged⟩

/-- The two canonical deletion steps preserve every nonempty row label. -/
theorem nonemptyTriangleRepairRows_after_pruning_and_repair {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) :
    nonemptyTriangleRepairRows (omitFullThreeTriangleOverlaps (removeOppositeIntersections paths))=
      nonemptyTriangleRepairRows paths := by
  ext i
  simp only [nonemptyTriangleRepairRows,mem_filter,mem_univ,true_and]
  constructor
  · intro remains empty
    apply remains
    have sub := (omitFullThreeTriangleOverlaps_sublist (removeOppositeIntersections paths) i).trans
      (removeOppositeIntersections_sublist paths i)
    rw [empty] at sub
    exact List.sublist_nil.mp sub
  · intro present
    have next := List.ne_nil_of_mem (removeOppositeIntersections_getLast_mem simple i present)
    have nextSimple := (removeOppositeIntersections_sublist paths i).nodup (simple i)
    exact List.ne_nil_of_mem (omitFullThreeTriangleOverlaps_getLast_mem nextSimple next)

/-- For nonempty simple input rows, the canonical charge test uses the
mass bound with the original row count. A supplied repair may reduce that count. -/
theorem halfSixTriangleRepairFitsOriginalSupports_iff_of_nonempty {n p : ℕ}
    (paths : Fin p → List (Fin n)) (hp : 0<p)
    (simple : ∀ i, (paths i).Nodup) (present : ∀ i, paths i≠[]) :
    halfSixTriangleRepairFitsOriginalSupports paths ↔
      let pruned := removeOppositeIntersections paths
      13*(∑ i, (paths i).length)+24*fullThreeTriangleOverlapCharge pruned≤24*(∑ i, (pruned i).length) := by
  have initial : (nonemptyTriangleRepairRows paths).card=p := by simp [nonemptyTriangleRepairRows,present]
  have impossible : ¬2*p≤p := by omega
  simp only [halfSixTriangleRepairFitsOriginalSupports,
    nonemptyTriangleRepairRows_after_pruning_and_repair paths simple,initial,impossible,false_and,or_false]

/-- A supplied sublist repair can use the smaller row-support test even
when the original and final literal families use distinct nonempty rows. -/
theorem regularization_literal_frozen_half_six_of_triangle_repair_support {n p : ℕ}
    (paths kept : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (sub : ∀ i, (kept i).Sublist (paths i))
    (unique : ∀ {a b x y}, a≠b → x∈kept a → x∈kept b → y∈kept a → y∈kept b → x=y)
    (safe : FullThreeTerminalsAndRowsAvoidDirectedTriangles kept)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (retained : let M := ∑ i, (paths i).length
      let K := ∑ i, (kept i).length
      13*M≤24*K ∨ (2*(nonemptyTriangleRepairRows kept).card≤p ∧ 5*M≤12*K)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      Function.Injective rows ∧ (∀ i, rows i≠[] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤288*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows := by
  obtain ⟨v,vFit,q,qFit,rows,oneToOne,nonempty,simple,rowsFree,retention,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_six_of_triangle_repair_support paths kept (fun i => (valid i).2)
        free sub (fun {_ _ _ _} => unique) safe hn hp dense long retained)
  exact ⟨v,vFit,q,qFit,rows,oneToOne,fun i => ⟨nonempty i,simple i⟩,rowsFree,retention,upper,caps⟩

end OnlineReachabilityPreservers
