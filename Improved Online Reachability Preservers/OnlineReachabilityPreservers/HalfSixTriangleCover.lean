import OnlineReachabilityPreservers.FrozenHalfFourConflicts
import OnlineReachabilityPreservers.HalfSixTriangleVertexBudgets
import OnlineReachabilityPreservers.LocalSourceCounting

/-! Repair mixed triangle motifs by deleting any of their incidences. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Every comparison of the bridge keeps both endpoint incidences. -/
def Bridge.AvoidsDeletedIncidences {I V : Type*} {before : I → V → V → Prop} {k : ℕ}
    (b : Bridge before k) (deleted : Finset (I×V)) : Prop :=
  ((b.river,b.vertex 0)∉deleted ∧ (b.river,b.vertex (Fin.last (k+1)))∉deleted) ∧
    ∀ i, (b.arc i,b.vertex i.castSucc)∉deleted ∧ (b.arc i,b.vertex i.succ)∉deleted

/-- Every comparison of the directed triangle keeps both endpoint incidences. -/
def DirectedRowTriangle.AvoidsDeletedIncidences {I V : Type*} [DecidableEq V]
    {paths : I → List V} (cycle : DirectedRowTriangle paths) (deleted : Finset (I×V)) : Prop :=
  ∀ i, (cycle.row i,cycle.vertex i)∉deleted ∧ (cycle.row i,cycle.vertex (i+1))∉deleted

/-- Every mixed terminal or row overlap loses an endpoint of some
comparison in either of its two triangles. -/
def FullThreeTriangleIncidenceCover {I V : Type*} [DecidableEq V]
    (paths : I → List V) (deleted : Finset (I×V)) : Prop :=
  ∀ (b : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths) (j : Fin 3),
    (b.vertex 2=cycle.vertex j ∨ b.UsesRow (cycle.row j)) →
    ¬(b.AvoidsDeletedIncidences deleted ∧ cycle.AvoidsDeletedIncidences deleted)

/-- The incidence test describes exactly when erasure leaves no mixed
terminal or row overlap. All comparisons with two retained endpoints
survive in a simple row, regardless of intermediate deletions. -/
theorem fullThreeTriangleIncidenceCover_iff_erase {I V : Type*} [LinearOrder V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) (deleted : Finset (I×V)) :
    FullThreeTriangleIncidenceCover paths deleted ↔
      FullThreeTerminalsAndRowsAvoidDirectedTriangles (erasePieceIncidences paths deleted) := by
  let kept := erasePieceIncidences paths deleted
  have sub := erasePieceIncidences_sublist paths deleted
  have lift {i x y} (h : Before kept i x y) : Before paths i x y :=
    listBefore_of_sublist (simple i) (sub i) h
  have survives {i x y} (h : Before paths i x y) (hx : (i,x)∉deleted) (hy : (i,y)∉deleted) :
      Before kept i x y :=
    (listBefore_sublist_iff (simple i) (sub i) (mem_erasePieceIncidences.mpr ⟨h.1,hx⟩)
      (mem_erasePieceIncidences.mpr ⟨h.2.1,hy⟩)).mpr h
  have present {i x y} (h : Before kept i x y) : (i,x)∉deleted ∧ (i,y)∉deleted :=
    ⟨(mem_erasePieceIncidences.mp h.1).2,(mem_erasePieceIncidences.mp h.2.1).2⟩
  constructor
  · intro cover b cycle
    let old := b.mapPaths id Function.injective_id (fun _ _ _ h => lift h)
    let oldCycle : DirectedRowTriangle paths := ⟨cycle.row,cycle.distinctRows,cycle.vertex,fun i => lift (cycle.step i)⟩
    have bKeeps : old.AvoidsDeletedIncidences deleted := ⟨present b.riverStep,fun i => present (b.arcStep i)⟩
    have cKeeps : oldCycle.AvoidsDeletedIncidences deleted := fun i => present (cycle.step i)
    exact ⟨fun j equal => cover old oldCycle j (Or.inl equal) ⟨bKeeps,cKeeps⟩,
      fun j belongs => cover old oldCycle j (Or.inr belongs) ⟨bKeeps,cKeeps⟩⟩
  · intro safe b cycle j overlap ⟨bKeeps,cKeeps⟩
    let new : Bridge (Before kept) 1 :=
      { b with
        riverStep := survives b.riverStep bKeeps.1.1 bKeeps.1.2
        arcStep := fun i => survives (b.arcStep i) (bKeeps.2 i).1 (bKeeps.2 i).2 }
    let newCycle : DirectedRowTriangle kept :=
      ⟨cycle.row,cycle.distinctRows,cycle.vertex,fun i => survives (cycle.step i) (cKeeps i).1 (cKeeps i).2⟩
    exact overlap.elim ((safe new newCycle).1 j) ((safe new newCycle).2 j)

/-- Use every source incidence selected by the canonical triangle repair. -/
noncomputable def fullThreeTriangleSourceCover {I V : Type*} [DecidableEq V] [Fintype I] [Fintype V]
    (paths : I → List V) : Finset (I×V) := by
  classical
  exact univ.filter fun a => a.2∈fullThreeTriangleOverlapSources paths a.1

theorem fullThreeTriangleSourceCover_subset {I V : Type*} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
    (paths : I → List V) : fullThreeTriangleSourceCover paths⊆pieceIncidences paths univ := by
  classical
  intro a present
  exact mem_pieceIncidences.mpr ⟨mem_univ _,List.mem_toFinset.mp
    (fullThreeTriangleOverlapSources_subset paths a.1 (mem_filter.mp present).2)⟩

theorem fullThreeTriangleSourceCover_covers {I V : Type*} [DecidableEq V] [Fintype I] [Fintype V]
    (paths : I → List V) : FullThreeTriangleIncidenceCover paths (fullThreeTriangleSourceCover paths) := by
  classical
  intro b cycle j overlap ⟨_,survives⟩
  apply (survives j).1
  refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_,⟨cycle,j,rfl,rfl⟩⟩⟩
  rcases overlap with vertex | row
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _,⟨b,vertex⟩,⟨cycle,j,rfl⟩⟩)
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,⟨b,row⟩,⟨cycle,j,rfl⟩⟩)

theorem fullThreeTriangleSourceCover_card {I V : Type*} [DecidableEq V] [Fintype I] [Fintype V]
    (paths : I → List V) : (fullThreeTriangleSourceCover paths).card=fullThreeTriangleOverlapCharge paths := by
  classical
  rw [fullThreeTriangleSourceCover,card_filter]
  change (∑ a ∈ (univ : Finset I).product (univ : Finset V),
    if a.2∈fullThreeTriangleOverlapSources paths a.1 then 1 else 0)=_
  calc
    _ = ∑ i : I, ∑ v : V, (if v∈fullThreeTriangleOverlapSources paths i then 1 else 0) :=
      Finset.sum_product' _ _ (fun i v => if v∈fullThreeTriangleOverlapSources paths i then 1 else 0)
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [← card_filter]
      congr 1
      ext v
      simp

/-- There is a smallest cover supported on actual incidences, and its
size is bounded above by the canonical source-deletion charge. -/
theorem exists_minimal_fullThreeTriangleIncidenceCover {I V : Type*} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
    (paths : I → List V) :
    ∃ deleted : Finset (I×V), deleted⊆pieceIncidences paths univ ∧
      FullThreeTriangleIncidenceCover paths deleted ∧ deleted.card≤fullThreeTriangleOverlapCharge paths ∧
      ∀ other⊆pieceIncidences paths univ,
        FullThreeTriangleIncidenceCover paths other → deleted.card≤other.card := by
  classical
  let options := (pieceIncidences paths univ).powerset.filter (FullThreeTriangleIncidenceCover paths)
  have canonical : fullThreeTriangleSourceCover paths∈options :=
    mem_filter.mpr ⟨mem_powerset.mpr (fullThreeTriangleSourceCover_subset paths),fullThreeTriangleSourceCover_covers paths⟩
  obtain ⟨deleted,on,minimal⟩ := Finset.exists_min_image options Finset.card ⟨_,canonical⟩
  obtain ⟨supported,cover⟩ := mem_filter.mp on
  refine ⟨deleted,mem_powerset.mp supported,cover,?_,?_⟩
  · exact (minimal _ canonical).trans_eq (fullThreeTriangleSourceCover_card paths)
  · intro other incidences covers
    exact minimal other (mem_filter.mpr ⟨mem_powerset.mpr incidences,covers⟩)

/-- Count only erased incidences that were on the pruned rows. The
original caps follow from the total mass test, or from the smaller
mass test when either occupied support fits in half its original budget. -/
theorem regularization_list_frozen_half_six_of_triangle_incidence_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (deleted : Finset (Fin p×Fin n))
    (cover : FullThreeTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (charge : let M := ∑ i, (paths i).length
      let pruned := removeOppositeIntersections paths
      let K := ∑ i, (pruned i).length
      let C := (pieceIncidences pruned univ ∩ deleted).card
      let kept := erasePieceIncidences pruned deleted
      13*M+24*C≤24*K ∨
        ((2*(nonemptyTriangleRepairRows kept).card≤p ∨ 2*(activeListVertices kept).card≤n) ∧ 5*M+12*C≤12*K)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤288*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows := by
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  let K := ∑ i, (pruned i).length
  let C := (pieceIncidences pruned univ ∩ deleted).card
  let kept := erasePieceIncidences pruned deleted
  have prunedSimple (i : Fin p) : (pruned i).Nodup :=
    (removeOppositeIntersections_sublist paths i).nodup (simple i)
  have mass : (∑ i, (kept i).length)+C=K := erasePieceIncidences_mass_add_loss prunedSimple univ deleted
  have toPruned (i : Fin p) : (kept i).Sublist (pruned i) := erasePieceIncidences_sublist pruned deleted i
  have sub (i : Fin p) : (kept i).Sublist (paths i) := (toPruned i).trans (removeOppositeIntersections_sublist paths i)
  have unique {a b x y} (different : a≠b) (xa : x∈kept a) (xb : x∈kept b) (ya : y∈kept a) (yb : y∈kept b) : x=y :=
    removeOppositeIntersections_unique simple free (by decide) different
      ((toPruned a).subset xa) ((toPruned b).subset xb) ((toPruned a).subset ya) ((toPruned b).subset yb)
  have safe := (fullThreeTriangleIncidenceCover_iff_erase pruned prunedSimple deleted).mp cover
  change 13*M+24*C≤24*K ∨
    ((2*(nonemptyTriangleRepairRows kept).card≤p ∨ 2*(activeListVertices kept).card≤n) ∧ 5*M+12*C≤12*K) at charge
  rcases charge with paid | ⟨few,paid⟩
  · exact regularization_list_frozen_half_six_of_triangle_repair_support paths kept simple free sub
      (fun {_ _ _ _} => unique) safe hn hp dense long (Or.inl (by omega))
  have enough : 5*M≤12*(∑ i, (kept i).length) := by omega
  rcases few with rows | vertices
  · exact regularization_list_frozen_half_six_of_triangle_repair_support paths kept simple free sub
      (fun {_ _ _ _} => unique) safe hn hp dense long (Or.inr ⟨rows,enough⟩)
  · exact regularization_list_frozen_half_six_of_triangle_repair_few_vertices paths kept simple free sub
      (fun {_ _ _ _} => unique) safe hn hp dense long vertices enough

/-- The incidence-cover formulation also preserves distinct nonempty rows
in the final witness for distinct nonempty input. -/
theorem regularization_literal_frozen_half_six_of_triangle_incidence_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (deleted : Finset (Fin p×Fin n))
    (cover : FullThreeTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (charge : let M := ∑ i, (paths i).length
      let pruned := removeOppositeIntersections paths
      let K := ∑ i, (pruned i).length
      let C := (pieceIncidences pruned univ ∩ deleted).card
      let kept := erasePieceIncidences pruned deleted
      13*M+24*C≤24*K ∨
        ((2*(nonemptyTriangleRepairRows kept).card≤p ∨ 2*(activeListVertices kept).card≤n) ∧ 5*M+12*C≤12*K)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      Function.Injective rows ∧ (∀ i, rows i≠[] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤288*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows := by
  obtain ⟨v,vFit,q,qFit,rows,oneToOne,nonempty,simple,rowsFree,retention,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_six_of_triangle_incidence_cover paths (fun i => (valid i).2)
        free hn hp dense long deleted cover charge)
  exact ⟨v,vFit,q,qFit,rows,oneToOne,fun i => ⟨nonempty i,simple i⟩,rowsFree,retention,upper,caps⟩

end OnlineReachabilityPreservers
