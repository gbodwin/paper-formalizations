import OnlineReachabilityPreservers.HalfSixIntervalSize

/-! Deleting one cell of each interval union suffices for the row split. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.IncidenceSample
open Finset ForcedTurn
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {paths : Fin p → List (Fin n)}

theorem intervalSets_hit (simple : ∀ i, (paths i).Nodup) {deleted : Finset (Fin p × Fin n)}
    (hit : ∀ e ∈ intervalSets paths, ∃ x ∈ e, x ∈ deleted) :
    FullThreeReturnIntervalsAvoidDirectedTriangles (erasePieceIncidences paths deleted) := by
  classical
  let kept := erasePieceIncidences paths deleted
  have sub := erasePieceIncidences_sublist paths deleted
  have lift {i x y} (h : Before kept i x y) : Before paths i x y :=
    listBefore_of_sublist (simple i) (sub i) h
  have present {i x y} (h : Before kept i x y) : (i,x)∉deleted ∧ (i,y)∉deleted :=
    ⟨(mem_erasePieceIncidences.mp h.1).2,(mem_erasePieceIncidences.mp h.2.1).2⟩
  let liftBridge (b : Bridge (Before kept) 1) : Bridge (Before paths) 1 :=
    b.mapPaths id Function.injective_id (fun _ _ _ step => lift step)
  let liftCycle (cycle : DirectedRowTriangle kept) : DirectedRowTriangle paths :=
    ⟨cycle.row,cycle.distinctRows,cycle.vertex,fun i => lift (cycle.step i)⟩
  have liftedBridge (b : Bridge (Before kept) 1) : (liftBridge b).AvoidsDeletedIncidences deleted :=
    ⟨present b.riverStep,fun i => present (b.arcStep i)⟩
  have liftedCycle (cycle : DirectedRowTriangle kept) : (liftCycle cycle).AvoidsDeletedIncidences deleted :=
    fun i => present (cycle.step i)
  intro b t j inside
  have useOld : (liftBridge b).UsesReturnInterval (t.row j) (t.vertex j) (t.vertex (j+1)) := by
    rcases inside with ⟨i,own,l,r⟩|⟨own,l,m,r⟩
    · exact Or.inl ⟨i,own,lift l,lift r⟩
    exact Or.inr ⟨own,lift l,lift m,lift r⟩
  obtain ⟨x,hx,on⟩ := hit (cells (liftBridge b) (liftCycle t))
    (mem_filter.mpr ⟨mem_univ _,liftBridge b,liftCycle t,j,useOld,rfl⟩)
  simp only [cells,mem_union,corners,mem_insert,mem_singleton] at hx
  obtain ⟨⟨r,s⟩,arc⟩ := liftedBridge b
  have cyc := liftedCycle t
  rcases hx with (rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl)
  exacts [(arc 0).1 on,(arc 0).2 on,(arc 1).1 on,(arc 1).2 on,s on,r on,
    (cyc 0).1 on,(cyc 0).2 on,(cyc 1).1 on,(cyc 1).2 on,(cyc 2).1 on,(cyc 2).2 on]

end OnlineReachabilityPreservers.IncidenceSample
