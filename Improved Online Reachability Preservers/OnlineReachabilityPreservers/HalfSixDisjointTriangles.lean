import OnlineReachabilityPreservers.HalfSixTerminalRanks

/-! Half-six cleaning when original three-bridges and directed three-cycles do not intersect. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- A directed triangle formed by comparisons on three distinct rows. -/
structure DirectedRowTriangle {I V : Type*} [DecidableEq V] (paths : I → List V) where
  row : Fin 3 → I
  distinctRows : Function.Injective row
  vertex : Fin 3 → V
  step : ∀ i, Before paths (row i) (vertex i) (vertex (i+1))

private def DirectedRowTriangle.ofSteps {I V : Type*} [DecidableEq V]
    {paths : I → List V} {a b c : I} {x y z : V}
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (xy : Before paths a x y) (yz : Before paths b y z) (zx : Before paths c z x) :
    DirectedRowTriangle paths where
  row := ![a,b,c]
  distinctRows := by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp_all
  vertex := ![x,y,z]
  step i := by
    fin_cases i
    · exact xy
    · exact yz
    · exact zx

private def DirectedRowTriangle.ofTerminalPattern {I V : Type*} [LinearOrder I] [DecidableEq V]
    {paths : I → List V} {v : V} (pattern : HalfSixTerminalPattern paths v) :
    DirectedRowTriangle paths where
  row := pattern.cycle
  distinctRows := pattern.distinctCycleRows
  vertex := ![v,pattern.firstCorner,pattern.secondCorner]
  step i := by
    fin_cases i
    · exact pattern.outStep
    · exact pattern.middleStep
    · exact pattern.inStep

/-- The terminal and supporting rows of every full three-bridge avoid
every directed triangle on three distinct rows. -/
def FullThreeTerminalsAndRowsAvoidDirectedTriangles {I V : Type*} [DecidableEq V] (paths : I → List V) : Prop :=
  ∀ (bridge : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths),
    (∀ j, bridge.vertex 2≠cycle.vertex j) ∧ (∀ j, ¬bridge.UsesRow (cycle.row j))

/-- Subfamilies and projected copies inherit the disjointness condition
when row labels project injectively and comparisons project strictly. -/
theorem FullThreeTerminalsAndRowsAvoidDirectedTriangles.of_projection {I J V W : Type*} [DecidableEq V] [DecidableEq W]
    {paths : I → List V} {copies : J → List W} (disjoint : FullThreeTerminalsAndRowsAvoidDirectedTriangles paths)
    (parent : J → I) (parentInjective : Function.Injective parent) (project : W → V)
    (steps : ∀ {i x y}, Before copies i x y → Before paths (parent i) (project x) (project y)) :
    FullThreeTerminalsAndRowsAvoidDirectedTriangles copies := by
  intro b cycle
  have different : parent (b.arc 0)≠parent (b.arc 1) :=
    fun same => (by decide : (0:Fin 2)≠1) (b.distinctArcs (parentInjective same))
  let reduced := threeListBridge different (parentInjective.ne (b.river_ne_arc 0))
    (parentInjective.ne (b.river_ne_arc 1)) (steps (b.arcStep 0)) (steps (b.arcStep 1)) (steps b.riverStep)
  let projected : DirectedRowTriangle paths :=
    ⟨parent ∘ cycle.row,parentInjective.comp cycle.distinctRows,project ∘ cycle.vertex,fun i => steps (cycle.step i)⟩
  obtain ⟨vertices,rows⟩ := disjoint reduced projected
  have arcEq (i : Fin 2) : reduced.arc i=parent (b.arc i) := by fin_cases i <;> rfl
  constructor
  · intro j same
    exact vertices j (congrArg project same)
  · intro j used
    apply rows j
    rcases used with river | ⟨i,arc⟩
    · exact Or.inl (congrArg parent river)
    · exact Or.inr ⟨i,(arcEq i).trans (congrArg parent arc)⟩

/-- With unique intersections, both width splits preserve half-six
exclusion if full three-bridge terminals and rows avoid directed triangles. -/
theorem listRegularizedPaths_halfFree_six_of_disjoint_triangles {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V] {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {a b x y}, a≠b → x∈paths a → x∈paths b → y∈paths a → y∈paths b → x=y)
    (disjoint : FullThreeTerminalsAndRowsAvoidDirectedTriangles paths) (D L : ℕ) :
    HalfBridgeFree (Before (listRegularizedPaths paths D L)) 6 := by
  let copies := splitListVertices paths D
  let pieces := splitListPaths copies L
  let parent : ListBlockIndex copies L → I := Sigma.fst
  have copiedFree : HalfBridgeFree (Before copies) 6 := by
    apply splitListVertices_halfFree_six_of_terminal_arrival simple free (fun {_ _ _ _} => unique) _ D
    intro v pattern
    have noShare := (disjoint pattern.triangle (DirectedRowTriangle.ofTerminalPattern pattern)).1 0
    exact (noShare pattern.terminal).elim
  have copiedDisjoint : FullThreeTerminalsAndRowsAvoidDirectedTriangles copies :=
    disjoint.of_projection id Function.injective_id (·.fst)
      (fun {i _ _} => splitListVertices_step (simple i))
  have copiedUnique {a b x y} (different : a≠b) (xa : x∈copies a) (xb : x∈copies b)
      (ya : y∈copies a) (yb : y∈copies b) : x=y :=
    splitListVertices_unique simple (fun {_ _ _ _} => unique) different xa xb ya yb
  have step {i x y} (h : Before pieces i x y) : Before copies (parent i) x y :=
    listBefore_of_sublist (paths := fun j : ListBlockIndex copies L => copies j.fst)
      (splitListVertices_simple paths D i.fst (simple i.fst)) List.filter_sublist h
  have together {i j q x y} (_same : parent i=parent j) (different : parent i≠parent q)
      (old : Before copies (parent i) x y) (back : Before pieces q y x)
      (_left : x∈pieces i) (_right : y∈pieces j) : i=j := by
    have reverse := step back
    exact (listBefore_ne old (copiedUnique different old.1 reverse.2.1 old.2.1 reverse.1)).elim
  have noReturn : NoCrossedTwoStepReturnWithThree copies pieces parent := by
    intro i j a c x y z _ _ otherA otherC distinct _ _ reverse first last bridge
    obtain ⟨b,belongs⟩ := bridge
    let cycle := DirectedRowTriangle.ofSteps distinct otherA.symm otherC.symm (step first) (step last) reverse
    exact (copiedDisjoint b cycle).2 2 belongs
  exact copiedFree.split_list_paths_six_of_no_crossed_two_step_with_three parent
    (block_parent_mono (fun i => (copies i).toFinset) L) (fun {_ _ _} => step)
    (fun {_ _ _} => splitListPaths_disjoint) (fun {_ _ _ _ _} => together)
    (fun {_ _} => contiguousBlocks_separated) noReturn

/-- The disjointness condition gives a cleaned witness measured against
its own averages, with no restriction on the original intersections. -/
theorem regularization_list_output_average_half_six_of_disjoint_triangles {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (disjoint : FullThreeTerminalsAndRowsAvoidDirectedTriangles paths)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤392*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ listOutputAverageCaps rows := by
  refine regularization_list_output_average_of_pruned_rectangle_splits (k := 6)
    paths simple true free (by decide) ?_ hn hp dense long
  intro A B D L
  dsimp only
  intro quarterSimple quarterUnique quarterAllowed
  let kept := removeOppositeIntersections paths
  let quarter := restrictListPaths kept A B
  have keptSimple (i : Fin p) : (kept i).Nodup := (removeOppositeIntersections_sublist paths i).nodup (simple i)
  have keptDisjoint : FullThreeTerminalsAndRowsAvoidDirectedTriangles kept :=
    disjoint.of_projection id Function.injective_id id (fun {_ _ _} => removeOppositeIntersections_before simple)
  have quarterDisjoint : FullThreeTerminalsAndRowsAvoidDirectedTriangles quarter :=
    keptDisjoint.of_projection Subtype.val Subtype.val_injective Subtype.val
      (fun {i _ _} => restrictListPaths_step (keptSimple i.val))
  exact listRegularizedPaths_halfFree_six_of_disjoint_triangles quarterSimple quarterAllowed
    (fun {_ _ _ _} => quarterUnique) quarterDisjoint D L

/-- The same output-average conclusion holds for distinct nonempty
input and output rows. -/
theorem regularization_literal_output_average_half_six_of_disjoint_triangles {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (disjoint : FullThreeTerminalsAndRowsAvoidDirectedTriangles paths)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      Function.Injective rows ∧ (∀ i, rows i≠[] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤7056*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ listOutputAverageCaps rows := by
  obtain ⟨v,vFit,q,qFit,rows,oneToOne,nonempty,simple,rowsFree,retain,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed (half := true)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense
      (regularization_list_output_average_half_six_of_disjoint_triangles paths (fun i => (valid i).2)
        free disjoint hn hp dense)
  exact ⟨v,vFit,q,qFit,rows,oneToOne,fun i => ⟨nonempty i,simple i⟩,rowsFree,retain,upper,caps⟩

end OnlineReachabilityPreservers
