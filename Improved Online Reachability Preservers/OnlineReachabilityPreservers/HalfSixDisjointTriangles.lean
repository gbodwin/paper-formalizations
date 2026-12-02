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

/-- Read the cyclic part of a terminal pattern as a directed triangle. -/
def DirectedRowTriangle.ofTerminalPattern {I V : Type*} [LinearOrder I] [DecidableEq V]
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

private def projectListThreeBridge {I J V W : Type*} [DecidableEq V] [DecidableEq W]
    {paths : I → List V} {copies : J → List W} (b : Bridge (Before copies) 1)
    (parent : J → I) (injective : Function.Injective parent) (project : W → V)
    (steps : ∀ {i x y}, Before copies i x y → Before paths (parent i) (project x) (project y)) :
    Bridge (Before paths) 1 :=
  threeListBridge (injective.ne (b.distinctArcs.ne (by decide)))
    (injective.ne (b.river_ne_arc 0)) (injective.ne (b.river_ne_arc 1))
    (steps (b.arcStep 0)) (steps (b.arcStep 1)) (steps b.riverStep)

private theorem projectListThreeBridge_arc {I J V W : Type*} [DecidableEq V] [DecidableEq W]
    {paths : I → List V} {copies : J → List W} (b : Bridge (Before copies) 1)
    (parent : J → I) (injective : Function.Injective parent) (project : W → V)
    (steps : ∀ {i x y}, Before copies i x y → Before paths (parent i) (project x) (project y))
    (i : Fin 2) : (projectListThreeBridge b parent injective project steps).arc i=parent (b.arc i) := by
  fin_cases i <;> rfl

private theorem projectListThreeBridge_vertex {I J V W : Type*} [DecidableEq V] [DecidableEq W]
    {paths : I → List V} {copies : J → List W} (b : Bridge (Before copies) 1)
    (parent : J → I) (injective : Function.Injective parent) (project : W → V)
    (steps : ∀ {i x y}, Before copies i x y → Before paths (parent i) (project x) (project y))
    (i : Fin 3) : (projectListThreeBridge b parent injective project steps).vertex i=project (b.vertex i) := by
  fin_cases i <;> rfl

private theorem projectListThreeBridge_uses {I J V W : Type*} [DecidableEq V] [DecidableEq W]
    {paths : I → List V} {copies : J → List W} (b : Bridge (Before copies) 1)
    (parent : J → I) (injective : Function.Injective parent) (project : W → V)
    (steps : ∀ {i x y}, Before copies i x y → Before paths (parent i) (project x) (project y))
    {i : J} (used : b.UsesRow i) : (projectListThreeBridge b parent injective project steps).UsesRow (parent i) := by
  rcases used with river | ⟨slot,arc⟩
  · exact Or.inl (congrArg parent river)
  · exact Or.inr ⟨slot,(projectListThreeBridge_arc b parent injective project steps slot).trans (congrArg parent arc)⟩

private def DirectedRowTriangle.project {I J V W : Type*} [DecidableEq V] [DecidableEq W]
    {paths : I → List V} {copies : J → List W} (cycle : DirectedRowTriangle copies)
    (parent : J → I) (injective : Function.Injective parent) (project : W → V)
    (steps : ∀ {i x y}, Before copies i x y → Before paths (parent i) (project x) (project y)) :
    DirectedRowTriangle paths :=
  ⟨parent ∘ cycle.row,injective.comp cycle.distinctRows,project ∘ cycle.vertex,fun i => steps (cycle.step i)⟩

/-- Subfamilies and projected copies inherit the disjointness condition
when row labels project injectively and comparisons project strictly. -/
theorem FullThreeTerminalsAndRowsAvoidDirectedTriangles.of_projection {I J V W : Type*} [DecidableEq V] [DecidableEq W]
    {paths : I → List V} {copies : J → List W} (disjoint : FullThreeTerminalsAndRowsAvoidDirectedTriangles paths)
    (parent : J → I) (parentInjective : Function.Injective parent) (project : W → V)
    (steps : ∀ {i x y}, Before copies i x y → Before paths (parent i) (project x) (project y)) :
    FullThreeTerminalsAndRowsAvoidDirectedTriangles copies := by
  intro b cycle
  obtain ⟨vertices,rows⟩ := disjoint (projectListThreeBridge b parent parentInjective project steps)
    (cycle.project parent parentInjective project steps)
  exact ⟨fun j same => vertices j (congrArg project same),
    fun j uses => rows j (projectListThreeBridge_uses b parent parentInjective project steps uses)⟩

/-- Every full three-bridge uses rows outside the directed triangles. -/
def FullThreeRowsAvoidDirectedTriangles {I V : Type*} [DecidableEq V] (paths : I → List V) : Prop :=
  ∀ (b : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths) (j : Fin 3), ¬b.UsesRow (cycle.row j)

/-- Strict comparison projection preserves row separation. -/
theorem FullThreeRowsAvoidDirectedTriangles.of_projection {I J V W : Type*} [DecidableEq V] [DecidableEq W]
    {paths : I → List V} {copies : J → List W} (disjoint : FullThreeRowsAvoidDirectedTriangles paths)
    (parent : J → I) (injective : Function.Injective parent) (project : W → V)
    (steps : ∀ {i x y}, Before copies i x y → Before paths (parent i) (project x) (project y)) :
    FullThreeRowsAvoidDirectedTriangles copies := by
  intro b cycle j used
  exact disjoint (projectListThreeBridge b parent injective project steps)
    (cycle.project parent injective project steps) j (projectListThreeBridge_uses b parent injective project steps used)

/-- No directed cycle comparison has a full three-bridge arc
strictly inside its interval or a river crossing its left endpoint. -/
def FullThreeReturnIntervalsAvoidDirectedTriangles {I V : Type*} [DecidableEq V]
    (paths : I → List V) : Prop :=
  ∀ (b : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths) (j : Fin 3),
    ¬b.UsesReturnInterval (cycle.row j) (cycle.vertex j) (cycle.vertex (j+1))

/-- The return interval test descends under strict comparisons and an
injective row projection, allowing vertex copies. -/
theorem FullThreeReturnIntervalsAvoidDirectedTriangles.of_projection {I J V W : Type*}
    [DecidableEq V] [DecidableEq W] {paths : I → List V} {copies : J → List W}
    (safe : FullThreeReturnIntervalsAvoidDirectedTriangles paths)
    (parent : J → I) (injective : Function.Injective parent) (project : W → V)
    (steps : ∀ {i x y}, Before copies i x y → Before paths (parent i) (project x) (project y)) :
    FullThreeReturnIntervalsAvoidDirectedTriangles copies := by
  intro b cycle j hit
  let reduced := projectListThreeBridge b parent injective project steps
  let projected := cycle.project parent injective project steps
  have vertex (i : Fin 3) : reduced.vertex i=project (b.vertex i) :=
    projectListThreeBridge_vertex b parent injective project steps i
  apply safe reduced projected j
  rcases hit with ⟨i,same,left,right⟩ | ⟨same,first,middle,last⟩
  · refine Or.inl ⟨i,(projectListThreeBridge_arc b parent injective project steps i).trans (congrArg parent same),?_,?_⟩
    · rw [vertex]
      exact steps left
    · rw [vertex]
      exact steps right
  · refine Or.inr ⟨congrArg parent same,?_,?_,?_⟩
    · rw [vertex]
      exact steps first
    · rw [vertex]
      exact steps middle
    · rw [vertex]
      exact steps last

/-- The terminal may be shared if the first row of each compatible
cycle arrives no later than the final cycle row. The row separation
requirement still excludes crossed returns on split parent rows. -/
def HalfSixArrivalTrianglesSafe {I V : Type*} [LinearOrder I] [DecidableEq V] (paths : I → List V) : Prop :=
  (∀ v (pattern : HalfSixTerminalPattern paths v), pattern.cycle 0≤pattern.cycle 2) ∧
    FullThreeRowsAvoidDirectedTriangles paths

private theorem halfSixTerminalArrivals_of_projection {I J V W : Type*}
    [LinearOrder I] [LinearOrder J] [DecidableEq V] [DecidableEq W]
    {paths : I → List V} {copies : J → List W}
    (ordered : ∀ v (pattern : HalfSixTerminalPattern paths v), pattern.cycle 0≤pattern.cycle 2)
    (parent : J ↪o I) (project : W → V)
    (steps : ∀ {i x y}, Before copies i x y → Before paths (parent i) (project x) (project y)) :
    ∀ v (pattern : HalfSixTerminalPattern copies v), pattern.cycle 0≤pattern.cycle 2 := by
  intro v pattern
  let b := projectListThreeBridge pattern.triangle parent parent.injective project steps
  let old : HalfSixTerminalPattern paths (project v) :=
    { triangle := b
      terminal := congrArg project pattern.terminal
      cycle := parent ∘ pattern.cycle
      distinctCycleRows := parent.injective.comp pattern.distinctCycleRows
      river_ne_cycle i := parent.injective.ne (pattern.river_ne_cycle i)
      arc_ne_cycle i j := by
        change b.arc i≠parent (pattern.cycle j)
        rw [projectListThreeBridge_arc]
        exact parent.injective.ne (pattern.arc_ne_cycle i j)
      firstCorner := project pattern.firstCorner
      secondCorner := project pattern.secondCorner
      outStep := steps pattern.outStep
      middleStep := steps pattern.middleStep
      inStep := steps pattern.inStep
      earlier := parent.strictMono pattern.earlier }
  exact parent.le_iff_le.mp (ordered (project v) old)

/-- The terminal condition is hereditary under strict comparison and
arrival-order projection. The vertex projection may identify labels. -/
theorem HalfSixArrivalTrianglesSafe.of_projection {I J V W : Type*}
    [LinearOrder I] [LinearOrder J] [DecidableEq V] [DecidableEq W]
    {paths : I → List V} {copies : J → List W} (safe : HalfSixArrivalTrianglesSafe paths)
    (parent : J ↪o I) (project : W → V)
    (steps : ∀ {i x y}, Before copies i x y → Before paths (parent i) (project x) (project y)) :
    HalfSixArrivalTrianglesSafe copies :=
  ⟨halfSixTerminalArrivals_of_projection safe.1 parent project steps,
    safe.2.of_projection parent parent.injective project steps⟩

/-- Combine the terminal arrival test with the narrower return
interval test on the supporting rows. -/
def HalfSixIntervalTrianglesSafe {I V : Type*} [LinearOrder I] [DecidableEq V] (paths : I → List V) : Prop :=
  (∀ v (pattern : HalfSixTerminalPattern paths v), pattern.cycle 0≤pattern.cycle 2) ∧
    FullThreeReturnIntervalsAvoidDirectedTriangles paths

/-- The stronger row separation test implies the return interval test. -/
theorem HalfSixArrivalTrianglesSafe.intervalTrianglesSafe {I V : Type*} [LinearOrder I] [DecidableEq V]
    {paths : I → List V} (safe : HalfSixArrivalTrianglesSafe paths) : HalfSixIntervalTrianglesSafe paths :=
  ⟨safe.1,fun bridge cycle j hit => safe.2 bridge cycle j hit.usesRow⟩

/-- Strict comparisons and the original arrival order preserve both
of the interval triangle conditions under restriction or projection. -/
theorem HalfSixIntervalTrianglesSafe.of_projection {I J V W : Type*}
    [LinearOrder I] [LinearOrder J] [DecidableEq V] [DecidableEq W]
    {paths : I → List V} {copies : J → List W} (safe : HalfSixIntervalTrianglesSafe paths)
    (parent : J ↪o I) (project : W → V)
    (steps : ∀ {i x y}, Before copies i x y → Before paths (parent i) (project x) (project y)) :
    HalfSixIntervalTrianglesSafe copies :=
  ⟨halfSixTerminalArrivals_of_projection safe.1 parent project steps,
    safe.2.of_projection parent parent.injective project steps⟩

/-- Terminal disjointness implies the weaker arrival condition. -/
theorem FullThreeTerminalsAndRowsAvoidDirectedTriangles.arrivalTrianglesSafe {I V : Type*}
    [LinearOrder I] [DecidableEq V] {paths : I → List V}
    (disjoint : FullThreeTerminalsAndRowsAvoidDirectedTriangles paths) : HalfSixArrivalTrianglesSafe paths := by
  refine ⟨?_,fun b cycle => (disjoint b cycle).2⟩
  intro v pattern
  have noShare := (disjoint pattern.triangle (DirectedRowTriangle.ofTerminalPattern pattern)).1 0
  exact (noShare pattern.terminal).elim

/-- With unique intersections, both width splits preserve half-six
exclusion under the terminal arrival and return interval tests. -/
theorem listRegularizedPaths_halfFree_six_of_triangle_intervals {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V] {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {a b x y}, a≠b → x∈paths a → x∈paths b → y∈paths a → y∈paths b → x=y)
    (safe : HalfSixIntervalTrianglesSafe paths) (D L : ℕ) :
    HalfBridgeFree (Before (listRegularizedPaths paths D L)) 6 := by
  let copies := splitListVertices paths D
  let pieces := splitListPaths copies L
  let parent : ListBlockIndex copies L → I := Sigma.fst
  have copiedFree : HalfBridgeFree (Before copies) 6 :=
    splitListVertices_halfFree_six_of_terminal_arrival simple free (fun {_ _ _ _} => unique) safe.1 D
  have copiedSafe : FullThreeReturnIntervalsAvoidDirectedTriangles copies :=
    safe.2.of_projection id Function.injective_id (·.fst)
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
  have noReturn : NoCrossedTwoStepReturnWithThreeInterval copies pieces parent := by
    intro i j a c x y z _ _ otherA otherC distinct _ _ reverse first last bridge
    obtain ⟨b,usesInterval⟩ := bridge
    let cycle := DirectedRowTriangle.ofSteps distinct otherA.symm otherC.symm (step first) (step last) reverse
    exact copiedSafe b cycle 2 usesInterval
  exact copiedFree.split_list_paths_six_of_no_crossed_two_step_with_three_interval parent
    (block_parent_mono (fun i => (copies i).toFinset) L) (fun {_ _ _} => step)
    (fun {_ _ _} => splitListPaths_disjoint) (fun {_ _ _ _ _} => together)
    (fun {_ _} => contiguousBlocks_separated) noReturn

/-- With unique intersections, both width splits preserve half-six
exclusion under the compatible terminal arrival and row separation tests. -/
theorem listRegularizedPaths_halfFree_six_of_triangle_arrival {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V] {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {a b x y}, a≠b → x∈paths a → x∈paths b → y∈paths a → y∈paths b → x=y)
    (safe : HalfSixArrivalTrianglesSafe paths) (D L : ℕ) :
    HalfBridgeFree (Before (listRegularizedPaths paths D L)) 6 :=
  listRegularizedPaths_halfFree_six_of_triangle_intervals simple free (fun {_ _ _ _} => unique)
    safe.intervalTrianglesSafe D L

/-- With unique intersections, both width splits preserve half-six
exclusion if full three-bridge terminals and rows avoid directed triangles. -/
theorem listRegularizedPaths_halfFree_six_of_disjoint_triangles {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V] {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {a b x y}, a≠b → x∈paths a → x∈paths b → y∈paths a → y∈paths b → x=y)
    (disjoint : FullThreeTerminalsAndRowsAvoidDirectedTriangles paths) (D L : ℕ) :
    HalfBridgeFree (Before (listRegularizedPaths paths D L)) 6 :=
  listRegularizedPaths_halfFree_six_of_triangle_arrival simple free
    (fun {_ _ _ _} => unique) disjoint.arrivalTrianglesSafe D L

/-- The terminal arrival and return interval tests on the
opposite-pruned rows suffice for cleaning at the output's own averages. -/
theorem regularization_list_output_average_half_six_of_triangle_intervals {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (safe : HalfSixIntervalTrianglesSafe (removeOppositeIntersections paths))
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
  have quarterSafe : HalfSixIntervalTrianglesSafe quarter :=
    safe.of_projection (OrderEmbedding.subtype (fun i => i∈B)) Subtype.val
      (fun {i _ _} => restrictListPaths_step (keptSimple i.val))
  exact listRegularizedPaths_halfFree_six_of_triangle_intervals quarterSimple quarterAllowed
    (fun {_ _ _ _} => quarterUnique) quarterSafe D L

/-- A compatible terminal arrival order and row separation on the
opposite-pruned rows suffice for cleaning at the output's own averages. -/
theorem regularization_list_output_average_half_six_of_triangle_arrival {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (safe : HalfSixArrivalTrianglesSafe (removeOppositeIntersections paths))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤392*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ listOutputAverageCaps rows :=
  regularization_list_output_average_half_six_of_triangle_intervals paths simple free
    safe.intervalTrianglesSafe hn hp dense long

/-- The disjointness condition gives a cleaned witness measured against
its own averages, with no restriction on the original intersections. -/
theorem regularization_list_output_average_half_six_of_disjoint_triangles {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (disjoint : FullThreeTerminalsAndRowsAvoidDirectedTriangles paths)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤392*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ listOutputAverageCaps rows :=
  regularization_list_output_average_half_six_of_triangle_arrival paths simple free
    (disjoint.arrivalTrianglesSafe.of_projection (OrderEmbedding.id _) id
      (fun {_ _ _} => removeOppositeIntersections_before simple)) hn hp dense long

/-- The terminal arrival and return interval tests on the pruned rows also give a
distinct nonempty witness for distinct nonempty input. -/
theorem regularization_literal_output_average_half_six_of_triangle_intervals {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (safe : HalfSixIntervalTrianglesSafe (removeOppositeIntersections paths))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      Function.Injective rows ∧ (∀ i, rows i≠[] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤7056*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ listOutputAverageCaps rows := by
  obtain ⟨v,vFit,q,qFit,rows,oneToOne,nonempty,simple,rowsFree,retain,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed (half := true)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense
      (regularization_list_output_average_half_six_of_triangle_intervals paths (fun i => (valid i).2)
        free safe hn hp dense)
  exact ⟨v,vFit,q,qFit,rows,oneToOne,fun i => ⟨nonempty i,simple i⟩,rowsFree,retain,upper,caps⟩

/-- The arrival and separation tests on the pruned rows also give a
distinct nonempty witness for distinct nonempty input. -/
theorem regularization_literal_output_average_half_six_of_triangle_arrival {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (safe : HalfSixArrivalTrianglesSafe (removeOppositeIntersections paths))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      Function.Injective rows ∧ (∀ i, rows i≠[] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤7056*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ listOutputAverageCaps rows :=
  regularization_literal_output_average_half_six_of_triangle_intervals paths distinct valid free
    safe.intervalTrianglesSafe hn hp dense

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
      M≤7056*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ listOutputAverageCaps rows :=
  regularization_literal_output_average_half_six_of_triangle_arrival paths distinct valid free
    (disjoint.arrivalTrianglesSafe.of_projection (OrderEmbedding.id _) id
      (fun {_ _ _} => removeOppositeIntersections_before (fun i => (valid i).2))) hn hp dense

namespace SourceAudit

/-- The two triangles use one common row in separate intervals. -/
def benignHalfSixSharedRowPaths (i : Fin 5) : List (Fin 6) :=
  ![[0,1,2,3],[0,5],[1,5],[3,4],[4,2]] i

private def benignHalfSixSharedRowHeight (r : Fin 5) (v : Fin 6) : ℕ :=
  ![![3,2,1,0,0,4],![0,0,0,0,0,0],![0,1,1,1,1,0],![1,1,1,1,0,1],![0,0,0,0,1,0]] r v

set_option maxRecDepth 16000 in
private theorem benignHalfSixSharedRow_height : ∀ (r i : Fin 5) (x y : Fin 6),
    i≠r → Before benignHalfSixSharedRowPaths i x y →
    benignHalfSixSharedRowHeight r x≤benignHalfSixSharedRowHeight r y := by
  unfold SourceAudit.BeforeIn
  decide

private theorem benignHalfSixSharedRow_river_drop : ∀ (r : Fin 5) (x y : Fin 6),
    r≠1 → Before benignHalfSixSharedRowPaths r x y →
    benignHalfSixSharedRowHeight r y < benignHalfSixSharedRowHeight r x := by
  unfold SourceAudit.BeforeIn
  decide

private theorem benignHalfSixSharedRow_target : ∀ x y : Fin 6,
    Before benignHalfSixSharedRowPaths 1 x y → y∉benignHalfSixSharedRowPaths 0 := by
  unfold SourceAudit.BeforeIn
  decide

/-- Only row one can be the river of a full bridge. An earlier final
row would be row zero, which omits its terminal. -/
theorem benignHalfSixSharedRowPaths_halfFree (cutoff : ℕ) : HalfBridgeFree (Before benignHalfSixSharedRowPaths) cutoff := by
  intro d _ bridge earlier
  by_cases river : bridge.river=1
  · have last : bridge.arc (Fin.last d)=0 := by
      apply Fin.ext
      rw [river] at earlier
      change (bridge.arc (Fin.last d)).val < 1 at earlier
      simp only [Fin.val_zero]
      omega
    have terminal := benignHalfSixSharedRow_target _ _ (river ▸ bridge.riverStep)
    apply terminal
    have step := (bridge.arcStep (Fin.last d)).2.1
    simpa only [last,Fin.succ_last] using step
  have ordered : Monotone (benignHalfSixSharedRowHeight bridge.river ∘ bridge.vertex) :=
    Fin.monotone_iff_le_succ.mpr fun i =>
      benignHalfSixSharedRow_height _ _ _ _ (bridge.river_ne_arc i).symm (bridge.arcStep i)
  exact (not_le_of_gt (benignHalfSixSharedRow_river_drop _ _ _ river bridge.riverStep)) (ordered (Fin.zero_le _))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 1024 in
private theorem benignHalfSixSharedRow_triangle : ∀ (a b river : Fin 5) (x y z : Fin 6),
    a≠b → river≠a → river≠b → Before benignHalfSixSharedRowPaths a x y →
    Before benignHalfSixSharedRowPaths b y z → Before benignHalfSixSharedRowPaths river x z →
    a=0 ∧ b=2 ∧ river=1 ∧ x=0 ∧ z=5 := by
  unfold SourceAudit.BeforeIn
  decide

private theorem benignHalfSixSharedRow_bridge (b : Bridge (Before benignHalfSixSharedRowPaths) 1) :
    b.arc 0=0 ∧ b.arc 1=2 ∧ b.river=1 ∧ b.vertex 0=0 ∧ b.vertex 2=5 :=
  benignHalfSixSharedRow_triangle _ _ _ _ _ _ (b.distinctArcs.ne (by decide))
    (b.river_ne_arc 0) (b.river_ne_arc 1) (b.arcStep 0) (b.arcStep 1) b.riverStep

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 1024 in
private theorem benignHalfSixSharedRow_cycle_shape : ∀ (a b c : Fin 5) (x y z : Fin 6),
    Before benignHalfSixSharedRowPaths a x y → Before benignHalfSixSharedRowPaths b y z →
    Before benignHalfSixSharedRowPaths c z x →
    (a=0 ∨ a=3 ∨ a=4) ∧ (a=0 → x=2) := by
  unfold SourceAudit.BeforeIn
  decide

private theorem benignHalfSixSharedRow_cycle (cycle : DirectedRowTriangle benignHalfSixSharedRowPaths) (j : Fin 3) :
    (cycle.row j=0 ∨ cycle.row j=3 ∨ cycle.row j=4) ∧ (cycle.row j=0 → cycle.vertex j=2) := by
  have back : j+1+1+1=j := by fin_cases j <;> decide
  have last : Before benignHalfSixSharedRowPaths (cycle.row (j+1+1)) (cycle.vertex (j+1+1)) (cycle.vertex j) := by
    simpa only [back] using cycle.step (j+1+1)
  exact benignHalfSixSharedRow_cycle_shape _ _ _ _ _ _ (cycle.step j) (cycle.step (j+1)) last

private theorem benignHalfSixSharedRow_closed : ∀ (r : Fin 5) (x : Fin 6), ¬Before benignHalfSixSharedRowPaths r 5 x := by
  unfold SourceAudit.BeforeIn
  decide

/-- The shared row is harmless because the full bridge's arc interval
comes before the directed cycle's interval on that row. -/
theorem benignHalfSixSharedRowPaths_interval_safe : HalfSixIntervalTrianglesSafe benignHalfSixSharedRowPaths := by
  constructor
  · intro v pattern
    have terminal : v=5 := pattern.terminal.symm.trans (benignHalfSixSharedRow_bridge pattern.triangle).2.2.2.2
    have outgoing : Before benignHalfSixSharedRowPaths (pattern.cycle 0) 5 pattern.firstCorner := by
      simpa only [terminal] using pattern.outStep
    exact (benignHalfSixSharedRow_closed _ _ outgoing).elim
  · intro bridge cycle j crossed
    obtain ⟨first,last,river,start,_⟩ := benignHalfSixSharedRow_bridge bridge
    obtain ⟨roles,starts⟩ := benignHalfSixSharedRow_cycle cycle j
    rcases crossed with ⟨i,same,left,_⟩ | ⟨same,_,_,_⟩
    · fin_cases i
      · have atZero : bridge.arc 0=cycle.row j := same
        have row : cycle.row j=0 := atZero.symm.trans first
        change Before benignHalfSixSharedRowPaths (cycle.row j) (cycle.vertex j) (bridge.vertex 0) at left
        rw [starts row,row,start] at left
        exact (show ¬Before benignHalfSixSharedRowPaths 0 2 0 from by unfold SourceAudit.BeforeIn; decide) left
      · have atOne : bridge.arc 1=cycle.row j := same
        rw [atOne.symm.trans last] at roles
        exact (by decide : ¬ ((fun i : Fin 5 => i=0 ∨ i=3 ∨ i=4) 2)) roles
    · rw [same.symm.trans river] at roles
      exact (by decide : ¬ ((fun i : Fin 5 => i=0 ∨ i=3 ∨ i=4) 1)) roles

/-- The example's supporting rows fail the older disjointness condition. -/
theorem benignHalfSixSharedRowPaths_not_row_separated :
    ¬FullThreeRowsAvoidDirectedTriangles benignHalfSixSharedRowPaths := by
  intro separated
  have first : Before benignHalfSixSharedRowPaths 0 0 1 := by unfold SourceAudit.BeforeIn; decide
  have last : Before benignHalfSixSharedRowPaths 2 1 5 := by unfold SourceAudit.BeforeIn; decide
  have river : Before benignHalfSixSharedRowPaths 1 0 5 := by unfold SourceAudit.BeforeIn; decide
  let bridge := threeListBridge (by decide) (by decide) (by decide) first last river
  let cycle : DirectedRowTriangle benignHalfSixSharedRowPaths :=
    { row := ![0,3,4]
      distinctRows := by intro a b same; fin_cases a <;> fin_cases b <;> simp_all
      vertex := ![2,3,4]
      step := by intro i; fin_cases i <;> unfold SourceAudit.BeforeIn <;> decide }
  exact separated bridge cycle 0 (Or.inr ⟨0,rfl⟩)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 1024 in
/-- Both standard splits preserve half-six exclusion at every width in
the example with a shared row. -/
theorem benignHalfSixSharedRowPaths_widths (D L : ℕ) :
    HalfBridgeFree (Before (listRegularizedPaths benignHalfSixSharedRowPaths D L)) 6 := by
  have simple : ∀ i, (benignHalfSixSharedRowPaths i).Nodup := by decide
  have unique : ∀ (a b : Fin 5) (x y : Fin 6), a≠b →
      x∈benignHalfSixSharedRowPaths a → x∈benignHalfSixSharedRowPaths b →
      y∈benignHalfSixSharedRowPaths a → y∈benignHalfSixSharedRowPaths b → x=y := by decide
  exact listRegularizedPaths_halfFree_six_of_triangle_intervals simple (benignHalfSixSharedRowPaths_halfFree 6)
    (fun {a b x y} => unique a b x y) benignHalfSixSharedRowPaths_interval_safe D L

end SourceAudit

end OnlineReachabilityPreservers
