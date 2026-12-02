import OnlineReachabilityPreservers.HalfSixRepairOutputAverage

/-! Erase only the triangle overlaps needed by the standard half-six splits. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

private def HalfSixBackwardTerminalIncidenceCover {I V : Type*} [LinearOrder I] [DecidableEq V]
    (paths : I → List V) (deleted : Finset (I×V)) : Prop :=
  (∀ v (pattern : HalfSixTerminalPattern paths v), pattern.cycle 2 < pattern.cycle 0 →
    ¬(pattern.triangle.AvoidsDeletedIncidences deleted ∧
      (DirectedRowTriangle.ofTerminalPattern pattern).AvoidsDeletedIncidences deleted))

/-- Hit every compatible terminal pattern with a backward cycle arrival
and every row overlap. Each hit can be at any comparison endpoint. -/
def HalfSixArrivalTriangleIncidenceCover {I V : Type*} [LinearOrder I] [DecidableEq V]
    (paths : I → List V) (deleted : Finset (I×V)) : Prop :=
  HalfSixBackwardTerminalIncidenceCover paths deleted ∧
  (∀ (b : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths) (j : Fin 3),
    b.UsesRow (cycle.row j) → ¬(b.AvoidsDeletedIncidences deleted ∧ cycle.AvoidsDeletedIncidences deleted))

/-- Hit every backward terminal pattern and each bridge and cycle whose
comparison on a shared row occupies one of the path-cut return intervals. -/
def HalfSixIntervalTriangleIncidenceCover {I V : Type*} [LinearOrder I] [DecidableEq V]
    (paths : I → List V) (deleted : Finset (I×V)) : Prop :=
  HalfSixBackwardTerminalIncidenceCover paths deleted ∧
  (∀ (b : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths) (j : Fin 3),
    b.UsesReturnInterval (cycle.row j) (cycle.vertex j) (cycle.vertex (j+1)) →
      ¬(b.AvoidsDeletedIncidences deleted ∧ cycle.AvoidsDeletedIncidences deleted))

/-- Covering every shared row also covers the intervals that matter to a cut. -/
theorem HalfSixArrivalTriangleIncidenceCover.intervalCover {I V : Type*} [LinearOrder I] [DecidableEq V]
    {paths : I → List V} {deleted : Finset (I×V)} (cover : HalfSixArrivalTriangleIncidenceCover paths deleted) :
    HalfSixIntervalTriangleIncidenceCover paths deleted :=
  ⟨cover.1,fun b cycle j interval => cover.2 b cycle j interval.usesRow⟩

/-- A cover that hits all mixed pairs also hits the arrivals and row
pairs needed by the weaker split condition. -/
theorem FullThreeTriangleIncidenceCover.arrivalCover {I V : Type*} [LinearOrder I] [DecidableEq V]
    {paths : I → List V} {deleted : Finset (I×V)} (cover : FullThreeTriangleIncidenceCover paths deleted) :
    HalfSixArrivalTriangleIncidenceCover paths deleted := by
  constructor
  · intro v pattern _
    exact cover pattern.triangle (DirectedRowTriangle.ofTerminalPattern pattern) 0 (Or.inl pattern.terminal)
  · exact fun b cycle j used => cover b cycle j (Or.inr used)

private theorem halfSixTriangleIncidenceCovers_iff_erase {I V : Type*} [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) (deleted : Finset (I×V)) :
    (HalfSixArrivalTriangleIncidenceCover paths deleted ↔ HalfSixArrivalTrianglesSafe (erasePieceIncidences paths deleted)) ∧
    (HalfSixIntervalTriangleIncidenceCover paths deleted ↔ HalfSixIntervalTrianglesSafe (erasePieceIncidences paths deleted)) := by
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
  let liftBridge (b : Bridge (Before kept) 1) : Bridge (Before paths) 1 :=
    b.mapPaths id Function.injective_id (fun _ _ _ step => lift step)
  let liftCycle (cycle : DirectedRowTriangle kept) : DirectedRowTriangle paths :=
    ⟨cycle.row,cycle.distinctRows,cycle.vertex,fun i => lift (cycle.step i)⟩
  have liftedBridge (b : Bridge (Before kept) 1) : (liftBridge b).AvoidsDeletedIncidences deleted :=
    ⟨present b.riverStep,fun i => present (b.arcStep i)⟩
  have liftedCycle (cycle : DirectedRowTriangle kept) : (liftCycle cycle).AvoidsDeletedIncidences deleted :=
    fun i => present (cycle.step i)
  let keepBridge (b : Bridge (Before paths) 1) (keeps : b.AvoidsDeletedIncidences deleted) : Bridge (Before kept) 1 :=
    { b with riverStep := survives b.riverStep keeps.1.1 keeps.1.2
             arcStep := fun i => survives (b.arcStep i) (keeps.2 i).1 (keeps.2 i).2 }
  let keepCycle (cycle : DirectedRowTriangle paths) (keeps : cycle.AvoidsDeletedIncidences deleted) : DirectedRowTriangle kept :=
    { cycle with step := fun i => survives (cycle.step i) (keeps i).1 (keeps i).2 }
  have terminals : HalfSixBackwardTerminalIncidenceCover paths deleted ↔
      (∀ v (pattern : HalfSixTerminalPattern kept v), pattern.cycle 0≤pattern.cycle 2) := by
    constructor
    · intro cover v pattern
      by_contra! backward
      let old : HalfSixTerminalPattern paths v :=
        { pattern with triangle := liftBridge pattern.triangle
                       outStep := lift pattern.outStep
                       middleStep := lift pattern.middleStep
                       inStep := lift pattern.inStep }
      exact cover v old backward
        ⟨liftedBridge pattern.triangle,liftedCycle (DirectedRowTriangle.ofTerminalPattern pattern)⟩
    · intro safe v pattern backward ⟨triangleSurvives,cycleSurvives⟩
      let cycle := keepCycle (DirectedRowTriangle.ofTerminalPattern pattern) cycleSurvives
      let restricted : HalfSixTerminalPattern kept v :=
        { pattern with triangle := keepBridge pattern.triangle triangleSurvives
                       outStep := cycle.step 0
                       middleStep := cycle.step 1
                       inStep := cycle.step 2 }
      exact (not_le_of_gt backward) (safe v restricted)
  refine ⟨and_congr terminals ?_, and_congr terminals ?_⟩
  · constructor
    · intro cover b cycle j used
      exact cover (liftBridge b) (liftCycle cycle) j used ⟨liftedBridge b,liftedCycle cycle⟩
    · intro safe b cycle j used ⟨bSurvives,cSurvives⟩
      exact safe (keepBridge b bSurvives) (keepCycle cycle cSurvives) j used
  · constructor
    · intro cover b cycle j crossed
      apply cover (liftBridge b) (liftCycle cycle) j _ ⟨liftedBridge b,liftedCycle cycle⟩
      rcases crossed with ⟨i,owned,left,right⟩ | ⟨owned,first,middle,last⟩
      · exact Or.inl ⟨i,owned,lift left,lift right⟩
      · exact Or.inr ⟨owned,lift first,lift middle,lift last⟩
    · intro safe b cycle j crossed ⟨bSurvives,cSurvives⟩
      apply safe (keepBridge b bSurvives) (keepCycle cycle cSurvives) j
      rcases crossed with ⟨i,owned,left,right⟩ | ⟨owned,first,middle,last⟩
      · have start : (cycle.row j,b.vertex i.castSucc)∉deleted := by
          rw [← owned]
          exact (bSurvives.2 i).1
        have finish : (cycle.row j,b.vertex i.succ)∉deleted := by
          rw [← owned]
          exact (bSurvives.2 i).2
        exact Or.inl ⟨i,owned,survives left (cSurvives j).1 start,survives right finish (cSurvives j).2⟩
      · have start : (cycle.row j,b.vertex 0)∉deleted := by
          rw [← owned]
          exact bSurvives.1.1
        have finish : (cycle.row j,b.vertex 2)∉deleted := by
          rw [← owned]
          exact bSurvives.1.2
        exact Or.inr ⟨owned,survives first start (cSurvives j).1,
          survives middle (cSurvives j).1 finish,survives last finish (cSurvives j).2⟩

/-- The arrival-sensitive cover is exactly the row-separated standard-width
certificate on the rows remaining after erasure. -/
theorem halfSixArrivalTriangleIncidenceCover_iff_erase {I V : Type*} [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) (deleted : Finset (I×V)) :
    HalfSixArrivalTriangleIncidenceCover paths deleted ↔
      HalfSixArrivalTrianglesSafe (erasePieceIncidences paths deleted) := by
  exact (halfSixTriangleIncidenceCovers_iff_erase paths simple deleted).1

/-- Covering the backward terminal and return interval patterns is
equivalent to both interval-sensitive split tests after erasure. -/
theorem halfSixIntervalTriangleIncidenceCover_iff_erase {I V : Type*} [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) (deleted : Finset (I×V)) :
    HalfSixIntervalTriangleIncidenceCover paths deleted ↔
      HalfSixIntervalTrianglesSafe (erasePieceIncidences paths deleted) := by
  exact (halfSixTriangleIncidenceCovers_iff_erase paths simple deleted).2

/-- The minimum arrival-sensitive cover always costs at most the
canonical source deletion and any supported cover of all mixed pairs. -/
theorem exists_minimal_halfSixArrivalTriangleIncidenceCover {I V : Type*}
    [LinearOrder I] [DecidableEq V] [Fintype I] [Fintype V] (paths : I → List V) :
    ∃ deleted : Finset (I×V), deleted⊆pieceIncidences paths univ ∧
      HalfSixArrivalTriangleIncidenceCover paths deleted ∧ deleted.card≤fullThreeTriangleOverlapCharge paths ∧
      ∀ other⊆pieceIncidences paths univ,
        HalfSixArrivalTriangleIncidenceCover paths other → deleted.card≤other.card := by
  classical
  let options := (pieceIncidences paths univ).powerset.filter (HalfSixArrivalTriangleIncidenceCover paths)
  have canonical : fullThreeTriangleSourceCover paths∈options :=
    mem_filter.mpr ⟨mem_powerset.mpr (fullThreeTriangleSourceCover_subset paths),
      (fullThreeTriangleSourceCover_covers paths).arrivalCover⟩
  obtain ⟨deleted,on,minimal⟩ := Finset.exists_min_image options Finset.card ⟨_,canonical⟩
  obtain ⟨supported,cover⟩ := mem_filter.mp on
  refine ⟨deleted,mem_powerset.mp supported,cover,(minimal _ canonical).trans_eq (fullThreeTriangleSourceCover_card paths),?_⟩
  intro other contained hits
  exact minimal other (mem_filter.mpr ⟨mem_powerset.mpr contained,hits⟩)

/-- The weaker cover gives an indexed half-six witness at its own
averages from any retained fraction certified by the exact charge. -/
theorem regularization_list_output_average_half_six_of_arrival_triangle_cover {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (deleted : Finset (Fin p×Fin n))
    (cover : HalfSixArrivalTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (charge : let M := ∑ i, (paths i).length
      let pruned := removeOppositeIntersections paths
      let K := ∑ i, (pruned i).length
      let C := (pieceIncidences pruned univ ∩ deleted).card
      M+r*C≤r*K) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(392*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  let pruned := removeOppositeIntersections paths
  have prunedSimple (i : Fin p) : (pruned i).Nodup :=
    (removeOppositeIntersections_sublist paths i).nodup (simple i)
  have safe := (halfSixArrivalTriangleIncidenceCover_iff_erase pruned prunedSimple deleted).mp cover
  exact regularization_list_output_average_half_six_of_safe_pruned_erasure paths simple free hn hp dense long deleted safe charge

/-- The weaker cover also gives the distinct nonempty output-average
witness for distinct nonempty simple input. -/
theorem regularization_literal_output_average_half_six_of_arrival_triangle_cover {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (deleted : Finset (Fin p×Fin n))
    (cover : HalfSixArrivalTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (charge : let M := ∑ i, (paths i).length
      let pruned := removeOppositeIntersections paths
      let K := ∑ i, (pruned i).length
      let C := (pieceIncidences pruned univ ∩ deleted).card
      M+r*C≤r*K) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(7056*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vFit,q,qFit,rows,oneToOne,nonempty,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (retention := 392*r)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_arrival_triangle_cover paths (fun i => (valid i).2)
        free hn hp dense long deleted cover charge)
  rw [← Nat.mul_assoc] at lower
  exact ⟨v,vFit,q,qFit,rows,oneToOne,fun i => ⟨nonempty i,simple i⟩,allowed,lower,upper,caps⟩

/-- A smallest interval-sensitive cover costs at most every supported
arrival-sensitive cover, and hence at most the canonical source deletion. -/
theorem exists_minimal_halfSixIntervalTriangleIncidenceCover {I V : Type*}
    [LinearOrder I] [DecidableEq V] [Fintype I] [Fintype V] (paths : I → List V) :
    ∃ deleted : Finset (I×V), deleted⊆pieceIncidences paths univ ∧
      HalfSixIntervalTriangleIncidenceCover paths deleted ∧ deleted.card≤fullThreeTriangleOverlapCharge paths ∧
      (∀ other⊆pieceIncidences paths univ,
        HalfSixIntervalTriangleIncidenceCover paths other → deleted.card≤other.card) ∧
      ∀ other⊆pieceIncidences paths univ,
        HalfSixArrivalTriangleIncidenceCover paths other → deleted.card≤other.card := by
  classical
  let options := (pieceIncidences paths univ).powerset.filter (HalfSixIntervalTriangleIncidenceCover paths)
  have canonical : fullThreeTriangleSourceCover paths∈options :=
    mem_filter.mpr ⟨mem_powerset.mpr (fullThreeTriangleSourceCover_subset paths),
      (fullThreeTriangleSourceCover_covers paths).arrivalCover.intervalCover⟩
  obtain ⟨deleted,on,minimal⟩ := Finset.exists_min_image options Finset.card ⟨_,canonical⟩
  obtain ⟨supported,cover⟩ := mem_filter.mp on
  have bound (other : Finset (I×V)) (valid : other⊆pieceIncidences paths univ)
      (hits : HalfSixIntervalTriangleIncidenceCover paths other) : deleted.card≤other.card :=
    minimal other (mem_filter.mpr ⟨mem_powerset.mpr valid,hits⟩)
  exact ⟨deleted,mem_powerset.mp supported,cover,(minimal _ canonical).trans_eq (fullThreeTriangleSourceCover_card paths),
    bound,fun other valid hits => bound other valid hits.intervalCover⟩

/-- The interval-sensitive cover gives an indexed half-six witness at its own
averages from any retained fraction certified by the exact charge. -/
theorem regularization_list_output_average_half_six_of_interval_triangle_cover {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (deleted : Finset (Fin p×Fin n))
    (cover : HalfSixIntervalTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (charge : let M := ∑ i, (paths i).length
      let pruned := removeOppositeIntersections paths
      let K := ∑ i, (pruned i).length
      let C := (pieceIncidences pruned univ ∩ deleted).card
      M+r*C≤r*K) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(392*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  let pruned := removeOppositeIntersections paths
  have prunedSimple (i : Fin p) : (pruned i).Nodup :=
    (removeOppositeIntersections_sublist paths i).nodup (simple i)
  have safe := (halfSixIntervalTriangleIncidenceCover_iff_erase pruned prunedSimple deleted).mp cover
  exact regularization_list_output_average_half_six_of_interval_safe_pruned_erasure paths simple free hn hp dense long deleted safe charge

/-- The interval-sensitive cover also gives the distinct nonempty output-average
witness for distinct nonempty simple input. -/
theorem regularization_literal_output_average_half_six_of_interval_triangle_cover {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (deleted : Finset (Fin p×Fin n))
    (cover : HalfSixIntervalTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (charge : let M := ∑ i, (paths i).length
      let pruned := removeOppositeIntersections paths
      let K := ∑ i, (pruned i).length
      let C := (pieceIncidences pruned univ ∩ deleted).card
      M+r*C≤r*K) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(7056*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vFit,q,qFit,rows,oneToOne,nonempty,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (retention := 392*r)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_interval_triangle_cover paths (fun i => (valid i).2)
        free hn hp dense long deleted cover charge)
  rw [← Nat.mul_assoc] at lower
  exact ⟨v,vFit,q,qFit,rows,oneToOne,fun i => ⟨nonempty i,simple i⟩,allowed,lower,upper,caps⟩

namespace SourceAudit

/-- Two triangles share terminal two. The cycle leaves that vertex
in the first row and returns to it in the third row. -/
def benignHalfSixTriangleRows (i : Fin 6) : List (Fin 5) :=
  ![[2,3],[3,4],[4,2],[0,2],[0,1],[1,2]] i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 1024 in
private theorem benignHalfSixFullTriangle_shape : ∀ (a b river : Fin 6) (x y z : Fin 5),
    a≠b → river≠a → river≠b → Before benignHalfSixTriangleRows a x y →
    Before benignHalfSixTriangleRows b y z → Before benignHalfSixTriangleRows river x z →
    a=4 ∧ b=5 ∧ river=3 ∧ z=2 := by
  unfold SourceAudit.BeforeIn
  decide

private theorem benignHalfSixBridge_fields (b : Bridge (Before benignHalfSixTriangleRows) 1) :
    b.arc 0=4 ∧ b.arc 1=5 ∧ b.river=3 ∧ b.vertex 2=2 :=
  benignHalfSixFullTriangle_shape _ _ _ _ _ _ (b.distinctArcs.ne (by decide))
    (b.river_ne_arc 0) (b.river_ne_arc 1) (b.arcStep 0) (b.arcStep 1) b.riverStep

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 1024 in
private theorem benignHalfSixCycle_fields : ∀ (a b c : Fin 6) (x y z : Fin 5),
    Before benignHalfSixTriangleRows a x y → Before benignHalfSixTriangleRows b y z →
    Before benignHalfSixTriangleRows c z x →
    (a < 3 ∧ b < 3 ∧ c < 3) ∧ (x=2 → a=0 ∧ c=2) := by
  unfold SourceAudit.BeforeIn
  decide

/-- The shared terminal pays no charge under the arrival condition. -/
theorem benignHalfSixTriangleRows_arrival_safe : HalfSixArrivalTrianglesSafe benignHalfSixTriangleRows := by
  constructor
  · intro v pattern
    have terminal : v=2 := pattern.terminal.symm.trans (benignHalfSixBridge_fields pattern.triangle).2.2.2
    have order := (benignHalfSixCycle_fields _ _ _ _ _ _ pattern.outStep pattern.middleStep pattern.inStep).2 terminal
    rw [order.1,order.2]
    decide
  · intro bridge cycle j used
    obtain ⟨arcA,arcB,river,_⟩ := benignHalfSixBridge_fields bridge
    obtain ⟨a,b,c⟩ := (benignHalfSixCycle_fields _ _ _ _ _ _ (cycle.step 0) (cycle.step 1) (cycle.step 2)).1
    have low : cycle.row j < 3 := by fin_cases j <;> first | exact a | exact b | exact c
    rcases used with same | ⟨i,same⟩
    · rw [← same,river] at low
      exact (lt_irrefl _ low)
    · have high (i : Fin 2) : 3≤bridge.arc i := by
        fin_cases i
        · change 3≤bridge.arc 0
          rw [arcA]
          decide
        · change 3≤bridge.arc 1
          rw [arcB]
          decide
      exact (not_lt_of_ge (high i)) (same.symm ▸ low)

set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
private theorem benignHalfSixRiver_support : ∀ (i : Fin 6) (x y : Fin 5),
    Before benignHalfSixTriangleRows i x y → i≠3 →
    (∀ (j : Fin 6) (z : Fin 5), Before benignHalfSixTriangleRows j x z → j=i) ∨
    (∀ (j : Fin 6) (z : Fin 5), Before benignHalfSixTriangleRows j z y → j=i) := by
  unfold SourceAudit.BeforeIn
  decide

private theorem benignHalfSixRiver_three : ∀ x y : Fin 5, Before benignHalfSixTriangleRows 3 x y → x=0 ∧ y=2 := by
  unfold SourceAudit.BeforeIn
  decide

private theorem benignHalfSixStep_zero : ∀ (i : Fin 6) (y : Fin 5),
    i≠3 → Before benignHalfSixTriangleRows i 0 y → i=4 ∧ y=1 := by
  unfold SourceAudit.BeforeIn
  decide

private theorem benignHalfSixStep_one : ∀ (i : Fin 6) (y : Fin 5),
    Before benignHalfSixTriangleRows i 1 y → i=5 ∧ y=2 := by
  unfold SourceAudit.BeforeIn
  decide

/-- This shared-terminal example is half-bridge-free at every cutoff. -/
theorem benignHalfSixTriangleRows_halfFree (cutoff : ℕ) : HalfBridgeFree (Before benignHalfSixTriangleRows) cutoff := by
  intro d _ bridge earlier
  have river : bridge.river=3 := by
    by_contra wrong
    rcases benignHalfSixRiver_support _ _ _ bridge.riverStep wrong with first | last
    · exact (bridge.river_ne_arc 0) (first _ _ (bridge.arcStep 0)).symm
    · have step : Before benignHalfSixTriangleRows (bridge.arc (Fin.last d))
          (bridge.vertex (Fin.last d).castSucc) (bridge.vertex (Fin.last (d+1))) := by
        simpa only [Fin.succ_last] using bridge.arcStep (Fin.last d)
      exact (bridge.river_ne_arc _) (last _ _ step).symm
  have ends := benignHalfSixRiver_three _ _ (river ▸ bridge.riverStep)
  have first : Before benignHalfSixTriangleRows (bridge.arc 0) 0 (bridge.vertex (0:Fin (d+1)).succ) := by
    simpa only [Fin.castSucc_zero,ends.1] using bridge.arcStep 0
  have next := benignHalfSixStep_zero _ _ (fun eq => bridge.river_ne_arc 0 (river.trans eq.symm)) first
  have positive : 0 < d := by
    by_contra! zero
    have same : (0:Fin (d+1)).succ=Fin.last (d+1) := Fin.ext (by simp only [Fin.val_succ,Fin.val_zero,Fin.val_last]; omega)
    rw [same,ends.2] at next
    exact (by decide : (2:Fin 5)≠1) next.2
  let slot : Fin (d+1) := ⟨1,by omega⟩
  have nextIndex : slot.castSucc=(0:Fin (d+1)).succ := Fin.ext (by simp [slot])
  have forward : Before benignHalfSixTriangleRows (bridge.arc slot) 1 (bridge.vertex slot.succ) := by
    simpa only [nextIndex,next.2] using bridge.arcStep slot
  have finish := benignHalfSixStep_one _ _ forward
  have reaches : slot.succ=Fin.last (d+1) := bridge.distinctVertices (finish.2.trans ends.2.symm)
  have final : slot=Fin.last d := Fin.ext (by
    have value := congrArg (fun i : Fin (d+2) => i.val) reaches
    simp only [Fin.val_succ,Fin.val_last] at value ⊢
    omega)
  rw [← final,finish.1,river] at earlier
  exact (by decide : ¬(5:Fin 6) < 3) earlier

/-- The weaker cover accepts the empty deletion on a case where the
mixed-pair cover requires an actual erasure. -/
theorem benignHalfSixTriangleRows_empty_cover_gap :
    HalfSixArrivalTriangleIncidenceCover benignHalfSixTriangleRows ∅ ∧
      ¬FullThreeTriangleIncidenceCover benignHalfSixTriangleRows ∅ := by
  have simple : ∀ i, (benignHalfSixTriangleRows i).Nodup := by decide
  have unchanged : erasePieceIncidences benignHalfSixTriangleRows ∅=benignHalfSixTriangleRows := by
    funext i
    simp [erasePieceIncidences]
  constructor
  · apply (halfSixArrivalTriangleIncidenceCover_iff_erase benignHalfSixTriangleRows simple ∅).mpr
    rw [unchanged]
    exact benignHalfSixTriangleRows_arrival_safe
  · intro cover
    have first : Before benignHalfSixTriangleRows 4 0 1 := by unfold SourceAudit.BeforeIn; decide
    have last : Before benignHalfSixTriangleRows 5 1 2 := by unfold SourceAudit.BeforeIn; decide
    have river : Before benignHalfSixTriangleRows 3 0 2 := by unfold SourceAudit.BeforeIn; decide
    let bridge := threeListBridge (by decide) (by decide) (by decide) first last river
    let cycle : DirectedRowTriangle benignHalfSixTriangleRows :=
      { row := ![0,1,2]
        distinctRows := by intro a b same; fin_cases a <;> fin_cases b <;> simp_all
        vertex := ![2,3,4]
        step := by intro i; fin_cases i <;> unfold SourceAudit.BeforeIn <;> decide }
    exact cover bridge cycle 0 (Or.inl rfl) (by simp [Bridge.AvoidsDeletedIncidences,DirectedRowTriangle.AvoidsDeletedIncidences])

/-- The case with a harmless shared row needs no interval erasure.
Every cover that hits all shared rows needs a positive charge. -/
theorem benignHalfSixSharedRowPaths_interval_cover_gap :
    HalfSixIntervalTriangleIncidenceCover benignHalfSixSharedRowPaths ∅ ∧
      ∀ deleted, HalfSixArrivalTriangleIncidenceCover benignHalfSixSharedRowPaths deleted →
        0<(pieceIncidences benignHalfSixSharedRowPaths univ ∩ deleted).card := by
  have simple : ∀ i, (benignHalfSixSharedRowPaths i).Nodup := by decide
  have unchanged : erasePieceIncidences benignHalfSixSharedRowPaths ∅=benignHalfSixSharedRowPaths := by
    funext i
    simp [erasePieceIncidences]
  constructor
  · apply (halfSixIntervalTriangleIncidenceCover_iff_erase benignHalfSixSharedRowPaths simple ∅).mpr
    rw [unchanged]
    exact benignHalfSixSharedRowPaths_interval_safe
  · intro deleted cover
    by_contra! noCharge
    have empty : pieceIncidences benignHalfSixSharedRowPaths univ ∩ deleted=∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero noCharge)
    have same : erasePieceIncidences benignHalfSixSharedRowPaths deleted=benignHalfSixSharedRowPaths := by
      funext i
      refine (erasePieceIncidences_sublist _ _ i).eq_of_length_le ((simple i).length_le_of_subset ?_)
      intro v onRow
      refine mem_erasePieceIncidences.mpr ⟨onRow,?_⟩
      intro erased
      have present : (i,v)∈pieceIncidences benignHalfSixSharedRowPaths univ ∩ deleted :=
        mem_inter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,onRow⟩,erased⟩
      rw [empty] at present
      exact Finset.notMem_empty _ present
    have separated := (halfSixArrivalTriangleIncidenceCover_iff_erase benignHalfSixSharedRowPaths simple deleted).mp cover
    rw [same] at separated
    exact benignHalfSixSharedRowPaths_not_row_separated separated.2

end SourceAudit

end OnlineReachabilityPreservers
