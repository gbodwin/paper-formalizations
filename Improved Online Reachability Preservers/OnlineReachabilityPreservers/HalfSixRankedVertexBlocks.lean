import OnlineReachabilityPreservers.HalfSixTerminalRanks

/-! Preserve half-six exclusion with arrival-monotone vertex labels. -/

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

/-- Use a copy label for each original vertex occurrence. -/
def rankedListVertexPaths {I V : Type*} (paths : I → List V) (rank : I → V → ℕ) (i : I) :
    List (V × ℕ) :=
  (paths i).map fun v => (v, rank i v)

/-- Membership in a ranked row specifies both the original occurrence and its rank. -/
theorem mem_rankedListVertexPaths {I V : Type*} {paths : I → List V} {rank : I → V → ℕ}
    {i : I} {v : V} {k : ℕ} :
    (v,k) ∈ rankedListVertexPaths paths rank i ↔ v ∈ paths i ∧ rank i v = k := by
  simp [rankedListVertexPaths]

/-- A terminal pattern survives copying when all six copy
joins hold and the two occurrences of its terminal take distinct labels. -/
def HalfSixTerminalPattern.SurvivesCopyJoins {I V W : Type*}
    [LinearOrder I] [DecidableEq V] {paths : I → List V} {v : V}
    (p : HalfSixTerminalPattern paths v) (copy : I → V → W) : Prop :=
  copy p.triangle.river (p.triangle.vertex 0) = copy (p.triangle.arc 0) (p.triangle.vertex 0) ∧
  copy (p.triangle.arc 0) (p.triangle.vertex 1) = copy (p.triangle.arc 1) (p.triangle.vertex 1) ∧
  copy (p.triangle.arc 1) v = copy (p.cycle 0) v ∧
  copy (p.cycle 0) p.firstCorner = copy (p.cycle 1) p.firstCorner ∧
  copy (p.cycle 1) p.secondCorner = copy (p.cycle 2) p.secondCorner ∧
  copy (p.cycle 2) v = copy p.triangle.river v ∧
  copy (p.triangle.arc 1) v ≠ copy p.triangle.river v

/-- The six copied vertices in the order of a surviving terminal detour. -/
def HalfSixTerminalPattern.copyVertices {I V W : Type*} [LinearOrder I] [DecidableEq V]
    {paths : I → List V} {v : V} (p : HalfSixTerminalPattern paths v) (copy : I → V → W) : Fin 6 → W :=
  ![copy p.triangle.river (p.triangle.vertex 0), copy (p.triangle.arc 1) (p.triangle.vertex 1),
    copy (p.triangle.arc 1) v, copy (p.cycle 1) p.firstCorner,
    copy (p.cycle 2) p.secondCorner, copy p.triangle.river v]

/-- A terminal pattern survives vertex relabeling when all six copy
joins hold and the two occurrences of its terminal take distinct labels. -/
def HalfSixTerminalPattern.SurvivesRankedVertexBlocks {I V : Type*}
    [LinearOrder I] [DecidableEq V] {paths : I → List V} {v : V}
    (p : HalfSixTerminalPattern paths v) (rank : I → V → ℕ) : Prop :=
  rank p.triangle.river (p.triangle.vertex 0) = rank (p.triangle.arc 0) (p.triangle.vertex 0) ∧
  rank (p.triangle.arc 0) (p.triangle.vertex 1) = rank (p.triangle.arc 1) (p.triangle.vertex 1) ∧
  rank (p.triangle.arc 1) v = rank (p.cycle 0) v ∧
  rank (p.cycle 0) p.firstCorner = rank (p.cycle 1) p.firstCorner ∧
  rank (p.cycle 1) p.secondCorner = rank (p.cycle 2) p.secondCorner ∧
  rank (p.cycle 2) v = rank p.triangle.river v ∧
  rank (p.triangle.arc 1) v ≠ rank p.triangle.river v

/-- Whenever an opposite comparison survives at its shared middle copy,
its two outer occurrences use the same copy as well. -/
def RankedOppositeReturnsStayTogether {I V : Type*} [LinearOrder I] [DecidableEq V]
    (paths : I → List V) (rank : I → V → ℕ) : Prop :=
  ∀ ⦃i j x y⦄, Before paths i x y → Before paths j y x →
    rank i y = rank j y → rank i x = rank j x

/-- When opposite returns agree at both ends, a new obstruction gives
a terminal pattern with six distinct copied vertices. -/
theorem rankedListVertexPaths_halfFree_six_of_aligned_opposite_returns {I V : Type*}
    [LinearOrder I] [DecidableEq V] {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (rank : I → V → ℕ) (align : RankedOppositeReturnsStayTogether paths rank)
    (safe : ∀ v (p : HalfSixTerminalPattern paths v), ¬ (p.SurvivesRankedVertexBlocks rank ∧
      Function.Injective (p.copyVertices fun i u => (u,rank i u)))) :
    HalfBridgeFree (Before (rankedListVertexPaths paths rank)) 6 := by
  let copies := rankedListVertexPaths paths rank
  have project (i : I) : (copies i).map Prod.fst = paths i := by
    simp [copies, rankedListVertexPaths, Function.comp_def]
  have step {i x y} (h : Before copies i x y) : Before paths i x.1 y.1 := by
    have mapped := listBefore_map Prod.fst ((project i).symm ▸ simple i) h
    rw [funext project] at mapped
    exact mapped
  have noReturn {i j x y z} (first : Before copies i x y) (last : Before copies j y z)
      (same : x.1 = z.1) : x = z := by
    have f := step first
    have l : Before paths j y.1 x.1 := same.symm ▸ step last
    have right : rank i y.1 = rank j y.1 :=
      ((mem_rankedListVertexPaths.mp first.2.1).2).trans ((mem_rankedListVertexPaths.mp last.1).2).symm
    have left := align f l right
    exact Prod.ext same (((mem_rankedListVertexPaths.mp first.1).2).symm.trans
      (left.trans (same.symm ▸ (mem_rankedListVertexPaths.mp last.2.1).2)))
  have localRank {i x} (on : x ∈ copies i) : rank i x.1 = x.2 := by
    obtain ⟨v,k⟩ := x
    exact (mem_rankedListVertexPaths.mp on).2
  intro k hk b earlier
  by_cases small : k ≤ 3
  · have five : HalfBridgeFree (Before paths) 5 := fun _ h => free (h.trans (by decide))
    exact (five.split_list_vertices_five_of_no_split_return Prod.fst (fun {_ _ _} => step)
      (fun {_ _ _ _ _} => noReturn)) (by omega) b earlier
  have six : k = 4 := by omega
  subst k
  have terminal := (free.project_half_six_terminal_collision Prod.fst (fun {_ _ _} => step)
    (fun {_ _ _ _ _} => noReturn) b earlier).1
  let v := (b.vertex 5).1
  let p : HalfSixTerminalPattern paths v :=
    HalfSixTerminalPattern.ofBridge b Prod.fst (fun {_ _ _} => step) terminal earlier
  have river : rank p.triangle.river v = (b.vertex 5).2 := localRank b.riverStep.2.1
  have prefixEnd : rank (p.triangle.arc 1) v = (b.vertex 2).2 := by
    change rank (b.arc 1) (b.vertex 5).1 = _
    rw [← terminal]
    exact localRank (b.arcStep 1).2.1
  have out : rank (p.cycle 0) v = (b.vertex 2).2 := by
    change rank (b.arc 2) (b.vertex 5).1 = _
    rw [← terminal]
    exact localRank (b.arcStep 2).1
  have into : rank (p.cycle 2) v = (b.vertex 5).2 := localRank (b.arcStep 4).2.1
  have join {i j : I} {x : V × ℕ} (a : x ∈ copies i) (b : x ∈ copies j) : rank i x.1 = rank j x.1 :=
    (localRank a).trans (localRank b).symm
  have asCopy {i : I} {x : V × ℕ} (on : x ∈ copies i) : (x.1,rank i x.1) = x :=
    Prod.ext rfl (localRank on)
  have agrees : p.copyVertices (fun i u => (u,rank i u)) = b.vertex := by
    funext i
    fin_cases i
    · exact asCopy b.riverStep.1
    · exact asCopy (b.arcStep 1).1
    · exact Prod.ext terminal.symm prefixEnd
    · exact asCopy (b.arcStep 3).1
    · exact asCopy (b.arcStep 4).1
    · exact asCopy b.riverStep.2.1
  apply safe v p
  refine ⟨⟨?_,?_,prefixEnd.trans out.symm,?_,?_,into.trans river.symm,?_⟩,agrees.symm ▸ b.distinctVertices⟩
  · exact join b.riverStep.1 (b.arcStep 0).1
  · exact join (b.arcStep 0).2.1 (b.arcStep 1).1
  · exact join (b.arcStep 2).2.1 (b.arcStep 3).1
  · exact join (b.arcStep 3).2.1 (b.arcStep 4).1
  · intro eq
    exact (by decide : (2 : Fin 6) ≠ 5)
      (b.distinctVertices (Prod.ext terminal (prefixEnd.symm.trans (eq.trans river))))

/-- An obstruction in individually relabeled rows gives one surviving
terminal pattern in the original simple half-six-free family. -/
theorem rankedListVertexPaths_halfFree_six_of_no_surviving_pattern {I V : Type*}
    [LinearOrder I] [DecidableEq V] {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (rank : I → V → ℕ)
    (safe : ∀ v (p : HalfSixTerminalPattern paths v), ¬ p.SurvivesRankedVertexBlocks rank) :
    HalfBridgeFree (Before (rankedListVertexPaths paths rank)) 6 := by
  apply rankedListVertexPaths_halfFree_six_of_aligned_opposite_returns simple free rank
  · intro i j x y first last _
    by_cases same : i = j
    · subst j
      rfl
    · exact (listBefore_ne first (unique same first.1 last.2.1 first.2.1 last.1)).elim
  · exact fun v p live => safe v p live.1

/-- For a backward terminal pattern, the two joins at the terminal
cannot both survive if its two required copies differ. -/
theorem rankedListVertexPaths_halfFree_six_of_terminal_joins {I V : Type*}
    [LinearOrder I] [DecidableEq V] {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (rank : I → V → ℕ) (ordered : ∀ v, Monotone (fun i => rank i v))
    (safe : ∀ v (p : HalfSixTerminalPattern paths v), p.cycle 2 < p.cycle 0 →
      rank (p.cycle 2) v = rank p.triangle.river v →
      rank (p.triangle.arc 1) v = rank (p.cycle 0) v →
      rank (p.triangle.arc 1) v = rank p.triangle.river v) :
    HalfBridgeFree (Before (rankedListVertexPaths paths rank)) 6 := by
  apply rankedListVertexPaths_halfFree_six_of_no_surviving_pattern simple free (fun {_ _ _ _} => unique) rank
  intro v p live
  obtain ⟨_,_,out,_,_,into,split⟩ := live
  apply split
  by_cases backward : p.cycle 2 < p.cycle 0
  · exact safe v p backward into out
  · have upper : rank (p.triangle.arc 1) v ≤ rank p.triangle.river v := by
      rw [out,← into]
      exact ordered v (le_of_not_gt backward)
    have lower : rank p.triangle.river v ≤ rank (p.triangle.arc 1) v :=
      ordered v (le_of_not_gt (free (by decide) p.triangle))
    exact le_antisymm upper lower

section RankedCopyLifts

variable {I V : Type*} [LinearOrder I] [DecidableEq V]
variable {paths : I → List V} {rank : I → V → ℕ}

omit [LinearOrder I] in
private theorem lift_step {i : I} {x y : V × ℕ}
    (hx : x ∈ rankedListVertexPaths paths rank i) (hy : y ∈ rankedListVertexPaths paths rank i)
    (simple : (paths i).Nodup) (step : Before paths i x.fst y.fst) :
    Before (rankedListVertexPaths paths rank) i x y := by
  let : BEq (V × ℕ) := instBEqOfDecidableEq
  let row := rankedListVertexPaths paths rank i
  have projected : row.map Prod.fst = paths i := by simp [row,rankedListVertexPaths,Function.comp_def]
  have pos (z : V × ℕ) (hz : z ∈ row) : (paths i).idxOf z.fst = row.idxOf z := by
    have fit := List.idxOf_lt_length_of_mem hz
    have fitMap : row.idxOf z < (row.map Prod.fst).length := by
      simpa only [List.length_map] using fit
    have simpleMap : (row.map Prod.fst).Nodup := projected.symm ▸ simple
    have on := simpleMap.idxOf_getElem (i := row.idxOf z) fitMap
    rw [List.getElem_map, List.getElem_idxOf fit,projected] at on
    exact on
  refine ⟨hx,hy,?_⟩
  change row.idxOf x < row.idxOf y
  rw [← pos x hx,← pos y hy]
  exact step.2.2

/-- A terminal pattern with surviving joins and six distinct copied
vertices gives a size-six half-bridge. -/
theorem HalfSixTerminalPattern.not_halfFree_of_copy_joins_and_distinct {I V W : Type*}
    [LinearOrder I] [DecidableEq V] [DecidableEq W] {paths : I → List V} {rows : I → List W}
    {v : V} (p : HalfSixTerminalPattern paths v) (copy : I → V → W)
    (lifts : ∀ ⦃i x y⦄, Before paths i x y → Before rows i (copy i x) (copy i y))
    (live : p.SurvivesCopyJoins copy) (distinctVertices : Function.Injective (p.copyVertices copy)) : ¬ HalfBridgeFree (Before rows) 6 := by
  let b := p.triangle
  have terminal : b.vertex (Fin.last 2) = v := p.terminal
  have river : Before paths b.river (b.vertex 0) v := terminal ▸ b.riverStep
  have first : Before paths (b.arc 0) (b.vertex 0) (b.vertex 1) := b.arcStep 0
  have second : Before paths (b.arc 1) (b.vertex 1) v := terminal ▸ b.arcStep 1
  obtain ⟨join0, join1, join2, join3, join4, join5, split⟩ := live
  let x0 := copy b.river (b.vertex 0)
  let x1 := copy (b.arc 1) (b.vertex 1)
  let x2 := copy (b.arc 1) v
  let x3 := copy (p.cycle 1) p.firstCorner
  let x4 := copy (p.cycle 2) p.secondCorner
  let x5 := copy b.river v
  have joinsAtStart : copy b.river (b.vertex 0) = copy (b.arc 0) (b.vertex 0) := join0
  have joinsInPrefix : copy (b.arc 0) (b.vertex 1) = copy (b.arc 1) (b.vertex 1) := join1
  have joinsAtPrefix : copy (b.arc 1) v = copy (p.cycle 0) v := join2
  have joinsAtRiver : copy (p.cycle 2) v = copy b.river v := join5
  let arcs : Fin 5 → I := ![b.arc 0, b.arc 1, p.cycle 0, p.cycle 1, p.cycle 2]
  have distinctArcs : Function.Injective arcs := by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp [arcs] at same ⊢ <;>
      first
      | exact (by decide : (0 : Fin 2) ≠ 1) (b.distinctArcs same)
      | exact (by decide : (1 : Fin 2) ≠ 0) (b.distinctArcs same)
      | exact p.arc_ne_cycle _ _ same
      | exact p.arc_ne_cycle _ _ same.symm
      | exact (by decide : (0 : Fin 3) ≠ 1) (p.distinctCycleRows same)
      | exact (by decide : (0 : Fin 3) ≠ 2) (p.distinctCycleRows same)
      | exact (by decide : (1 : Fin 3) ≠ 0) (p.distinctCycleRows same)
      | exact (by decide : (1 : Fin 3) ≠ 2) (p.distinctCycleRows same)
      | exact (by decide : (2 : Fin 3) ≠ 0) (p.distinctCycleRows same)
      | exact (by decide : (2 : Fin 3) ≠ 1) (p.distinctCycleRows same)
  have river_ne_arc (i : Fin 5) : b.river ≠ arcs i := by
    fin_cases i
    · exact b.river_ne_arc 0
    · exact b.river_ne_arc 1
    · exact p.river_ne_cycle 0
    · exact p.river_ne_cycle 1
    · exact p.river_ne_cycle 2
  let witness : Bridge (Before rows) 4 := by
    refine ⟨p.copyVertices copy, arcs, b.river, distinctVertices, distinctArcs, river_ne_arc,
      lifts river, ?_⟩
    intro i
    fin_cases i
    · change Before rows (b.arc 0) x0 x1
      simpa only [x0,x1,joinsAtStart,← joinsInPrefix] using lifts first
    · exact lifts second
    · change Before rows (p.cycle 0) x2 x3
      simpa only [x2,x3,joinsAtPrefix,← join3] using lifts p.outStep
    · change Before rows (p.cycle 1) x3 x4
      simpa only [x3,x4,← join4] using lifts p.middleStep
    · change Before rows (p.cycle 2) x4 x5
      simpa only [x4,x5,← joinsAtRiver] using lifts p.inStep
  exact fun free => free (by decide) witness p.earlier

/-- A terminal pattern with surviving joins and six distinct copied
vertices gives a size-six half-bridge. -/
theorem HalfSixTerminalPattern.not_halfFree_of_copy_joins {I V W : Type*}
    [LinearOrder I] [DecidableEq V] [DecidableEq W] {paths : I → List V} {rows : I → List W}
    {v : V} (p : HalfSixTerminalPattern paths v) (copy : I → V → W) (project : W → V)
    (projects : ∀ i x, project (copy i x) = x)
    (lifts : ∀ ⦃i x y⦄, Before paths i x y → Before rows i (copy i x) (copy i y))
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (live : p.SurvivesCopyJoins copy) : ¬ HalfBridgeFree (Before rows) 6 := by
  let b := p.triangle
  have terminal : b.vertex (Fin.last 2) = v := p.terminal
  have river : Before paths b.river (b.vertex 0) v := terminal ▸ b.riverStep
  have first : Before paths (b.arc 0) (b.vertex 0) (b.vertex 1) := b.arcStep 0
  have second : Before paths (b.arc 1) (b.vertex 1) v := terminal ▸ b.arcStep 1
  obtain ⟨join0, join1, join2, join3, join4, join5, split⟩ := live
  let x0 := copy b.river (b.vertex 0)
  let x1 := copy (b.arc 1) (b.vertex 1)
  let x2 := copy (b.arc 1) v
  let x3 := copy (p.cycle 1) p.firstCorner
  let x4 := copy (p.cycle 2) p.secondCorner
  let x5 := copy b.river v
  have apart : x2 ≠ x5 := split
  have xa : b.vertex 0 ≠ p.firstCorner := by
    intro equal
    have same := unique (p.river_ne_cycle 0) river.1 (equal ▸ p.outStep.2.1)
      river.2.1 p.outStep.1
    exact listBefore_ne river same
  have xb : b.vertex 0 ≠ p.secondCorner := by
    intro equal
    have same := unique (p.river_ne_cycle 2) river.1 (equal ▸ p.inStep.1)
      river.2.1 p.inStep.2.1
    exact listBefore_ne river same
  have ya : b.vertex 1 ≠ p.firstCorner := by
    intro equal
    have same := unique (p.arc_ne_cycle 1 0) second.1 (equal ▸ p.outStep.2.1)
      second.2.1 p.outStep.1
    exact listBefore_ne second same
  have yb : b.vertex 1 ≠ p.secondCorner := by
    intro equal
    have same := unique (p.arc_ne_cycle 1 2) second.1 (equal ▸ p.inStep.1)
      second.2.1 p.inStep.2.1
    exact listBefore_ne second same
  let old : Fin 5 → V := ![b.vertex 0, b.vertex 1, v, p.firstCorner, p.secondCorner]
  have oldInj : Function.Injective old := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [old] at eq ⊢ <;>
      first
      | exact listBefore_ne first eq
      | exact listBefore_ne first eq.symm
      | exact listBefore_ne river eq
      | exact listBefore_ne river eq.symm
      | exact listBefore_ne second eq
      | exact listBefore_ne second eq.symm
      | exact listBefore_ne p.outStep eq
      | exact listBefore_ne p.outStep eq.symm
      | exact listBefore_ne p.middleStep eq
      | exact listBefore_ne p.middleStep eq.symm
      | exact listBefore_ne p.inStep eq
      | exact listBefore_ne p.inStep eq.symm
      | exact xa eq
      | exact xa eq.symm
      | exact xb eq
      | exact xb eq.symm
      | exact ya eq
      | exact ya eq.symm
      | exact yb eq
      | exact yb eq.symm
  let vertices : Fin 6 → W := ![x0, x1, x2, x3, x4, x5]
  let forget : Fin 6 → Fin 5 := ![0, 1, 2, 3, 4, 2]
  have projection (i : Fin 6) : project (vertices i) = old (forget i) := by
    fin_cases i <;> simp [vertices,old,forget,x0,x1,x2,x3,x4,x5,projects]
  have distinctVertices : Function.Injective vertices := by
    intro i j same
    have eq := oldInj ((projection i).symm.trans ((congrArg project same).trans (projection j)))
    fin_cases i <;> fin_cases j <;> simp [forget] at eq ⊢ <;>
      first | exact apart same | exact apart same.symm
  exact p.not_halfFree_of_copy_joins_and_distinct copy (fun {i x y} step => @lifts i x y step)
    ⟨join0,join1,join2,join3,join4,join5,split⟩ distinctVertices

/-- A surviving terminal pattern gives the size-six bridge directly. -/
theorem HalfSixTerminalPattern.not_halfFree_rankedVertexBlocks {v : V} (p : HalfSixTerminalPattern paths v)
    (rank : I → V → ℕ)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (live : p.SurvivesRankedVertexBlocks rank) :
    ¬ HalfBridgeFree (Before (rankedListVertexPaths paths rank)) 6 := by
  let copy (i : I) (u : V) := (u,rank i u)
  have lifts {i x y} (step : Before paths i x y) :
      Before (rankedListVertexPaths paths rank) i (copy i x) (copy i y) :=
    lift_step (mem_rankedListVertexPaths.mpr ⟨step.1,rfl⟩)
      (mem_rankedListVertexPaths.mpr ⟨step.2.1,rfl⟩) (simple i) step
  exact p.not_halfFree_of_copy_joins copy Prod.fst (fun _ _ => rfl) (fun {_ _ _} => lifts)
    (fun {_ _ _ _} => unique) (by simpa [HalfSixTerminalPattern.SurvivesRankedVertexBlocks,
      HalfSixTerminalPattern.SurvivesCopyJoins,copy] using live)

/-- In the aligned-opposite case, a new half-six bridge is equivalent
to a surviving terminal pattern with six distinct copied vertices. -/
theorem rankedListVertexPaths_halfFree_six_iff_of_aligned_opposite_returns
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (rank : I → V → ℕ) (align : RankedOppositeReturnsStayTogether paths rank) :
    HalfBridgeFree (Before (rankedListVertexPaths paths rank)) 6 ↔
      ∀ v (p : HalfSixTerminalPattern paths v), ¬ (p.SurvivesRankedVertexBlocks rank ∧
        Function.Injective (p.copyVertices fun i u => (u,rank i u))) := by
  constructor
  · intro safe v p live
    let copy (i : I) (u : V) := (u,rank i u)
    have lifts {i x y} (step : Before paths i x y) :
        Before (rankedListVertexPaths paths rank) i (copy i x) (copy i y) :=
      lift_step (mem_rankedListVertexPaths.mpr ⟨step.1,rfl⟩)
        (mem_rankedListVertexPaths.mpr ⟨step.2.1,rfl⟩) (simple i) step
    have joins : p.SurvivesCopyJoins copy := by
      simpa [HalfSixTerminalPattern.SurvivesRankedVertexBlocks,
        HalfSixTerminalPattern.SurvivesCopyJoins,copy] using live.1
    exact p.not_halfFree_of_copy_joins_and_distinct copy (fun {_ _ _} => lifts) joins live.2 safe
  · exact rankedListVertexPaths_halfFree_six_of_aligned_opposite_returns simple free rank align

end RankedCopyLifts

/-- For simple half-six-free input with pairwise unique intersections,
row-dependent vertex copies preserve half-six exclusion exactly when no
original terminal pattern survives the six joins and terminal split. -/
theorem rankedListVertexPaths_halfFree_six_iff_no_surviving_pattern {I V : Type*}
    [LinearOrder I] [DecidableEq V] {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (rank : I → V → ℕ) :
    HalfBridgeFree (Before (rankedListVertexPaths paths rank)) 6 ↔
      ∀ v (p : HalfSixTerminalPattern paths v), ¬ p.SurvivesRankedVertexBlocks rank := by
  refine ⟨fun safe _ p survives => p.not_halfFree_rankedVertexBlocks rank simple
    (fun {_ _ _ _} => unique) survives safe,?_⟩
  exact rankedListVertexPaths_halfFree_six_of_no_surviving_pattern simple free (fun {_ _ _ _} => unique) rank

end OnlineReachabilityPreservers
