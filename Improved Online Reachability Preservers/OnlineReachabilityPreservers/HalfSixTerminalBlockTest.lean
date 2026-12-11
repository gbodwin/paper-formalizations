import OnlineReachabilityPreservers.HalfSixDisjointTriangles
import OnlineReachabilityPreservers.HalfSixUniqueSplitAudit

/-! Standard vertex blocks create a half-six bridge exactly when a terminal pattern survives. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- The degree block of an occurrence in the standard vertex split. -/
def listVertexBlockRank {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]
    (paths : I → List V) (width : ℕ) (i : I) (v : V) : ℕ :=
  (predecessors (occurrences (fun j => (paths j).toFinset) v) i).card / width

/-- Along the comparison detour all successive row intersections must
retain the same block label, and the repeated terminal must split. -/
def HalfSixTerminalPattern.SurvivesVertexBlocks {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] {paths : I → List V} {v : V}
    (p : HalfSixTerminalPattern paths v) (width : ℕ) : Prop :=
  let rank := listVertexBlockRank paths width
  rank p.triangle.river (p.triangle.vertex 0) = rank (p.triangle.arc 0) (p.triangle.vertex 0) ∧
  rank (p.triangle.arc 0) (p.triangle.vertex 1) = rank (p.triangle.arc 1) (p.triangle.vertex 1) ∧
  rank (p.triangle.arc 1) v = rank (p.cycle 0) v ∧
  rank (p.cycle 0) p.firstCorner = rank (p.cycle 1) p.firstCorner ∧
  rank (p.cycle 1) p.secondCorner = rank (p.cycle 2) p.secondCorner ∧
  rank (p.cycle 2) v = rank p.triangle.river v ∧
  rank (p.triangle.arc 1) v ≠ rank p.triangle.river v

section
variable {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]
variable {paths : I → List V} {width : ℕ}

private def inCopy {i : I} {v : V} (h : v ∈ paths i) : ListVertexBlockIndex paths width :=
  vertexCopy (fun j => (paths j).toFinset) width i ⟨v, List.mem_toFinset.mpr h⟩

private theorem inCopy_mem {i : I} {v : V} (h : v ∈ paths i) :
    inCopy (width := width) h ∈ splitListVertices paths width i :=
  List.mem_map.mpr ⟨⟨v, h⟩, List.mem_attach _ _, rfl⟩

private theorem inCopy_eq_iff {i j : I} {v : V} (hi : v ∈ paths i) (hj : v ∈ paths j) :
    inCopy (width := width) hi = inCopy (width := width) hj ↔
      listVertexBlockRank paths width i v = listVertexBlockRank paths width j v := by
  constructor
  · exact congrArg (fun x : ListVertexBlockIndex paths width => x.2.val)
  · intro eq
    exact congrArg (Sigma.mk v) (Fin.ext eq)

private theorem blockRank_of_mem {i : I} {x : ListVertexBlockIndex paths width}
    (on : x ∈ splitListVertices paths width i) :
    listVertexBlockRank paths width i x.fst = x.2.val := by
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp on
  rfl

private theorem lift_step {i : I} {x y : ListVertexBlockIndex paths width}
    (hx : x ∈ splitListVertices paths width i) (hy : y ∈ splitListVertices paths width i)
    (simple : (paths i).Nodup) (step : Before paths i x.fst y.fst) :
    Before (splitListVertices paths width) i x y := by
  let row := splitListVertices paths width i
  have pos (z : ListVertexBlockIndex paths width) (hz : z ∈ row) :
      (paths i).idxOf z.fst = row.idxOf z := by
    have fit := List.idxOf_lt_length_of_mem hz
    have fitMap : row.idxOf z < (row.map (fun v => v.fst)).length := by
      rw [List.length_map]
      exact fit
    have simpleMap : (row.map (fun v => v.fst)).Nodup := (splitListVertices_project paths width i).symm ▸ simple
    have on := simpleMap.idxOf_getElem (i := row.idxOf z) fitMap
    rw [List.getElem_map, List.getElem_idxOf fit] at on
    change ((splitListVertices paths width i).map (fun v => v.fst)).idxOf z.fst = _ at on
    rw [splitListVertices_project] at on
    exact on
  refine ⟨hx, hy, ?_⟩
  change row.idxOf x < row.idxOf y
  rw [← pos x hx, ← pos y hy]
  exact step.2.2

/-- A surviving terminal pattern gives the size-six bridge directly. -/
theorem HalfSixTerminalPattern.not_halfFree_vertexBlocks {v : V} (p : HalfSixTerminalPattern paths v)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (live : p.SurvivesVertexBlocks width) :
    ¬ HalfBridgeFree (Before (splitListVertices paths width)) 6 := by
  let b := p.triangle
  have terminal : b.vertex (Fin.last 2) = v := p.terminal
  have river : Before paths b.river (b.vertex 0) v := terminal ▸ b.riverStep
  have first : Before paths (b.arc 0) (b.vertex 0) (b.vertex 1) := b.arcStep 0
  have second : Before paths (b.arc 1) (b.vertex 1) v := terminal ▸ b.arcStep 1
  obtain ⟨join0, join1, join2, join3, join4, join5, split⟩ := live
  let x0 := inCopy (width := width) river.1
  let x1 := inCopy (width := width) second.1
  let x2 := inCopy (width := width) second.2.1
  let x3 := inCopy (width := width) p.middleStep.1
  let x4 := inCopy (width := width) p.inStep.1
  let x5 := inCopy (width := width) river.2.1
  have apart : x2 ≠ x5 := fun eq => split ((inCopy_eq_iff second.2.1 river.2.1).mp eq)
  have sameCopy {i j : I} {u : V} (hi : u ∈ paths i) (hj : u ∈ paths j)
      (eq : listVertexBlockRank paths width i u = listVertexBlockRank paths width j u) :
      inCopy (width := width) hi ∈ splitListVertices paths width j := by
    rw [(inCopy_eq_iff hi hj).mpr eq]
    exact inCopy_mem hj
  have keep0 : x0 ∈ splitListVertices paths width (b.arc 0) := sameCopy river.1 first.1 join0
  have keep1 : x1 ∈ splitListVertices paths width (b.arc 0) := sameCopy second.1 first.2.1 join1.symm
  have keep2 : x2 ∈ splitListVertices paths width (p.cycle 0) := sameCopy second.2.1 p.outStep.1 join2
  have keep3 : x3 ∈ splitListVertices paths width (p.cycle 0) :=
    sameCopy p.middleStep.1 p.outStep.2.1 join3.symm
  have keep4 : x4 ∈ splitListVertices paths width (p.cycle 1) :=
    sameCopy p.inStep.1 p.middleStep.2.1 join4.symm
  have keep5 : x5 ∈ splitListVertices paths width (p.cycle 2) :=
    sameCopy river.2.1 p.inStep.2.1 join5.symm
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
  let vertices : Fin 6 → ListVertexBlockIndex paths width := ![x0, x1, x2, x3, x4, x5]
  let arcs : Fin 5 → I := ![b.arc 0, b.arc 1, p.cycle 0, p.cycle 1, p.cycle 2]
  let forget : Fin 6 → Fin 5 := ![0, 1, 2, 3, 4, 2]
  have projection (i : Fin 6) : (vertices i).fst = old (forget i) := by
    fin_cases i <;> rfl
  have distinctVertices : Function.Injective vertices := by
    intro i j same
    have eq := oldInj ((projection i).symm.trans ((congrArg Sigma.fst same).trans (projection j)))
    fin_cases i <;> fin_cases j <;> simp [forget] at eq ⊢ <;>
      first | exact apart same | exact apart same.symm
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
  let witness : Bridge (Before (splitListVertices paths width)) 4 := by
    refine ⟨vertices, arcs, b.river, distinctVertices, distinctArcs, river_ne_arc,
      lift_step (inCopy_mem river.1) (inCopy_mem river.2.1) (simple b.river) river, ?_⟩
    intro i
    fin_cases i
    · exact lift_step keep0 keep1 (simple (b.arc 0)) first
    · exact lift_step (inCopy_mem second.1) (inCopy_mem second.2.1) (simple (b.arc 1)) second
    · exact lift_step keep2 keep3 (simple (p.cycle 0)) p.outStep
    · exact lift_step (inCopy_mem p.middleStep.1) keep4 (simple (p.cycle 1)) p.middleStep
    · exact lift_step (inCopy_mem p.inStep.1) keep5 (simple (p.cycle 2)) p.inStep
  exact fun free => free (by decide) witness p.earlier

/-- At cutoff six, an obstruction surviving deletion provides an original
terminal pattern and its two distinct, retained terminal occurrences. -/
theorem halfFree_six_of_no_retained_terminal_pattern
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    {kept : I → List (ListVertexBlockIndex paths width)}
    (sublist : ∀ i, (kept i).Sublist (splitListVertices paths width i))
    (safe : ∀ v (p : HalfSixTerminalPattern paths v), p.SurvivesVertexBlocks width →
      ∀ ⦃earlier later : ListVertexBlockIndex paths width⦄, earlier.fst = v → later.fst = v →
      earlier.snd.val < later.snd.val →
      earlier ∈ kept (p.cycle 2) → later ∈ kept (p.cycle 0) →
      earlier ∈ kept p.triangle.river → later ∈ kept (p.triangle.arc 1) → False) :
    HalfBridgeFree (Before kept) 6 := by
  intro k size b early
  let vertex (j : Fin (k+2)) := (b.vertex j).fst
  have step {i x y} (h : Before kept i x y) :
      Before paths i x.fst y.fst :=
    splitListVertices_step (simple i)
      (listBefore_of_sublist (splitListVertices_simple paths width i (simple i)) (sublist i) h)
  have noReturn {i j x y z} (first : Before kept i x y)
      (last : Before kept j y z) (same : x.fst = z.fst) : x = z := by
    have f := step first
    have l : Before paths j y.fst x.fst := same.symm ▸ step last
    by_cases eq : i = j
    · subst j
      exact (lt_asymm f.2.2 l.2.2).elim
    · exact (listBefore_ne f (unique eq f.1 l.2.1 f.2.1 l.1)).elim
  by_cases short : k ≤ 3
  · have five : HalfBridgeFree (Before paths) 5 := fun _ h => free (h.trans (by decide))
    exact (five.split_list_vertices_five_of_no_split_return (·.fst)
      (fun {_ _ _} => step) (fun {_ _ _ _ _} => noReturn)) (by omega) b early
  have exactSize : k = 4 := by omega
  subst k
  have ⟨terminal, arrives⟩ := free.project_half_six_terminal_collision (·.fst)
    (fun {_ _ _} => step) (fun {_ _ _ _ _} => noReturn) b early
  change vertex 2 = vertex 5 at terminal
  let pattern : HalfSixTerminalPattern paths (vertex 5) :=
    HalfSixTerminalPattern.ofBridge b (·.fst) (fun {_ _ _} => step) terminal early
  have rank_join {i j : I} {w : ListVertexBlockIndex paths width}
      (hi : w ∈ kept i) (hj : w ∈ kept j) :
      listVertexBlockRank paths width i w.fst = listVertexBlockRank paths width j w.fst :=
    (blockRank_of_mem ((sublist i).subset hi)).trans (blockRank_of_mem ((sublist j).subset hj)).symm
  have rankPrefix : listVertexBlockRank paths width (b.arc 1) (vertex 2) = (b.vertex 2).snd.val :=
    blockRank_of_mem ((sublist (b.arc 1)).subset (b.arcStep 1).2.1)
  have rankRiver : listVertexBlockRank paths width b.river (vertex 5) = (b.vertex 5).snd.val :=
    blockRank_of_mem ((sublist b.river).subset b.riverStep.2.1)
  have rankPrefixAtTerminal : listVertexBlockRank paths width (b.arc 1) (vertex 5) = (b.vertex 2).snd.val :=
    (congrArg (listVertexBlockRank paths width (b.arc 1)) terminal.symm).trans rankPrefix
  have copyRanksApart : (b.vertex 5).snd.val ≠ (b.vertex 2).snd.val := by
    intro ranks
    have identify {x y : ListVertexBlockIndex paths width} (labels : x.fst = y.fst)
        (ranks : x.2.val = y.2.val) : x = y := by
      obtain ⟨x, rx⟩ := x
      obtain ⟨y, ry⟩ := y
      change x = y at labels
      subst y
      exact congrArg (Sigma.mk x) (Fin.ext ranks)
    exact (by decide : (5 : Fin 6) ≠ 2) (b.distinctVertices (identify terminal.symm ranks))
  have survives : pattern.SurvivesVertexBlocks width := by
    refine ⟨rank_join b.riverStep.1 (b.arcStep 0).1, rank_join (b.arcStep 0).2.1 (b.arcStep 1).1,
      ?_, rank_join (b.arcStep 2).2.1 (b.arcStep 3).1, rank_join (b.arcStep 3).2.1 (b.arcStep 4).1,
      rank_join (b.arcStep 4).2.1 b.riverStep.2.1, ?_⟩
    · change listVertexBlockRank paths width (b.arc 1) (vertex 5) =
        listVertexBlockRank paths width (b.arc 2) (vertex 5)
      rw [← terminal]
      exact rank_join (b.arcStep 1).2.1 (b.arcStep 2).1
    · intro eq
      change listVertexBlockRank paths width (b.arc 1) (vertex 5) =
        listVertexBlockRank paths width b.river (vertex 5) at eq
      exact copyRanksApart (rankRiver.symm.trans (eq.symm.trans rankPrefixAtTerminal))
  have ranks : (b.vertex 5).snd.val < (b.vertex 2).snd.val := by
    refine lt_of_le_of_ne ?_ copyRanksApart
    calc
      (b.vertex 5).snd.val = listVertexBlockRank paths width b.river (vertex 5) := rankRiver.symm
      _ ≤ listVertexBlockRank paths width (b.arc 1) (vertex 5) :=
        Nat.div_le_div_right (predecessor_count_mono _ arrives.le)
      _ = (b.vertex 2).snd.val := rankPrefixAtTerminal
  exact safe (vertex 5) pattern survives rfl terminal ranks (b.arcStep 4).2.1 (b.arcStep 2).1
    b.riverStep.2.1 (b.arcStep 1).2.1

/-- For simple paths with unique pairwise intersections, standard degree
blocks preserve half-six exclusion exactly when no terminal pattern
retains all joins while splitting its two terminal copies. -/
theorem splitListVertices_halfFree_six_iff_no_surviving_terminal_pattern
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y) :
    HalfBridgeFree (Before (splitListVertices paths width)) 6 ↔
      ∀ v (p : HalfSixTerminalPattern paths v), ¬ p.SurvivesVertexBlocks width := by
  refine ⟨fun safe _ p survives => p.not_halfFree_vertexBlocks simple (fun {_ _ _ _} => unique) survives safe, ?_⟩
  intro safe
  apply halfFree_six_of_no_retained_terminal_pattern simple free (fun {_ _ _ _} => unique)
    (fun _ => List.Sublist.refl _)
  intro v pattern survives
  exact (safe v pattern survives).elim

end

/-- Check terminal motifs at the chosen vertex width and return intervals
only on the copies that reach the path-splitting stage. -/
theorem listRegularizedPaths_halfFree_six_of_terminal_blocks_and_copied_intervals {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V] {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {a b x y}, a ≠ b → x ∈ paths a → x ∈ paths b → y ∈ paths a → y ∈ paths b → x = y)
    (D L : ℕ)
    (terminal : ∀ v (p : HalfSixTerminalPattern paths v), ¬ p.SurvivesVertexBlocks D)
    (interval : FullThreeReturnIntervalsAvoidDirectedTriangles (splitListVertices paths D)) :
    HalfBridgeFree (Before (listRegularizedPaths paths D L)) 6 := by
  let copies := splitListVertices paths D
  let pieces := splitListPaths copies L
  let parent : ListBlockIndex copies L → I := Sigma.fst
  have copiedFree : HalfBridgeFree (Before copies) 6 :=
    (splitListVertices_halfFree_six_iff_no_surviving_terminal_pattern simple free
      (fun {_ _ _ _} => unique)).mpr terminal
  have copiedUnique {a b x y} (different : a ≠ b) (xa : x ∈ copies a) (xb : x ∈ copies b)
      (ya : y ∈ copies a) (yb : y ∈ copies b) : x = y :=
    splitListVertices_unique simple (fun {_ _ _ _} => unique) different xa xb ya yb
  have step {i x y} (h : Before pieces i x y) : Before copies (parent i) x y :=
    listBefore_of_sublist (paths := fun j : ListBlockIndex copies L => copies j.fst)
      (splitListVertices_simple paths D i.fst (simple i.fst)) List.filter_sublist h
  have together {i j q x y} (_same : parent i = parent j) (different : parent i ≠ parent q)
      (old : Before copies (parent i) x y) (back : Before pieces q y x)
      (_left : x ∈ pieces i) (_right : y ∈ pieces j) : i = j := by
    have reverse := step back
    exact (listBefore_ne old (copiedUnique different old.1 reverse.2.1 old.2.1 reverse.1)).elim
  have noReturn : NoCrossedTwoStepReturnWithThreeInterval copies pieces parent := by
    intro i j a c x y z _ _ otherA otherC distinct _ _ reverse first last bridge
    obtain ⟨b, usesInterval⟩ := bridge
    let cycle := DirectedRowTriangle.ofSteps distinct otherA.symm otherC.symm (step first) (step last) reverse
    exact interval b cycle 2 usesInterval
  exact copiedFree.split_list_paths_six_of_no_crossed_two_step_with_three_interval parent
    (block_parent_mono (fun i => (copies i).toFinset) L) (fun {_ _ _} => step)
    (fun {_ _ _} => splitListPaths_disjoint) (fun {_ _ _ _ _} => together)
    (fun {_ _} => contiguousBlocks_separated) noReturn

/-- Neither return interval can fit in a row of length at most three. -/
theorem fullThreeReturnIntervalsAvoidDirectedTriangles_of_short_rows {I V : Type*}
    [DecidableEq V] {paths : I → List V} (short : ∀ i, (paths i).length ≤ 3) :
    FullThreeReturnIntervalsAvoidDirectedTriangles paths := by
  intro b cycle j hit
  have notFour {i x y z w} (first : Before paths i x y) (middle : Before paths i y z)
      (last : Before paths i z w) : False := by
    have a := first.2.2
    have c := middle.2.2
    have d := last.2.2
    have fit := List.idxOf_lt_length_of_mem last.2.1
    have le := short i
    omega
  rcases hit with ⟨i, same, first, last⟩ | ⟨_, first, middle, last⟩
  · exact notFour first (same ▸ b.arcStep i) last
  · exact notFour first middle last

namespace SourceAudit

private def terminalSource : Fin 8 → Fin 16 := ![4, 0, 2, 2, 0, 1, 2, 3]
private def terminalTarget : Fin 8 → Fin 16 := ![2, 2, 5, 6, 1, 2, 3, 4]

private instance (i : Fin 8) (x y : Fin 16) : Decidable (Before uniqueTerminalRows i x y) := by
  unfold BeforeIn
  infer_instance

set_option maxRecDepth 20000 in
private theorem terminal_comparison : ∀ (i : Fin 8) (x y : Fin 16),
    Before uniqueTerminalRows i x y ↔ x = terminalSource i ∧ y = terminalTarget i := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem terminal_triangle_shape : ∀ (r a b : Fin 8),
    terminalSource r = terminalSource a → terminalTarget a = terminalSource b →
    terminalTarget r = terminalTarget b → r = 1 ∧ a = 4 ∧ b = 5 := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem terminal_cycle_shape : ∀ (a b c : Fin 8), terminalSource a = 2 →
    terminalTarget a = terminalSource b → terminalTarget b = terminalSource c → terminalTarget c = 2 →
    a = 6 ∧ b = 7 ∧ c = 0 := by
  decide +kernel

private def terminalSplitExample : HalfSixTerminalPattern uniqueTerminalRows 2 where
  triangle := threeListBridge (by decide : (4 : Fin 8) ≠ 5) (by decide : (1 : Fin 8) ≠ 4)
    (by decide : (1 : Fin 8) ≠ 5) (x := 0) (y := 1) (z := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  terminal := rfl
  cycle := ![6,7,0]
  distinctCycleRows := fun {_ _} => (by decide +kernel : ∀ i j : Fin 3,
      (![6,7,0] : Fin 3 → Fin 8) i = ![6,7,0] j → i=j) _ _
  river_ne_cycle := by decide +kernel
  arc_ne_cycle := by decide +kernel
  firstCorner := 3
  secondCorner := 4
  outStep := by decide +kernel
  middleStep := by decide +kernel
  inStep := by decide +kernel
  earlier := by decide +kernel

/-- The same simple half-free input is unsafe at width four and safe at
width five, though its backward terminal pattern remains in the input. -/
theorem uniqueTerminalRows_terminal_block_widths :
    (∃ p : HalfSixTerminalPattern uniqueTerminalRows 2,
      p.cycle 2 < p.cycle 0 ∧ p.SurvivesVertexBlocks 4 ∧ ¬ p.SurvivesVertexBlocks 5) ∧
    ¬ HalfBridgeFree (Before (splitListVertices uniqueTerminalRows 4)) 6 ∧
      HalfBridgeFree (Before (splitListVertices uniqueTerminalRows 5)) 6 := by
  have liveFour : terminalSplitExample.SurvivesVertexBlocks 4 := by
    unfold HalfSixTerminalPattern.SurvivesVertexBlocks listVertexBlockRank
    decide +kernel
  have deadFive : ¬ terminalSplitExample.SurvivesVertexBlocks 5 := by
    unfold HalfSixTerminalPattern.SurvivesVertexBlocks listVertexBlockRank
    decide +kernel
  have backward : terminalSplitExample.cycle 2 < terminalSplitExample.cycle 0 := by decide +kernel
  have simple (i) := (uniqueTerminalRows_widths.2.1 i).2
  refine ⟨⟨terminalSplitExample, backward, liveFour, deadFive⟩,
    terminalSplitExample.not_halfFree_vertexBlocks simple (fun {_ _ _ _} => uniqueTerminalRows_unique) liveFour, ?_⟩
  apply (splitListVertices_halfFree_six_iff_no_surviving_terminal_pattern simple
    (uniqueTerminalRows_halfFree 6) (fun {_ _ _ _} => uniqueTerminalRows_unique)).mpr
  intro v pattern live
  obtain ⟨r₀,r₂⟩ := (terminal_comparison ..).mp pattern.triangle.riverStep
  obtain ⟨a₀,a₁⟩ := (terminal_comparison ..).mp (pattern.triangle.arcStep 0)
  obtain ⟨b₁,b₂⟩ := (terminal_comparison ..).mp (pattern.triangle.arcStep 1)
  obtain ⟨r,a,b⟩ := terminal_triangle_shape _ _ _ (r₀.symm.trans a₀) (a₁.symm.trans b₁) (r₂.symm.trans b₂)
  have root : v = 2 := pattern.terminal.symm.trans (r₂.trans (congrArg terminalTarget r))
  obtain ⟨x₀,x₁⟩ := (terminal_comparison ..).mp pattern.outStep
  obtain ⟨y₁,y₂⟩ := (terminal_comparison ..).mp pattern.middleStep
  obtain ⟨z₂,z₀⟩ := (terminal_comparison ..).mp pattern.inStep
  obtain ⟨cycleStart,_,_⟩ := terminal_cycle_shape _ _ _ (x₀.symm.trans root)
    (x₁.symm.trans y₁) (y₂.symm.trans z₂) (z₀.symm.trans root)
  have same := live.2.2.1
  rw [b, cycleStart, root] at same
  exact (by decide +kernel : listVertexBlockRank uniqueTerminalRows 5 5 2 ≠
    listVertexBlockRank uniqueTerminalRows 5 6 2) same

/-- The wider vertex blocks break a necessary join before any row cut. -/
theorem uniqueTerminalRows_halfFree_six_at_width_five (L : ℕ) :
    HalfBridgeFree (Before (listRegularizedPaths uniqueTerminalRows 5 L)) 6 := by
  have simple (i) := (uniqueTerminalRows_widths.2.1 i).2
  have original := uniqueTerminalRows_halfFree 6
  apply listRegularizedPaths_halfFree_six_of_terminal_blocks_and_copied_intervals
    simple original (fun {_ _ _ _} => uniqueTerminalRows_unique) 5 L
  · exact (splitListVertices_halfFree_six_iff_no_surviving_terminal_pattern simple original
      (fun {_ _ _ _} => uniqueTerminalRows_unique)).mp uniqueTerminalRows_terminal_block_widths.2.2
  · apply fullThreeReturnIntervalsAvoidDirectedTriangles_of_short_rows
    simpa only [splitListVertices_length] using (by decide +kernel :
      ∀ (i : Fin 8), (uniqueTerminalRows i).length ≤ 3)

/-- At vertex width five the first copy of the terminal exceeds the
original degree cap, even though the resulting paths exclude half-six. -/
theorem uniqueTerminalRows_width_five_exceeds_original_degree_cap :
    let copy : ListVertexBlockIndex uniqueTerminalRows 5 := ⟨2, ⟨0, by decide +kernel⟩⟩
    (occurrences (fun i => (splitListVertices uniqueTerminalRows 5 i).toFinset) copy).card = 5 := by
  decide +kernel

/-- Every compatible pattern in this fixture uses the same terminal
and the same river and final prefix arc. -/
theorem uniqueTerminalRows_terminal_pattern_pair {v : Fin 16}
    (p : HalfSixTerminalPattern uniqueTerminalRows v) :
    v = 2 ∧ p.triangle.river = 1 ∧ p.triangle.arc 1 = 5 := by
  obtain ⟨r₀,r₂⟩ := (terminal_comparison ..).mp p.triangle.riverStep
  obtain ⟨a₀,a₁⟩ := (terminal_comparison ..).mp (p.triangle.arcStep 0)
  obtain ⟨b₁,b₂⟩ := (terminal_comparison ..).mp (p.triangle.arcStep 1)
  obtain ⟨r,_,b⟩ := terminal_triangle_shape _ _ _ (r₀.symm.trans a₀) (a₁.symm.trans b₁) (r₂.symm.trans b₂)
  exact ⟨p.terminal.symm.trans (r₂.trans (congrArg terminalTarget r)), r, b⟩

/-- The terminal fixture has only one directed cycle in the required
orientation through its designated terminal. -/
theorem uniqueTerminalRows_terminal_pattern_cycle {v : Fin 16}
    (p : HalfSixTerminalPattern uniqueTerminalRows v) :
    p.cycle 0 = 6 ∧ p.cycle 1 = 7 ∧ p.cycle 2 = 0 := by
  obtain ⟨terminal,_,_⟩ := uniqueTerminalRows_terminal_pattern_pair p
  obtain ⟨outFrom,outTo⟩ := (terminal_comparison ..).mp p.outStep
  obtain ⟨midFrom,midTo⟩ := (terminal_comparison ..).mp p.middleStep
  obtain ⟨inFrom,inTo⟩ := (terminal_comparison ..).mp p.inStep
  exact terminal_cycle_shape _ _ _ (outFrom.symm.trans terminal) (outTo.symm.trans midFrom)
    (midTo.symm.trans inFrom) (inTo.symm.trans terminal)

end SourceAudit

end OnlineReachabilityPreservers
