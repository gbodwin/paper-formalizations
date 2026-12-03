import OnlineReachabilityPreservers.HalfSixComparisonTriangles

/-! Local arrival and rank conditions for the terminal collision at half cutoff six. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- If projected two-step returns leave their terminal copy unchanged,
a new size-six half-bridge repeats the projected terminal three steps
earlier. The reduced comparison triangle has its
last row arriving after the river. -/
theorem HalfBridgeFree.project_half_six_terminal_collision {I V W : Type*}
    [LinearOrder I] [DecidableEq V] [DecidableEq W] {paths : I → List V} {copies : I → List W}
    (free : HalfBridgeFree (Before paths) 6) (project : W → V)
    (steps : ∀ {i x y}, Before copies i x y → Before paths i (project x) (project y))
    (noReturn : ∀ {i j x y z}, Before copies i x y → Before copies j y z → project x = project z → x = z)
    (b : Bridge (Before copies) 4) (earlier : b.arc (Fin.last 4)<b.river) :
    project (b.vertex 2)=project (b.vertex 5) ∧ b.river<b.arc 1 := by
  let v := project ∘ b.vertex
  have first : Before paths (b.arc 0) (v 0) (v 1) := steps (b.arcStep 0)
  have last : Before paths (b.arc 4) (v 4) (v 5) := steps (b.arcStep 4)
  have river : Before paths b.river (v 0) (v 5) := steps b.riverStep
  have repeatTerminal : v 2=v 5 := by
    by_contra different
    have terminal (i : Fin 5) : v i.castSucc≠v (Fin.last 5) := by
      fin_cases i
      · exact listBefore_ne river
      · intro same
        exact no_parallel_list_steps free (by decide) (b.river_ne_arc 0) river (same ▸ first)
      · exact different
      · intro same
        exact (by decide : (3:Fin 6)≠5) (b.distinctVertices (noReturn (b.arcStep 3) (b.arcStep 4) same))
      · exact listBefore_ne last
    obtain ⟨j,fit,old,sameRiver,sameArc⟩ :=
      b.project_vertices_preserving_last project (fun {_ _ _} => steps) listBefore_ne terminal
    exact free (by omega) old (by rw [sameArc,sameRiver]; exact earlier)
  have second : Before paths (b.arc 1) (v 1) (v 5) := by
    rw [← repeatTerminal]
    exact steps (b.arcStep 1)
  have apart : b.arc 0≠b.arc 1 := fun equal => (by decide : (0:Fin 5)≠1) (b.distinctArcs equal)
  have prohibited : ¬ b.arc 1<b.river :=
    free (by decide) (threeListBridge apart (b.river_ne_arc 0) (b.river_ne_arc 1) first second river)
  exact ⟨repeatTerminal,(le_of_not_gt prohibited).lt_of_ne (b.river_ne_arc 1)⟩

/-- A transitive comparison triangle and a directed three-cycle meet at
the triangle's terminal. The rows are distinct and the final cycle row
arrives before the river of the transitive triangle. -/
structure HalfSixTerminalPattern {I V : Type*} [LinearOrder I] [DecidableEq V]
    (paths : I → List V) (v : V) where
  triangle : Bridge (Before paths) 1
  terminal : triangle.vertex 2=v
  cycle : Fin 3 → I
  distinctCycleRows : Function.Injective cycle
  river_ne_cycle : ∀ j, triangle.river≠cycle j
  arc_ne_cycle : ∀ i j, triangle.arc i≠cycle j
  firstCorner : V
  secondCorner : V
  outStep : Before paths (cycle 0) v firstCorner
  middleStep : Before paths (cycle 1) firstCorner secondCorner
  inStep : Before paths (cycle 2) secondCorner v
  earlier : cycle 2<triangle.river

/-- Project a new bridge that repeats its old terminal after two steps. -/
def HalfSixTerminalPattern.ofBridge {I V W : Type*}
    [LinearOrder I] [DecidableEq V] [DecidableEq W] {paths : I → List V} {copies : I → List W}
    (b : Bridge (Before copies) 4) (project : W → V)
    (steps : ∀ {i x y}, Before copies i x y → Before paths i (project x) (project y))
    (collision : project (b.vertex 2)=project (b.vertex 5)) (earlier : b.arc (Fin.last 4)<b.river) :
    HalfSixTerminalPattern paths (project (b.vertex 5)) := by
  let v := project ∘ b.vertex
  have first : Before paths (b.arc 0) (v 0) (v 1) := steps (b.arcStep 0)
  have second : Before paths (b.arc 1) (v 1) (v 5) := by
    rw [← show v 2=v 5 from collision]
    exact steps (b.arcStep 1)
  have river : Before paths b.river (v 0) (v 5) := steps b.riverStep
  have apart : b.arc 0≠b.arc 1 := fun equal => (by decide : (0:Fin 5)≠1) (b.distinctArcs equal)
  let prefixBridge := threeListBridge apart (b.river_ne_arc 0) (b.river_ne_arc 1) first second river
  let tailSlot (i : Fin 3) : Fin 5 := ⟨i.val+2,by have h := i.isLt; omega⟩
  have tailInj : Function.Injective tailSlot := by
    intro i j equal
    have same := congrArg Fin.val equal
    change i.val+2=j.val+2 at same
    exact Fin.ext (by omega)
  have away (i : Fin 2) (j : Fin 3) : prefixBridge.arc i≠b.arc (tailSlot j) := by
    intro same
    fin_cases i
    · have index := congrArg Fin.val (b.distinctArcs (show b.arc 0=b.arc (tailSlot j) from same))
      change 0=j.val+2 at index
      omega
    · have index := congrArg Fin.val (b.distinctArcs (show b.arc 1=b.arc (tailSlot j) from same))
      change 1=j.val+2 at index
      omega
  have third : Before paths (b.arc 2) (v 5) (v 3) := by
    rw [← show v 2=v 5 from collision]
    exact steps (b.arcStep 2)
  exact ⟨prefixBridge,rfl,b.arc ∘ tailSlot,b.distinctArcs.comp tailInj,(fun i => b.river_ne_arc (tailSlot i)),away,
    v 3,v 4,third,steps (b.arcStep 3),steps (b.arcStep 4),earlier⟩

/-- After the two-step return test, rank comparisons are needed only for
the two pairs of rows in a compatible terminal pattern. -/
theorem HalfBridgeFree.split_list_vertices_six_of_terminal_ranks {I V W : Type*}
    [LinearOrder I] [DecidableEq V] [DecidableEq W] {paths : I → List V} {copies : I → List W}
    (free : HalfBridgeFree (Before paths) 6) (project : W → V) (rank : W → ℕ)
    (assigned : I → V → ℕ)
    (identify : ∀ {x y}, project x=project y → rank x=rank y → x=y)
    (localRank : ∀ {i x}, x∈copies i → rank x=assigned i (project x))
    (steps : ∀ {i x y}, Before copies i x y → Before paths i (project x) (project y))
    (noReturn : ∀ {i j x y z}, Before copies i x y → Before copies j y z → project x=project z → x=z)
    (respects : ∀ v (pattern : HalfSixTerminalPattern paths v),
      assigned pattern.triangle.river v≤assigned (pattern.triangle.arc 1) v ∧
      assigned (pattern.cycle 0) v≤assigned (pattern.cycle 2) v) :
    HalfBridgeFree (Before copies) 6 := by
  intro k size b earlier
  by_cases short : k≤3
  · have five : HalfBridgeFree (Before paths) 5 := fun _ h => free (h.trans (by decide))
    exact (five.split_list_vertices_five_of_no_split_return project (fun {_ _ _} => steps)
      (fun {_ _ _ _ _} => noReturn)) (by omega) b earlier
  have exactSize : k=4 := by omega
  subst k
  have same := (free.project_half_six_terminal_collision project (fun {_ _ _} => steps)
    (fun {_ _ _ _ _} => noReturn) b earlier).1
  let v := project (b.vertex 5)
  let pattern := HalfSixTerminalPattern.ofBridge b project (fun {_ _ _} => steps) same earlier
  have inequalities := respects v pattern
  change assigned b.river v≤assigned (b.arc 1) v ∧ assigned (b.arc 2) v≤assigned (b.arc 4) v at inequalities
  have riverRank : rank (b.vertex 5)=assigned b.river v := localRank b.riverStep.2.1
  have prefixRank : rank (b.vertex 2)=assigned (b.arc 1) v :=
    (localRank (b.arcStep 1).2.1).trans (congrArg (assigned (b.arc 1)) same)
  have outRank : rank (b.vertex 2)=assigned (b.arc 2) v :=
    (localRank (b.arcStep 2).1).trans (congrArg (assigned (b.arc 2)) same)
  have inRank : rank (b.vertex 5)=assigned (b.arc 4) v := localRank (b.arcStep 4).2.1
  have lower : rank (b.vertex 5)≤rank (b.vertex 2) := by rw [riverRank,prefixRank]; exact inequalities.1
  have upper : rank (b.vertex 2)≤rank (b.vertex 5) := by rw [outRank,inRank]; exact inequalities.2
  exact (by decide : (2:Fin 6)≠5) (b.distinctVertices (identify same (le_antisymm upper lower)))

/-- In standard arrival blocks, unique intersections rule out two-step
collisions. A terminal pattern is harmless when its first cycle row
arrives no later than its final cycle row. -/
theorem splitListVertices_halfFree_six_of_terminal_arrival {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {a b x y}, a≠b → x∈paths a → x∈paths b → y∈paths a → y∈paths b → x=y)
    (safe : ∀ v (pattern : HalfSixTerminalPattern paths v), pattern.cycle 0≤pattern.cycle 2)
    (width : ℕ) : HalfBridgeFree (Before (splitListVertices paths width)) 6 := by
  let copies := splitListVertices paths width
  let rank (x : ListVertexBlockIndex paths width) : ℕ := x.2.val
  let assigned (i : I) (v : V) := (predecessors (occurrences (fun j => (paths j).toFinset) v) i).card/width
  have ordered (v : V) : Monotone (fun i => assigned i v) := by
    intro i j comparison
    apply Nat.div_le_div_right
    apply card_le_card
    intro q
    simp only [predecessors,mem_filter]
    exact fun h => ⟨h.1,h.2.trans_le comparison⟩
  have identify {x y : ListVertexBlockIndex paths width} (same : x.fst=y.fst) (equal : rank x=rank y) : x=y := by
    obtain ⟨x,i⟩ := x
    obtain ⟨y,j⟩ := y
    change x=y at same
    subst y
    exact congrArg (Sigma.mk x) (Fin.ext equal)
  have localRank {i x} (on : x∈copies i) : rank x=assigned i x.fst := by
    unfold copies splitListVertices at on
    obtain ⟨old,_,rfl⟩ := List.mem_map.mp on
    rfl
  have step {i x y} (h : Before copies i x y) : Before paths i x.fst y.fst :=
    splitListVertices_step (simple i) h
  have noReturn {i j x y z} (first : Before copies i x y) (second : Before copies j y z)
      (same : x.fst=z.fst) : x=z := by
    have along := step first
    have back : Before paths j y.fst x.fst := same.symm ▸ step second
    by_cases equal : i=j
    · subst j
      exact (lt_asymm along.2.2 back.2.2).elim
    · exact (listBefore_ne along (unique equal along.1 back.2.1 along.2.1 back.1)).elim
  apply free.split_list_vertices_six_of_terminal_ranks (·.fst) rank assigned
    (fun {_ _} => identify) (fun {_ _} => localRank) (fun {_ _ _} => step) (fun {_ _ _ _ _} => noReturn)
  intro v pattern
  exact ⟨ordered v (le_of_not_gt (free (by decide) pattern.triangle)),ordered v (safe v pattern)⟩

end OnlineReachabilityPreservers
