import OnlineReachabilityPreservers.HalfFiveOppositeCycles

/-! The opposite-link girth bound is sharp even under all-size half-bridge exclusion. -/

namespace OnlineReachabilityPreservers.SourceAudit

/-- Six two-vertex rows followed by one spanning row in the displayed arrival order. -/
def halfSixOppositeCycleRows : Fin 7 → List (Fin 6) :=
  ![[2,1],[0,1],[2,3],[4,3],[5,4],[5,0],[1,3,2,0,4,5]]

private def halfSixRank : Fin 6 → ℕ := ![3,0,2,1,4,5]

private def halfSixStep (row : Fin 7) (start finish : Fin 6) : Bool :=
  (halfSixOppositeCycleRows row).contains start && (halfSixOppositeCycleRows row).contains finish &&
    decide ((halfSixOppositeCycleRows row).idxOf start < (halfSixOppositeCycleRows row).idxOf finish)

private theorem halfSixStep_of_before {row : Fin 7} {start finish : Fin 6}
    (before : BeforeIn halfSixOppositeCycleRows row start finish) : halfSixStep row start finish=true := by
  unfold halfSixStep
  simpa only [Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_iff] using
    And.intro (And.intro before.1 before.2.1) before.2.2

set_option maxRecDepth 65536 in
private theorem halfSixSpanningForward : ∀ start finish : Fin 6,
    halfSixStep 6 start finish=true → halfSixRank start<halfSixRank finish := by
  decide

set_option maxRecDepth 65536 in
private theorem halfSixShortBackward : ∀ (row : Fin 7) (start finish : Fin 6),
    row≠6 → halfSixStep row start finish=true → halfSixRank finish<halfSixRank start := by
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private theorem halfSixEarlyFinalShape : ∀ (river last : Fin 7) (start finish penultimate : Fin 6),
    river≠6 → last<river → halfSixStep river start finish=true → halfSixStep last penultimate finish=true →
     (start=0 ∨ start=4) ∧ penultimate=2 := by
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private theorem halfSixEarlyFirstRow : ∀ (river first : Fin 7) (start finish next : Fin 6),
    river≠6 → first≠river → (start=0 ∨ start=4) →
    halfSixStep river start finish=true → halfSixStep first start next=true → first=6 := by
  decide

set_option maxRecDepth 65536 in
private theorem halfSixIntoTwo : ∀ (row : Fin 7) (start : Fin 6), halfSixStep row start 2=true → row=6 := by
  decide

set_option maxRecDepth 65536 in
/-- Each row in the example is a simple path order. -/
theorem halfSixOppositeCycleRows_simple : ∀ row, (halfSixOppositeCycleRows row).Nodup := by
  decide

/-- The six-cycle example excludes half-bridges of every size. -/
theorem halfSixOppositeCycleRows_halfFree (cutoff : ℕ) : HalfBridgeFree (BeforeIn halfSixOppositeCycleRows) cutoff := by
  intro length _ bridge earlier
  by_cases spanning : bridge.river=6
  · have decreasing (i : Fin (length+2)) :
        halfSixRank (bridge.vertex i)≤halfSixRank (bridge.vertex 0) := by
      induction i using Fin.induction with
      | zero => exact le_rfl
      | succ j inherited =>
        have notSpanning : bridge.arc j≠6 := fun eq => bridge.river_ne_arc j (spanning.trans eq.symm)
        exact (halfSixShortBackward _ _ _ notSpanning (halfSixStep_of_before (bridge.arcStep j))).le.trans inherited
    have forwards := halfSixSpanningForward _ _ (halfSixStep_of_before (spanning ▸ bridge.riverStep))
    exact (not_lt_of_ge (decreasing (Fin.last (length+1)))) forwards
  · have river := halfSixStep_of_before bridge.riverStep
    have last := halfSixStep_of_before (bridge.arcStep (Fin.last length))
    have shape := halfSixEarlyFinalShape _ _ _ _ _ spanning earlier river last
    have positive : 0<length := by
      by_contra! zero
      have equal : length=0 := by omega
      subst length
      have initial : bridge.vertex 0=2 := shape.2
      rw [initial] at shape
      exact (by decide : ¬((2 : Fin 6)=0 ∨ (2 : Fin 6)=4)) shape.1
    have first : bridge.arc 0=6 :=
      halfSixEarlyFirstRow _ _ _ _ _ spanning (bridge.river_ne_arc 0).symm shape.1 river
        (halfSixStep_of_before (bridge.arcStep 0))
    let beforeLast : Fin (length+1) := ⟨length-1,by omega⟩
    have position : beforeLast.succ=(Fin.last length).castSucc := by
      apply Fin.ext
      simp only [Fin.val_succ,Fin.val_castSucc,Fin.val_last,beforeLast]
      omega
    have penultimate : bridge.vertex beforeLast.succ=2 := by rw [position]; exact shape.2
    have returnStep := halfSixStep_of_before (bridge.arcStep beforeLast)
    rw [penultimate] at returnStep
    have returnRow : bridge.arc beforeLast=6 := halfSixIntoTwo _ _ returnStep
    have same : beforeLast=0 := bridge.distinctArcs (returnRow.trans first.symm)
    rw [returnRow] at returnStep
    have wrong := halfSixSpanningForward (bridge.vertex beforeLast.castSucc) 2 returnStep
    rw [same] at wrong
    change halfSixRank (bridge.vertex 0)<halfSixRank 2 at wrong
    rcases shape.1 with start | start
    · rw [start] at wrong
      exact (by decide : ¬halfSixRank 0<halfSixRank 2) wrong
    · rw [start] at wrong
      exact (by decide : ¬halfSixRank 4<halfSixRank 2) wrong

private def halfSixAlong : Fin 6 → Fin 7 := ![1,6,2,6,6,5]
private def halfSixAgainst : Fin 6 → Fin 7 := ![6,0,6,3,4,6]

/-- The six cyclically consecutive pairs all give opposite links. -/
theorem halfSixOppositeCycleRows_edges (i : Fin 6) :
    (oppositeLinkGraphOfHalfTwo halfSixOppositeCycleRows (halfSixOppositeCycleRows_halfFree 2)).Adj i (i+1) := by
  refine ⟨halfSixAlong i,halfSixAgainst i,?_⟩
  unfold OppositeNeighbors BeforeIn
  fin_cases i <;> decide

/-- All-size half-bridge exclusion permits a simple six-cycle in the opposite-link graph. -/
theorem halfBridgeFree_all_sizes_with_opposite_six_cycle :
    ∃ paths : Fin 7 → List (Fin 6), (∀ i,(paths i).Nodup) ∧
      ∃ free : ∀ cutoff,HalfBridgeFree (BeforeIn paths) cutoff,
        ∀ i : Fin 6,(oppositeLinkGraphOfHalfTwo paths (free 2)).Adj i (i+1) :=
  ⟨halfSixOppositeCycleRows,halfSixOppositeCycleRows_simple,halfSixOppositeCycleRows_halfFree,
    halfSixOppositeCycleRows_edges⟩

/-- The detour from 2 through 0 to 1 gives a full three-bridge in the same family. -/
def halfSixOppositeCycleFullBridge : Bridge (BeforeIn halfSixOppositeCycleRows) 1 :=
  ⟨![2,0,1],![6,1],0,
    by intro i j same; fin_cases i <;> fin_cases j <;> simp_all,
    by intro i j same; fin_cases i <;> fin_cases j <;> simp_all,
    by intro i; fin_cases i <;> decide,
    by unfold BeforeIn; decide,
    by intro i; fin_cases i <;> (unfold BeforeIn; decide)⟩

end OnlineReachabilityPreservers.SourceAudit
