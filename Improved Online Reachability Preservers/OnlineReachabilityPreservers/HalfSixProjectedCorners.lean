import OnlineReachabilityPreservers.HalfSixAlignedVertexPhases

namespace OnlineReachabilityPreservers

open Finset

local notation "Before" => SourceAudit.BeforeIn

/-- The five original labels of the comparison triangle and return cycle. -/
def HalfSixTerminalPattern.projectedCorners {I V : Type*} [LinearOrder I] [DecidableEq V]
    {paths : I → List V} {v : V} (p : HalfSixTerminalPattern paths v) : Fin 5 → V :=
  ![p.triangle.vertex 0,p.triangle.vertex 1,v,p.firstCorner,p.secondCorner]

/-- A terminal pattern in half-three-free rows has five distinct
original labels, even when its rows have repeated intersections. -/
theorem HalfSixTerminalPattern.projectedCorners_injective {I V : Type*} [LinearOrder I] [DecidableEq V]
    {paths : I → List V} {v : V} (p : HalfSixTerminalPattern paths v) (free : HalfBridgeFree (Before paths) 3) :
    Function.Injective p.projectedCorners := by
  let b := p.triangle
  have terminal : b.vertex (Fin.last 2) = v := p.terminal
  have river : Before paths b.river (b.vertex 0) v := terminal ▸ b.riverStep
  have first : Before paths (b.arc 0) (b.vertex 0) (b.vertex 1) := b.arcStep 0
  have second : Before paths (b.arc 1) (b.vertex 1) v := terminal ▸ b.arcStep 1
  have ordered : b.river ≤ b.arc 1 := le_of_not_gt (free (by decide) b)
  have cycleDifferent : p.cycle 1 ≠ p.cycle 2 := fun same =>
    (by decide : (1 : Fin 3) ≠ 2) (p.distinctCycleRows same)
  have xa : b.vertex 0 ≠ p.firstCorner := by
    intro same
    have middle : Before paths (p.cycle 1) (b.vertex 0) p.secondCorner := same.symm ▸ p.middleStep
    let bad := threeListBridge cycleDifferent (p.river_ne_cycle 1) (p.river_ne_cycle 2) middle p.inStep river
    exact free (by decide) bad p.earlier
  have ya : b.vertex 1 ≠ p.firstCorner := by
    intro same
    have middle : Before paths (p.cycle 1) (b.vertex 1) p.secondCorner := same.symm ▸ p.middleStep
    let bad := threeListBridge cycleDifferent (p.arc_ne_cycle 1 1) (p.arc_ne_cycle 1 2) middle p.inStep second
    exact free (by decide) bad (p.earlier.trans_le ordered)
  have xb : b.vertex 0 ≠ p.secondCorner := by
    intro same
    have incoming : Before paths (p.cycle 2) (b.vertex 0) v := same.symm ▸ p.inStep
    exact no_parallel_list_steps free (by decide) (p.river_ne_cycle 2) river incoming
  have yb : b.vertex 1 ≠ p.secondCorner := by
    intro same
    have incoming : Before paths (p.cycle 2) (b.vertex 1) v := same.symm ▸ p.inStep
    exact no_parallel_list_steps free (by decide) (p.arc_ne_cycle 1 2) second incoming
  intro i j eq
  change (![b.vertex 0,b.vertex 1,v,p.firstCorner,p.secondCorner] : Fin 5 → V) i = _ at eq
  fin_cases i <;> fin_cases j <;> simp [HalfSixTerminalPattern.projectedCorners,b] at eq ⊢ <;>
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

/-- Copying can separate the terminal occurrences, but the other four
labels already differ in the original half-three-free rows. -/
theorem HalfSixTerminalPattern.copyVertices_injective_of_half_three {I V W : Type*}
    [LinearOrder I] [DecidableEq V] {paths : I → List V} {v : V} (p : HalfSixTerminalPattern paths v)
    (free : HalfBridgeFree (Before paths) 3) (copy : I → V → W) (project : W → V)
    (projects : ∀ i x, project (copy i x) = x)
    (apart : copy (p.triangle.arc 1) v ≠ copy p.triangle.river v) :
    Function.Injective (p.copyVertices copy) := by
  let forget : Fin 6 → Fin 5 := ![0,1,2,3,4,2]
  have projection (i : Fin 6) : project (p.copyVertices copy i) = p.projectedCorners (forget i) := by
    fin_cases i <;> simp [HalfSixTerminalPattern.copyVertices,HalfSixTerminalPattern.projectedCorners,forget,projects]
  intro i j same
  have eq := p.projectedCorners_injective free
    ((projection i).symm.trans ((congrArg project same).trans (projection j)))
  fin_cases i <;> fin_cases j <;> simp [forget] at eq ⊢ <;>
    first | exact apart same | exact apart same.symm

/-- With aligned opposite returns, the six joins and the terminal
split describe the exact obstruction, using only source half-six
exclusion to separate the remaining projected corners. -/
theorem rankedListVertexPaths_halfFree_six_iff_no_surviving_pattern_of_aligned_opposite_returns
    {I V : Type*} [LinearOrder I] [DecidableEq V] {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (rank : I → V → ℕ) (align : RankedOppositeReturnsStayTogether paths rank) :
    HalfBridgeFree (Before (rankedListVertexPaths paths rank)) 6 ↔
      ∀ v (p : HalfSixTerminalPattern paths v), ¬ p.SurvivesRankedVertexBlocks rank := by
  rw [rankedListVertexPaths_halfFree_six_iff_of_aligned_opposite_returns simple free rank align]
  constructor
  · intro absent v p survives
    apply absent v p
    refine ⟨survives,p.copyVertices_injective_of_half_three (fun _ h => free (h.trans (by decide)))
      (fun i u => (u,rank i u)) Prod.fst (fun _ _ => rfl) ?_⟩
    intro same
    exact survives.2.2.2.2.2.2 (congrArg Prod.snd same)
  · exact fun absent v p live => absent v p live.1

/-- On half-six-free input, the aligned phase test is equivalent to
fitting the label budget with no surviving terminal pattern. -/
theorem mem_halfSixAlignedVertexPhaseAssignments_iff_no_surviving_pattern {n r D : ℕ}
    (paths : Fin r → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (positive : 0 < D) (shift : Fin n → Fin D) :
    shift ∈ halfSixAlignedVertexPhaseAssignments paths D ↔
      let rank (i : Fin r) (u : Fin n) := (listVertexArrivalRank paths i u+(shift u).val)/D
      (univ.biUnion fun i => (shiftedListVertexPaths paths D (fun v => (shift v).val) i).toFinset).card ≤ n ∧
        RankedOppositeReturnsStayTogether paths rank ∧
        ∀ v (p : HalfSixTerminalPattern paths v), ¬ p.SurvivesRankedVertexBlocks rank := by
  rw [mem_halfSixAlignedVertexPhaseAssignments_iff paths simple half positive shift]
  dsimp only
  apply and_congr_right
  intro _
  apply and_congr_right
  intro aligned
  exact rankedListVertexPaths_halfFree_six_iff_no_surviving_pattern_of_aligned_opposite_returns
    simple half _ aligned

end OnlineReachabilityPreservers
