import OnlineReachabilityPreservers.FullSevenSynchronizedTriangles

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Exclude closed comparison chains of at least three steps and at most
`bound` steps whose comparisons use distinct row labels. The last step
returns to the initial point on the distinguished row. -/
def NoDistinctRowComparisonCyclesThrough {I V : Type*} [DecidableEq V]
    (paths : I → List V) (bound : ℕ) : Prop :=
  ∀ ⦃d : ℕ⦄, 2≤d → d+1≤bound → ∀ (parent : I) (rows : Fin d → I) (points : Fin (d+1) → V),
    (∀ t, parent≠rows t) → Function.Injective rows → Before paths parent (points (Fin.last d)) (points 0) →
    (∀ t, Before paths (rows t) (points t.castSucc) (points t.succ)) → False

/-- The first nontrivial cycle bound is the existing distinct-row triangle test. -/
theorem noDistinctRowComparisonCyclesThrough_three_iff {I V : Type*} [DecidableEq V]
    {paths : I → List V} : NoDistinctRowComparisonCyclesThrough paths 3 ↔ IsEmpty (DirectedRowTriangle paths) := by
  constructor
  · intro noCycle
    refine ⟨fun triangle => ?_⟩
    let rows (i : Fin 2) := triangle.row i.castSucc
    have apart (i : Fin 2) : triangle.row 2≠rows i := triangle.distinctRows.ne (by fin_cases i <;> decide)
    have injective : Function.Injective rows := triangle.distinctRows.comp (Fin.castSucc_injective 2)
    have back : Before paths (triangle.row 2) (triangle.vertex (Fin.last 2)) (triangle.vertex 0) := by
      simpa using triangle.step (2:Fin 3)
    have chain (i : Fin 2) : Before paths (rows i) (triangle.vertex i.castSucc) (triangle.vertex i.succ) := by
      fin_cases i
      · exact triangle.step (0:Fin 3)
      · exact triangle.step (1:Fin 3)
    exact noCycle (d := 2) le_rfl le_rfl (triangle.row 2) rows triangle.vertex apart injective back chain
  · intro noTriangle d lower upper parent rows points apart injective back chain
    have width : d=2 := by omega
    subst d
    exact noTriangle.false (DirectedRowTriangle.ofSteps (injective.ne (by decide : (0:Fin 2)≠1))
      (apart 0).symm (apart 1).symm (chain 0) (chain 1) back)

/-- Mirrored cuts handle one-step reversals. Every longer forbidden
crossing return in the general full-bridge projection would be a closed
comparison chain using distinct rows. -/
theorem packedPathPiece_fullFree_of_no_distinct_row_cycles {I V : Type*}
    [LinearOrder I] [DecidableEq V] {paths : I → List V} {cutoff : ℕ}
    (simple : ∀ i, (paths i).Nodup) (indexes : PackedPathRanks paths) (free : BridgeFree (Before paths) cutoff)
    (large : 7≤cutoff) (noCycle : NoDistinctRowComparisonCyclesThrough paths (cutoff-4))
    (selected : Finset (PackedBoundary paths)) :
    let cuts := synchronizedCuts selected (oppositeCutPartner indexes)
    BridgeFree (Before (packedPathPiece indexes cuts)) cutoff := by
  let cuts := synchronizedCuts selected (oppositeCutPartner indexes)
  let pieces := packedPathPiece indexes cuts
  let parent (i : PackedBlockIndex cuts) := i.fst
  have three : BridgeFree (Before paths) 3 := fun _ short => free (short.trans (by omega))
  have lift {i x y} (comparison : Before pieces i x y) : Before paths (parent i) x y :=
    listBefore_of_sublist (paths := fun i : PackedBlockIndex cuts => paths (parent i))
      (simple i.fst) List.filter_sublist comparison
  refine fullBridgeFree_of_short_parent_returns parent (fun {_ _ _} => lift)
    (fun {_ _ _} apart same onX onY => apart (packedPathPiece_disjoint indexes cuts same onX onY)) ?_ free large
  intro i j d apart same within points rows other injective onFirst onLast back chain
  by_cases short : d≤1
  · interval_cases d
    · exact listBefore_ne back (congrArg points (show Fin.last 0=(0:Fin 1) by decide))
    · have forward : Before pieces (rows 0) (points 0) (points (Fin.last 1)) := chain 0
      have otherRow : parent j≠parent (rows 0) := by rw [← same]; exact other 0
      have reverse : Before paths (parent j) (points (Fin.last 1)) (points 0) := by
        rw [← same]
        exact back
      exact apart.symm (packedPathPiece_opposite_safe simple indexes three selected same.symm
        otherRow reverse forward onLast onFirst)
  · exact noCycle (by omega) (by omega) (parent i) (parent ∘ rows) points other injective back
      (fun t => lift (chain t))

end OnlineReachabilityPreservers
