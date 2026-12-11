import OnlineReachabilityPreservers.CyclicSplits

/-! A noncontiguous split that keeps opposite comparisons together can still create a half-six bridge. -/

namespace OnlineReachabilityPreservers.SourceAudit

def nestedRiverOriginal : Fin 5 → List (Fin 6) :=
  ![[0,1], [1,2], [3,4], [4,5], [2,0,5,3]]

def nestedRiverPieces : Fin 6 → List (Fin 6) :=
  ![[0,1], [1,2], [3,4], [4,5], [2,3], [0,5]]

def nestedRiverParent : Fin 6 → Fin 5 := ![0,1,2,3,4,4]

local instance nestedRiverDecidableBefore {I : ℕ} (rows : Fin I → List (Fin 6)) (i : Fin I) (x y : Fin 6) :
    Decidable (BeforeIn rows i x y) := by
  unfold BeforeIn
  infer_instance

private abbrev rank : Fin 6 → ℕ := ![2,1,0,5,4,3]

private theorem nestedRiver_rank_short :
    ∀ i x y, i ≠ 4 → BeforeIn nestedRiverOriginal i x y → rank y < rank x := by
  decide +kernel

private theorem nestedRiver_rank_long :
    ∀ x y, BeforeIn nestedRiverOriginal 4 x y → rank x < rank y := by
  decide +kernel

private theorem nestedRiver_short_endpoint :
    ∀ i x y, i ≠ 4 → BeforeIn nestedRiverOriginal i x y →
      (∀ j z, j ≠ i → ¬ BeforeIn nestedRiverOriginal j x z) ∨
      (∀ j z, j ≠ i → ¬ BeforeIn nestedRiverOriginal j z y) := by
  decide +kernel

/-- All original bridges are excluded. The short rows have a private entering
or leaving comparison. Relative to the rank, the long row increases and all
potential bypass arcs decrease. -/
theorem nestedRiverOriginal_fullFree (k : ℕ) :
    IsEmpty (Bridge (BeforeIn nestedRiverOriginal) k) := by
  constructor
  intro b
  by_cases center : b.river = 4
  · have increase := nestedRiver_rank_long _ _ (center ▸ b.riverStep)
    have decrease : Antitone (fun i => rank (b.vertex i)) :=
      Fin.antitone_iff_succ_le.mpr fun i =>
        (nestedRiver_rank_short (b.arc i) _ _ (fun equal => b.river_ne_arc i (center.trans equal.symm))
          (b.arcStep i)).le
    exact increase.not_ge (decrease (Fin.zero_le _))
  · rcases nestedRiver_short_endpoint b.river _ _ center b.riverStep with first | last
    · exact first (b.arc 0) _ (b.river_ne_arc 0).symm (b.arcStep 0)
    · exact last (b.arc (Fin.last k)) _ (b.river_ne_arc (Fin.last k)).symm
        (by simpa only [Fin.succ_last] using b.arcStep (Fin.last k))

/-- The split preserves parent order and comparison direction and partitions
each affected row. The opposite-safe implication holds on the unique intersections. -/
theorem nestedRiverPieces_safe_except_nesting :
    Monotone nestedRiverParent ∧
    (∀ i x y, BeforeIn nestedRiverPieces i x y → BeforeIn nestedRiverOriginal (nestedRiverParent i) x y) ∧
    (∀ i j x, i ≠ j → nestedRiverParent i = nestedRiverParent j →
      x ∈ nestedRiverPieces i → x ∈ nestedRiverPieces j → False) ∧
    (∀ i j q x y, nestedRiverParent i = nestedRiverParent j → nestedRiverParent i ≠ nestedRiverParent q →
      BeforeIn nestedRiverOriginal (nestedRiverParent i) x y → BeforeIn nestedRiverPieces q y x →
      x ∈ nestedRiverPieces i → y ∈ nestedRiverPieces j → i = j) := by
  constructor
  · change ∀ i j : Fin 6, i ≤ j → nestedRiverParent i ≤ nestedRiverParent j
    decide +kernel
  · refine ⟨?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · have none : ∀ i q x y, nestedRiverParent i ≠ nestedRiverParent q →
          BeforeIn nestedRiverOriginal (nestedRiverParent i) x y → ¬ BeforeIn nestedRiverPieces q y x := by
        decide +kernel
      intro i j q x y _ different forward backward _ _
      exact (none i q x y different forward backward).elim

/-- The two nested pieces of the long row are the middle arc and river. -/
def nestedRiverSplitBridge : Bridge (BeforeIn nestedRiverPieces) 4 where
  vertex := id
  arc := ![0,1,4,2,3]
  river := 5
  distinctVertices := Function.injective_id
  distinctArcs := by intro i j; fin_cases i <;> fin_cases j <;> decide
  river_ne_arc := by decide
  riverStep := by decide
  arcStep := by decide

theorem nestedRiverPieces_not_halfSix : ¬ HalfBridgeFree (BeforeIn nestedRiverPieces) 6 := by
  intro free
  exact free (by decide) nestedRiverSplitBridge (by decide)

/-- The middle arc spans the river in the long original row in this example. -/
theorem nestedRiverPieces_exact_nesting :
    nestedRiverParent (nestedRiverSplitBridge.arc 2) = nestedRiverParent nestedRiverSplitBridge.river ∧
      BeforeIn nestedRiverOriginal (nestedRiverParent (nestedRiverSplitBridge.arc 2)) 2 0 ∧
      BeforeIn nestedRiverOriginal (nestedRiverParent (nestedRiverSplitBridge.arc 2)) 5 3 := by
  decide +kernel

end OnlineReachabilityPreservers.SourceAudit
