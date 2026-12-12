import OnlineReachabilityPreservers.FullEightLandingOrder

/-! A separation test for full cutoff eight after triangle removal. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V]

/-- The enclosing intervals prevent nesting. The landing scores handle
the repeated arc, including returns sharing a leg with an outside walk. -/
theorem EightRanked.split {rows : I → List V} {f : I → V → ℕ} (ranked : EightRanked rows f)
    (ss : ∀ i, (rows i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    {J : Type*} {pieces retained : J → List V} {parent : J → I}
    (intervals : DisjointContiguousPieces rows pieces parent)
    (sub : ∀ j, (retained j).Sublist (pieces j))
    (sep : ∀ ⦃i j : J⦄ ⦃u x y v⦄, i ≠ j → parent i = parent j →
      Before retained i u x → Before retained j y v →
      f (parent i) x ≤ (rows (parent i)).idxOf y →
      (rows (parent i)).idxOf v ≤ f (parent i) u → False) :
    BridgeFree (Before retained) 8 := by
  have seven : BridgeFree (Before rows) 7 := fun _ h => free (by omega)
  have lower {i x y l} (xy : Before rows i x y) (v : OtherRowWalk rows i x y l) : 7 ≤ l := by
    by_contra! bad
    exact (safe.noWalkSeven (@unique) seven (by omega) xy).false v
  have projected {j x y} (step : Before retained j x y) : Before rows (parent j) x y :=
    intervals.project ss (listBefore_of_sublist (intervals.simple_of_simple_source ss j) (sub j) step)
  intro d small
  refine ⟨fun bridge => ?_⟩
  let lifted : Bridge (Before pieces) d :=
    bridge.mapPaths id Function.injective_id (fun j _ _ step =>
      listBefore_of_sublist (intervals.simple_of_simple_source ss j) (sub j) step)
  obtain ⟨x,y,q,limit,cmp,⟨walk⟩,avoid⟩ :=
    lifted.exists_short_otherRowWalk_and_parent_exclusion intervals ss
  have := lower cmp walk
  have avoidsRiver : ∀ a, parent (bridge.arc a) ≠ parent bridge.river := avoid (by omega)
  have length : d = 6 := by omega
  subst d
  let vertex (n : ℕ) := bridge.vertex ⟨min n 7, by omega⟩
  let row (n : ℕ) := parent (bridge.arc ⟨min n 6, by omega⟩)
  have vertexAt (j : Fin 8) : vertex j.val = bridge.vertex j := by
    have bound : j.val ≤ 7 := by omega
    simp [vertex, Nat.min_eq_left bound, Fin.eta]
  have rowAt (j : Fin 7) : row j.val = parent (bridge.arc j) := by
    have bound : j.val ≤ 6 := by omega
    simp [row, Nat.min_eq_left bound, Fin.eta]
  have kept (j : Fin 7) : Before retained (bridge.arc j) (vertex j.val) (vertex (j.val+1)) := by
    rw [show vertex j.val = bridge.vertex j.castSucc from vertexAt j.castSucc,
      show vertex (j.val+1) = bridge.vertex j.succ from vertexAt j.succ]
    exact bridge.arcStep j
  let w : OtherRowWalk rows (parent bridge.river)
      (bridge.vertex 0) (bridge.vertex (Fin.last 7)) 7 :=
    ⟨vertex, row, vertexAt 0, vertexAt (Fin.last 7), fun q inRange => by
      let j : Fin 7 := ⟨q, inRange⟩
      change row j.val ≠ parent bridge.river ∧ Before rows (row j.val) (vertex j.val) (vertex (j.val+1))
      rw [rowAt]
      exact ⟨avoidsRiver j, projected (kept j)⟩⟩
  have comparison := projected bridge.riverStep
  have minimal {l} (candidate : OtherRowWalk rows (parent bridge.river)
      (bridge.vertex 0) (bridge.vertex (Fin.last 7)) l) : 7 ≤ l :=
    lower comparison candidate
  obtain ⟨a, b, order, bound, sameRow⟩ :=
    shortest_otherRowWalk_exists_repeat w (fun p => minimal p) free comparison (by decide)
  have gap := triangle_free_repeat_gap (@unique) safe w (fun h => minimal h) order bound sameRow
  have ends := shortest_otherRowWalk_repeat_extensions w (fun h => minimal h) (@unique) free
    (by decide) comparison order bound sameRow
  have pos : b = a+4 := by omega
  subst b
  obtain ⟨lo,hi⟩ := ranked.2 comparison w a (by omega) sameRow
  let i : Fin 7 := ⟨a,by omega⟩
  let j : Fin 7 := ⟨a+4,by omega⟩
  have ne : i ≠ j := fun eq => by have := congrArg Fin.val eq; simp [i,j] at this
  have first : parent (bridge.arc i) = w.row a := (rowAt i).symm
  have last : parent (bridge.arc j) = w.row (a+4) := (rowAt j).symm
  exact sep (bridge.distinctArcs.ne ne) (first.trans (sameRow.trans last.symm)) (kept i) (kept j)
    (by rw [first]; exact lo) (by rw [first]; exact hi)

end OnlineReachabilityPreservers
