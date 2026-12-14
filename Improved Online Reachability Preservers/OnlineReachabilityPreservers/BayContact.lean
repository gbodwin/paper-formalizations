import OnlineReachabilityPreservers.BayBridge

/-! A terminal departure alone forces a landing on a selected row
and a repeated pair at positions two and six in a seven-step walk. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Bay
open River MixedBlock Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows cut : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

theorem contact (ss : ∀ i, (rows i).Nodup) (unique : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    {d : ℕ} (small : d+2 ≤ 8) (bridge : Bridge (Before (marked rows W T)) d)
    (out : Crossing rows W bridge.river.fst (bridge.vertex (Fin.last (d+1)))) :
    (∃ P, bridge.vertex (Fin.last (d+1)) ∈ T P ∧ Landing rows W (bridge.vertex (Fin.last (d+1))) P) ∧
    ∃ w : OtherRowWalk rows bridge.river.fst (bridge.vertex 0) (bridge.vertex (Fin.last (d+1))) 7,
      w.row 2 = w.row 6 ∧ ∀ j < 7, ∃ x, x ∈ T (w.row j) := by
  let retained := marked rows W T
  let parent (i : ListBlockIndex rows W) := i.fst
  have projected : ∀ ⦃j x y⦄, Before retained j x y → Before rows (parent j) x y :=
    fun {_ _ _} step => project ss step
  let J := ListBlockIndex rows W
  let own : J → Fin p := Sigma.fst
  let parts := splitListPaths rows W
  have cont := splitListPaths_disjointContiguousPieces rows W
  have within (j : J) : (marked rows W T j).Sublist (parts j) := List.filter_sublist
  have move (j : J) (s t) (st : Before (marked rows W T) j s t) : Before parts j s t :=
    listBefore_of_sublist (cont.simple_of_simple_source ss j) (within j) st
  let lift : Bridge (Before parts) d := bridge.mapPaths id Function.injective_id move
  obtain ⟨u,v,q,le,uv,⟨w⟩,avoid⟩ :=
    lift.exists_short_otherRowWalk_and_parent_exclusion cont ss
  have seven : BridgeFree (Before rows) 7 := fun _ h => free (by omega)
  have high : 7 ≤ q := by
    by_contra! bad
    exact (safe.noWalkSeven (@unique) seven (by omega) uv).false w
  have avoidsRiver : ∀ a, own (bridge.arc a) ≠ own bridge.river := avoid (by omega)
  have lower {i x y l} (xy : Before rows i x y) (v : OtherRowWalk rows i x y l) : 7 ≤ l := by
    by_contra! bad
    exact (safe.noWalkSeven (@unique) seven (by omega) xy).false v
  let vertex (n : ℕ) := bridge.vertex ⟨min n (d+1), by omega⟩
  let row (n : ℕ) := parent (bridge.arc ⟨min n d, by omega⟩)
  have vertexAt (j : Fin (d+2)) : vertex j.val = bridge.vertex j := by
    have bound : j.val ≤ d+1 := by omega
    simp [vertex, Nat.min_eq_left bound, Fin.eta]
  have rowAt (j : Fin (d+1)) : row j.val = parent (bridge.arc j) := by
    have bound : j.val ≤ d := by omega
    simp [row, Nat.min_eq_left bound, Fin.eta]
  have kept (j : Fin (d+1)) : Before retained (bridge.arc j) (vertex j.val) (vertex (j.val+1)) := by
    rw [show vertex j.val = bridge.vertex j.castSucc from vertexAt j.castSucc,
      show vertex (j.val+1) = bridge.vertex j.succ from vertexAt j.succ]
    exact bridge.arcStep j
  let w : OtherRowWalk rows (parent bridge.river)
      (bridge.vertex 0) (bridge.vertex (Fin.last (d+1))) (d+1) :=
    ⟨vertex, row, vertexAt 0, vertexAt (Fin.last (d+1)), fun q inRange => by
      let j : Fin (d+1) := ⟨q, inRange⟩
      change row j.val ≠ parent bridge.river ∧ Before rows (row j.val) (vertex j.val) (vertex (j.val+1))
      rw [rowAt]
      exact ⟨avoidsRiver j, projected (kept j)⟩⟩
  have comparison := projected bridge.riverStep
  have length : d = 6 := by have := lower comparison w; omega
  subst d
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
  let i : Fin 7 := ⟨a,by omega⟩
  let j : Fin 7 := ⟨a+4,by omega⟩
  have ne : i ≠ j := fun eq => by have := congrArg Fin.val eq; simp [i,j] at this
  have first : parent (bridge.arc i) = w.row a := (rowAt i).symm
  have last : parent (bridge.arc j) = w.row (a+4) := (rowAt j).symm
  obtain ⟨_,hs,_⟩ := mem_marked.mp bridge.riverStep.1
  obtain ⟨_,ht,_⟩ := mem_marked.mp bridge.riverStep.2.1
  have start : a = 2 := by
    by_contra bad
    obtain ⟨z,B,C,D,ret,lt⟩ := out
    have zs : Before rows (parent bridge.river) z (bridge.vertex 0) :=
      ⟨ret.1,comparison.1,lt_of_not_ge fun le =>
        (lt.trans_eq (ht.trans hs.symm)).not_ge (Nat.div_le_div_right le)⟩
    exact bad (terminal_contact (@unique) safe seven w (fun p => minimal p) (by omega) sameRow ret zs).1
  have endP := (mem_marked.mp (kept j).2.1).2.2
  have par : (bridge.arc j).fst = (bridge.arc i).fst := last.trans (sameRow.symm.trans first.symm)
  have place : vertex (j.val+1) = bridge.vertex (Fin.last 7) := by
    have q : j.val+1 = 7 := by change a+4+1 = 7;omega
    rw [q]
    exact vertexAt (Fin.last 7)
  rw [place,par] at endP
  subst a
  refine ⟨⟨_,endP,?_⟩,w,sameRow,?_⟩
  · apply DoubleTurn.landing _ (mem_column.mpr ⟨comparison.2.1,out⟩)
    apply double_turn (@unique) safe seven w (fun z => minimal z)
      sameRow first comparison (ht.trans hs.symm)
    have hi := (mem_marked.mp (kept i).1).2.1
    have hj := (mem_marked.mp (kept j).2.1).2.1
    rw [place] at hj
    have hj := (congrArg (fun l => (rows l).idxOf (bridge.vertex (Fin.last 7)) / W) par.symm).trans hj
    have back := (shortest_otherRowWalk w (fun z => minimal z)).2 2 6
      (by decide) (by decide) sameRow
    change Before rows (w.row (2+4)) (w.vertex (6+1)) (w.vertex 2) at back
    rw [← sameRow,← first] at back
    have le := Nat.div_le_div_right (c := W) back.2.2.le
    change (rows (bridge.arc i).fst).idxOf (bridge.vertex (Fin.last 7))/W ≤ (rows (bridge.arc i).fst).idxOf (vertex i.val)/W at le
    apply lt_of_le_of_ne le
    intro e
    have val := hi.symm.trans (e.symm.trans hj)
    apply bridge.distinctArcs.ne ne
    generalize bridge.arc i = l at val par ⊢
    generalize bridge.arc j = r at val par ⊢
    rcases l with ⟨l,u⟩
    rcases r with ⟨r,v⟩
    change r = l at par
    subst r
    exact congrArg (fun k => (⟨l,k⟩ : ListBlockIndex rows W)) (Fin.ext val)
  intro r hr
  let k : Fin 7 := ⟨r,hr⟩
  change ∃ x, x ∈ T (row k.val)
  rw [rowAt]
  exact ⟨_,(mem_marked.mp (kept k).1).2.2⟩

end OnlineReachabilityPreservers.Bay
