import OnlineReachabilityPreservers.RiverJump

/-! Test the first label only at the river terminal. The rest of the
return may use other selected rows without any restriction. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.River
open Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

def LocalReserve (rows : Fin p → List (Fin n)) (W : ℕ) (T : Fin p → Finset (Fin n)) : Prop :=
  ∀ i, ∀ x ∈ T i, ∀ P, x ∈ T P → P ≠ i →
    ∃ y B C D, EightReturn rows i x y B C D ∧ (rows i).idxOf y/W < (rows i).idxOf x/W ∧
      B ≠ P

def AvoidDouble (rows : Fin p → List (Fin n)) (W : ℕ) (T : Fin p → Finset (Fin n)) : Prop :=
  ∀ i, ∀ x ∈ T i, ∀ P, x ∈ T P → P ≠ i → ¬ DoubleTurn rows W x i P

theorem split_of_avoid_double (ss : ∀ i, (rows i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (side : (∀ i, ∀ x ∈ T i, ¬ Crossing rows W i x) ∨
      (∀ i, ∀ x ∈ T i, Crossing rows W i x) ∧ AvoidDouble rows W T) :
    BridgeFree (Before (marked rows W T)) 8 := by
  let retained := marked rows W T
  let parent (i : ListBlockIndex rows W) := i.fst
  have intervals := splitListPaths_disjointContiguousPieces rows W
  have sub (i) : (retained i).Sublist (splitListPaths rows W i) := List.filter_sublist
  have projected : ∀ ⦃j x y⦄, Before retained j x y → Before rows (parent j) x y :=
    fun {j _ _} step => intervals.project ss
      (listBefore_of_sublist (intervals.simple_of_simple_source ss j) (sub j) step)
  have apart : ∀ ⦃i j x⦄, i ≠ j → parent i = parent j → x ∈ retained i → x ∈ retained j → False :=
    fun i j _ ne eq hx hy => intervals.2 ne eq ((sub i).subset hx) ((sub j).subset hy)
  have nested : ¬ EightNesting rows retained parent := by
    rintro ⟨i,j,s,t,u,v,ne,eq,st,uv,us,tv,_,_⟩
    have sv := (projected st).2.2.trans tv.2.2
    obtain ⟨lo,hi,e⟩ := intervals.1 j
    change splitListPaths rows W j = listIndexInterval (rows (parent j)) lo hi at e
    rw [← eq] at e
    have hu := (sub j).subset uv.1
    have hv := (sub j).subset uv.2.1
    rw [e] at hu hv
    apply intervals.2 ne eq ((sub i).subset st.1)
    rw [e]
    exact mem_listIndexInterval.mpr ⟨us.2.1,(mem_listIndexInterval.mp hu).2.1.trans us.2.2.le,
      sv.le.trans (mem_listIndexInterval.mp hv).2.2⟩
  have seven : BridgeFree (Before rows) 7 := fun _ h => free (by omega)
  have lower {i x y l} (xy : Before rows i x y) (v : OtherRowWalk rows i x y l) : 7 ≤ l := by
    by_contra! bad
    exact (safe.noWalkSeven (@unique) seven (by omega) xy).false v
  intro d small
  refine ⟨fun bridge => ?_⟩
  have avoidsRiver : ∀ a, parent (bridge.arc a) ≠ parent bridge.river :=
    fun a h => nested (bridge.eight_nesting small (@unique) safe free (@projected) (@apart) ⟨a,h⟩).2.2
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
  have x := (kept i).2.1
  have cross := crossing_repeat w (fun z => minimal z) (@unique) safe (by omega) sameRow
    (bridge.distinctArcs.ne ne) first last x (kept j).1
  have hit := (mem_marked.mp x).2.2
  rcases side with short | ⟨present,reserve⟩
  · exact short _ _ hit cross
  obtain ⟨_,hs,_⟩ := mem_marked.mp bridge.riverStep.1
  obtain ⟨_,ht,endT⟩ := mem_marked.mp bridge.riverStep.2.1
  have off : (bridge.arc i).fst ≠ bridge.river.fst := avoidsRiver i
  have start : a = 2 := by
    by_contra bad
    obtain ⟨z,B,C,D,ret,lt⟩ := present _ _ endT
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
  apply reserve _ _ endT _ endP off
  subst a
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

theorem LocalReserve.avoid (h : LocalReserve rows W T) : AvoidDouble rows W T := by
  intro i x hx P hp ne bad
  obtain ⟨z,B,C,D,ret,lt,b⟩ := h i x hx P hp ne
  exact b (bad z B C D ret lt).1

theorem local_split (ss : ∀ i, (rows i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (side : (∀ i, ∀ x ∈ T i, ¬ Crossing rows W i x) ∨
      (∀ i, ∀ x ∈ T i, Crossing rows W i x) ∧ LocalReserve rows W T) :
    BridgeFree (Before (marked rows W T)) 8 := by
  apply split_of_avoid_double ss (@unique) safe free
  exact side.imp_right fun h => ⟨h.1,h.2.avoid⟩

end OnlineReachabilityPreservers.River
