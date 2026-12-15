import OnlineReachabilityPreservers.DeltaSplit
import OnlineReachabilityPreservers.SeatGuard

/-! Correlating the direct comparison with both marked steps of the repeated row.
The bridge projection follows Delta.split, retaining the endpoints for the
one-sided test instead of demanding both shortcuts on every repeated turn. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shoal
open Finset River MixedBlock Delta
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

/-- At the terminal vertex of the direct comparison the *same* P must
support the last-label constraint and a turn without a left shortcut. -/
def Clear (rows : Fin p → List (Fin n)) (W : ℕ) (T : Fin p → Finset (Fin n)) : Prop :=
  ∀ ⦃R s t P a b v⦄, s ∈ T R → t ∈ T R → Before rows R s t →
    (rows R).idxOf s/W = (rows R).idxOf t/W → ¬Landing rows W s R →
    Seat.Contact rows W t R P → DoubleTurn rows W t R P → Turn rows W T P a b v t → Left rows P a t

theorem split (ss : ∀ i, (rows i).Nodup) (unique : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (cross : ∀ i, ∀ x ∈ T i, Crossing rows W i x)
    (guard : Clear rows W T) : BridgeFree (Before (marked rows W T)) 8 := by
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
  have join := last.trans sameRow.symm
  have high : Before retained (bridge.arc i) (w.vertex a) (w.vertex (a+1)) := kept i
  have low : Before retained (bridge.arc j) (w.vertex (a+4)) (w.vertex (a+5)) := kept j
  have leftEq := projected high
  have rightEq := projected low
  obtain ⟨_,hu,mu⟩ := mem_marked.mp high.1
  obtain ⟨_,hx,mx⟩ := mem_marked.mp high.2.1
  obtain ⟨_,hy,my⟩ := mem_marked.mp low.1
  obtain ⟨_,hv,mv⟩ := mem_marked.mp low.2.1
  have he := hu.trans hx.symm
  have le := hy.trans hv.symm
  change (bridge.arc i).fst = _ at first
  change (bridge.arc j).fst = _ at join
  unfold parent at leftEq rightEq
  rw [first] at leftEq he mu mx
  rw [join] at rightEq le my mv
  have away (q) (lo : a < q) (hi : q < a+4) : w.row a ≠ w.row q := by
    intro e
    have := triangle_free_repeat_gap (@unique) safe w (fun z => minimal z) lo (by omega) e
    omega
  have back := (shortest_otherRowWalk w (fun q => minimal q)).2 _ _ order bound sameRow
  rw [← sameRow] at back
  have gap' : (rows (w.row a)).idxOf (w.vertex (a+4))/W <
      (rows (w.row a)).idxOf (w.vertex (a+1))/W := by
    have lo := Nat.div_le_div_right (c:=W) (rightEq.2.2.trans
      (back.2.2.trans leftEq.2.2)).le
    refine lt_of_le_of_ne lo ?_
    intro e
    have num : (bridge.arc i).snd.val = (bridge.arc j).snd.val := by
      rw (occs := .pos [1]) [first] at hx
      rw (occs := .pos [1]) [join] at hy
      exact hx.symm.trans (e.symm.trans hy)
    exact ne (bridge.distinctArcs (Bay.slot_ext (first.trans join.symm) num))
  have turn : Turn rows W T (w.row a) (w.vertex a) (w.vertex (a+1))
      (w.vertex (a+4)) (w.vertex (a+5)) :=
    ⟨⟨mu,mx,my,mv⟩,leftEq,rightEq,he,le,gap',w.row (a+1),w.row (a+2),w.row (a+3),
      rightEq.1,away _ (by omega) (by omega),away _ (by omega) (by omega),
      away _ (by omega) (by omega),w.vertex (a+2),w.vertex (a+3),
      (w.step (a+1) (by omega)).2,(w.step (a+2) (by omega)).2,(w.step (a+3) (by omega)).2⟩
  obtain ⟨_,hs,source⟩ := mem_marked.mp bridge.riverStep.1
  obtain ⟨_,ht,target⟩ := mem_marked.mp bridge.riverStep.2.1
  have dep := cross _ _ target
  have same := hs.trans ht.symm
  have pure : ¬Landing rows W (bridge.vertex 0) bridge.river.fst :=
    fun arr => Fjord.no_competitor unique safe free comparison same dep arr (by decide) w
  obtain ⟨z,B,C,D,ret,far⟩ := dep
  have zs : Before rows bridge.river.fst z (bridge.vertex 0) :=
    ⟨ret.1,comparison.1,lt_of_not_ge fun le =>
      (far.trans_eq same.symm).not_ge (Nat.div_le_div_right le)⟩
  have pos2 := (River.terminal_contact unique safe seven w (fun q => minimal q)
    (by omega) sameRow ret zs).1
  subst a
  have contact := Seat.contact unique safe seven w (fun q => minimal q)
    sameRow rfl comparison same.symm (cross _ _ target)
  apply Delta.terminal unique safe seven w (fun q => minimal q) comparison sameRow
  change Turn rows W T (w.row 2) (w.vertex 2) (w.vertex 3) (w.vertex 6) (w.vertex 7) at turn
  rw [w.last] at turn ⊢
  have dub := River.double_turn unique safe seven w (fun q => minimal q) sameRow
    rfl comparison same.symm (turn.lowEq.symm.trans_lt (turn.gap.trans_eq turn.highEq.symm))
  exact guard source target comparison same pure contact dub turn

end OnlineReachabilityPreservers.Shoal
