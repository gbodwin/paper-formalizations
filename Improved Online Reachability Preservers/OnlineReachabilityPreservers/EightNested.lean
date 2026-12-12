import OnlineReachabilityPreservers.FullEightLandingOrder

/-! River repeats for arbitrary interleaved pieces at full cutoff eight. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn
variable {I J V : Type*} [DecidableEq V] {rows : I → List V} {P : I}

private theorem eight_back {x y : V} {l : ℕ}
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (hx : x ∈ rows P) (hy : y ∈ rows P) (ne : x ≠ y)
    (w : OtherRowWalk rows P x y l) (short : l ≤ 6) :
    3 ≤ l ∧ Before rows P y x := by
  have seven : BridgeFree (Before rows) 7 := fun _ h => free (by omega)
  rcases listBefore_total (paths := rows) hx hy ne with xy|yx
  · exact (safe.noWalkSeven (@unique) seven (by omega) xy).false w |>.elim
  refine ⟨?_,yx⟩
  by_contra! h
  interval_cases l
  · exact ne (w.first.symm.trans w.last)
  · obtain ⟨diff,step⟩ := w.step 0 (by decide)
    rw [w.first,show 0+1 = 1 by rfl,w.last] at step
    exact ne (unique diff step.1 hx step.2.1 hy)
  · have a := (w.step 0 (by decide)).2
    have b := (w.step 1 (by decide)).2
    rw [w.first] at a
    change Before rows _ _ (w.vertex 2) at b
    rw [w.last] at b
    exact safe a b yx

/-- A nested pair must carry both three-step returns off the common parent. -/
def EightNesting (rows : I → List V) (pieces : J → List V) (parent : J → I) : Prop :=
  ∃ i j s t u v, i ≠ j ∧ parent i = parent j ∧
    Before pieces i s t ∧ Before pieces j u v ∧
    Before rows (parent i) u s ∧ Before rows (parent i) t v ∧
    (∃ A B C, EightReturn rows (parent i) s u A B C) ∧
    (∃ A B C, EightReturn rows (parent i) v t A B C)

private theorem eight_return_of_walk {s t : V} (ht : t ∈ rows P)
    (w : OtherRowWalk rows P s t 3) : ∃ A B C, EightReturn rows P s t A B C := by
  obtain ⟨a,x⟩ := w.step 0 (by decide)
  obtain ⟨b,y⟩ := w.step 1 (by decide)
  obtain ⟨c,z⟩ := w.step 2 (by decide)
  rw [w.first] at x
  change Before rows _ _ (w.vertex 3) at z
  rw [w.last] at z
  exact ⟨_,_,_,ht,a.symm,b.symm,c.symm,_,_,x,y,z⟩

/-- Only the middle arc can have the same parent as the river.
Both gaps then have length three and go backwards on that parent. -/
theorem Bridge.eight_nesting {pieces : J → List V} {parent : J → I} {d : ℕ}
    (bridge : Bridge (Before pieces) d) (small : d+2 ≤ 8)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (project : ∀ ⦃j x y⦄, Before pieces j x y → Before rows (parent j) x y)
    (apart : ∀ ⦃i j x⦄, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (hit : ∃ a, parent (bridge.arc a) = parent bridge.river) :
    d = 6 ∧ (∀ a, parent (bridge.arc a) = parent bridge.river → a.val = 3) ∧
    EightNesting rows pieces parent := by
  classical
  let P := parent bridge.river
  let S := Finset.univ.filter fun i => parent (bridge.arc i) = P
  obtain ⟨i,hi⟩ := hit
  have ne : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let a := S.min' ne
  let b := S.max' ne
  have ha : parent (bridge.arc a) = P := (Finset.mem_filter.mp (S.min'_mem ne)).2
  have hb : parent (bridge.arc b) = P := (Finset.mem_filter.mp (S.max'_mem ne)).2
  have limits (j) (h : parent (bridge.arc j) = P) : a.val ≤ j.val ∧ j.val ≤ b.val := by
    have m : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    exact ⟨S.min'_le _ m,S.le_max' _ m⟩
  have ab := (limits b hb).1
  let v (n : ℕ) := bridge.vertex ⟨min n (d+1), by omega⟩
  let r (n : ℕ) := parent (bridge.arc ⟨min n d, by omega⟩)
  have atV (j : Fin (d+2)) : v j.val = bridge.vertex j := by
    have bound : j.val ≤ d+1 := by omega
    simp [v,Nat.min_eq_left bound,Fin.eta]
  have atR (j : Fin (d+1)) : r j.val = parent (bridge.arc j) := by
    have bound : j.val ≤ d := by omega
    simp [r,Nat.min_eq_left bound,Fin.eta]
  have keep (j : Fin (d+1)) : Before pieces (bridge.arc j) (v j.val) (v (j.val+1)) := by
    rw [show v j.val = bridge.vertex j.castSucc from atV j.castSucc,
      show v (j.val+1) = bridge.vertex j.succ from atV j.succ]
    exact bridge.arcStep j
  have river : Before pieces bridge.river (v 0) (v (d+1)) := by
    rw [show v 0 = _ from atV 0, show v (d+1) = _ from atV (Fin.last (d+1))]
    exact bridge.riverStep
  have slice (s l : ℕ) (endBound : s+l ≤ d+1)
      (avoid : ∀ j : Fin (d+1), s ≤ j.val → j.val < s+l → parent (bridge.arc j) ≠ P) :
      Nonempty (OtherRowWalk rows P (v s) (v (s+l)) l) := by
    refine ⟨fun q => v (s+q),fun q => r (s+q),rfl,rfl,?_⟩
    intro q hq
    let j : Fin (d+1) := ⟨s+q,by omega⟩
    change r (s+q) ≠ P ∧ Before rows (r (s+q)) (v (s+q)) (v (s+(q+1)))
    rw [atR j,← Nat.add_assoc]
    exact ⟨avoid j (by simp [j]) (by simp [j,hq]),project (keep j)⟩
  have left := slice 0 a.val (by omega) (fun j _ h eq => by have := limits j eq; omega)
  rw [Nat.zero_add] at left
  have right := slice (b.val+1) (d-b.val) (by omega) (fun j h _ eq => by have := limits j eq; omega)
  rw [show b.val+1+(d-b.val) = d+1 by omega] at right
  obtain ⟨l⟩ := left
  obtain ⟨t⟩ := right
  have ra := project (keep a)
  have rb := project (keep b)
  rw [ha] at ra
  rw [hb] at rb
  have diff (j) (eq : parent (bridge.arc j) = P) {x y}
      (h : x ∈ pieces bridge.river) (g : y ∈ pieces (bridge.arc j)) : x ≠ y := by
    rintro rfl
    exact apart (bridge.river_ne_arc j) eq.symm h g
  obtain ⟨lo,back⟩ := eight_back (@unique) safe free (project river).1 ra.1
    (diff a ha river.1 (keep a).1) l (by omega)
  obtain ⟨hi,last⟩ := eight_back (@unique) safe free rb.2.1 (project river).2.1
    (diff b hb river.2.1 (keep b).2.1).symm t (by omega)
  have eq : b = a := Fin.ext (by omega)
  rw [eq] at last t
  refine ⟨by omega,fun j hj => by have := limits j hj; omega,
    bridge.river,bridge.arc a,_,_,_,_,bridge.river_ne_arc a,ha.symm,river,keep a,back,last,?_,?_⟩
  · have w : Nonempty (OtherRowWalk rows P (v 0) (v a.val) 3) := by
      exact (show a.val = 3 by omega) ▸ (show Nonempty (OtherRowWalk rows P (v 0) (v a.val) a.val) from ⟨l⟩)
    exact eight_return_of_walk ra.1 w.some
  · have w : Nonempty (OtherRowWalk rows P (v (a.val+1)) (v (d+1)) 3) := by
      rw [← show d-a.val = 3 by omega]
      exact ⟨t⟩
    exact eight_return_of_walk (project river).2.1 w.some

/-- Arbitrary disjoint ordered sublists work under score separation and
exclusion of the two nested returns. -/
theorem EightRanked.split_unless_nested {rows : I → List V} {f : I → V → ℕ} (ranked : EightRanked rows f)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    {retained : J → List V} {parent : J → I}
    (projected : ∀ ⦃j x y⦄, Before retained j x y → Before rows (parent j) x y)
    (apart : ∀ ⦃i j x⦄, i ≠ j → parent i = parent j → x ∈ retained i → x ∈ retained j → False)
    (nested : ¬ EightNesting rows retained parent)
    (sep : ∀ ⦃i j : J⦄ ⦃u x y v⦄, i ≠ j → parent i = parent j →
      Before retained i u x → Before retained j y v →
      f (parent i) x ≤ (rows (parent i)).idxOf y →
      (rows (parent i)).idxOf v ≤ f (parent i) u → False) :
    BridgeFree (Before retained) 8 := by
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
  obtain ⟨lo,hi⟩ := ranked.2 comparison w a (by omega) sameRow
  let i : Fin 7 := ⟨a,by omega⟩
  let j : Fin 7 := ⟨a+4,by omega⟩
  have ne : i ≠ j := fun eq => by have := congrArg Fin.val eq; simp [i,j] at this
  have first : parent (bridge.arc i) = w.row a := (rowAt i).symm
  have last : parent (bridge.arc j) = w.row (a+4) := (rowAt j).symm
  exact sep (bridge.distinctArcs.ne ne) (first.trans (sameRow.trans last.symm)) (kept i) (kept j)
    (by rw [first]; exact lo) (by rw [first]; exact hi)

end OnlineReachabilityPreservers
