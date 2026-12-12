import OnlineReachabilityPreservers.HalfCrossingQuiet

/-! A width split for the last-arc condition, even in the presence of
short directed cycles. The return test uses the unsplit parent rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.HalfCrossing
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type} [LinearOrder V] {p W k h : ℕ} {rows : Fin p → List V} {T : Fin p → Finset V}

def marked (rows : Fin p → List V) (W : ℕ) (T : Fin p → Finset V)
    (j : ListBlockIndex rows W) := (splitListPaths rows W j).filter fun x => decide (x ∈ T j.fst)

theorem mem_marked {j : ListBlockIndex rows W} {x : V} :
    x ∈ marked rows W T j ↔ x ∈ rows j.fst ∧ (rows j.fst).idxOf x / W = j.snd.val ∧ x ∈ T j.fst := by
  simp [marked,splitListPaths,mem_localPathBlock,and_assoc]

private theorem different {i j : ListBlockIndex rows W} {x y : V}
    (ne : i ≠ j) (same : i.fst = j.fst)
    (a : x ∈ marked rows W T i) (b : y ∈ marked rows W T j) :
    block rows W i.fst x ≠ block rows W i.fst y := by
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  change i = j at same
  subst j
  intro e
  apply ne
  exact congrArg (fun z => (⟨i,z⟩ : ListBlockIndex rows W))
    (Fin.ext ((mem_marked.mp a).2.1.symm.trans (e.trans (mem_marked.mp b).2.1)))

/-- A return to a strictly earlier block on at most k−4 other
distinct rows is the only obstruction needed with unique intersections. -/
theorem split (ss : ∀ i, (rows i).Nodup) (one : Unique rows)
    (free : HalfBridgeFree (Before rows) k) (limit : k ≤ h+4)
    (quiet : ∀ i x, x ∈ T i → ¬ Cross rows W i x h) :
    HalfBridgeFree (Before (marked rows W T)) k := by
  let retained := marked rows W T
  have project {j x y} (step : Before retained j x y) : Before rows j.fst x y :=
    (splitListPaths_disjointContiguousPieces rows W).project ss
      (listBefore_of_sublist (paths := splitListPaths rows W) (cut := retained)
        (List.filter_sublist.nodup (ss j.fst)) List.filter_sublist step)
  intro d small bridge early
  let v (z : ℕ) := bridge.vertex ⟨min z (d+1),by omega⟩
  let piece (z : ℕ) := bridge.arc ⟨min z d,by omega⟩
  have atV (j : Fin (d+2)) : v j.val = bridge.vertex j := by
    have bound : j.val ≤ d+1 := by omega
    simp [v,Nat.min_eq_left bound,Fin.eta]
  have useStep (j : ℕ) (hj : j < d+1) : Before retained (piece j) (v j) (v (j+1)) := by
    let q : Fin (d+1) := ⟨j,hj⟩
    have a : piece j = bridge.arc q := by simp [piece,q,Nat.min_eq_left (show j ≤ d by omega)]
    rw [a,show v j = bridge.vertex q.castSucc from atV q.castSucc,
      show v (j+1) = bridge.vertex q.succ from atV q.succ]
    exact bridge.arcStep q
  have river : Before retained bridge.river (v 0) (v (d+1)) := by
    rw [show v 0 = bridge.vertex 0 from atV 0,
      show v (d+1) = bridge.vertex (Fin.last (d+1)) from atV (Fin.last (d+1))]
    exact bridge.riverStep
  have same {j x y} (step : Before retained j x y) :
      block rows W j.fst x = block rows W j.fst y :=
    (mem_marked.mp step.1).2.1.trans (mem_marked.mp step.2.1).2.1.symm
  let R := bridge.river.fst
  have diff (j : ℕ) (hj : j < d+1) (eq : (piece j).fst = R) :
      block rows W R (v j) ≠ block rows W R (v 0) :=
    Ne.symm (different (bridge.river_ne_arc _) eq.symm river.1 (useStep j hj).1)
  have last : piece d = bridge.arc (Fin.last d) := by
    simp [piece,Fin.last]
  have lastOrder : (piece d).fst < R := by
    apply lt_of_le_of_ne
    · rw [last]
      exact block_parent_mono (fun i => (rows i).toFinset) W early.le
    intro e
    have a := same (useStep d (by omega))
    rw [e] at a
    exact diff d (by omega) e (a.trans (same river).symm)
  have guard (j : ℕ) (hj : j < d+1) (endpt : v (j+1) = v (d+1)) : (piece j).fst < R := by
    have bound : j+1 ≤ d+1 := hj
    have eq := congrArg Fin.val (bridge.distinctVertices endpt)
    change min (j+1) (d+1) = min (d+1) (d+1) at eq
    rw [show j = d by omega]
    exact lastOrder
  have size (a b : ℕ) (ab : a < b) (bl : b < d+1) (eq : (piece a).fst = (piece b).fst) :
      b-(a+1) ≤ h := by
    by_contra! long
    have first : a = 0 := by omega
    have final : b = d := by omega
    subst a b
    have start := (project (useStep 0 (by omega))).1
    rw [eq] at start
    exact listBefore_ne (project river) (one lastOrder.ne start (project river).1
      (project (useStep d (by omega))).2.1 (project river).2.1)
  have apart (a b : ℕ) (ab : a < b) (bl : b < d+1) (eq : (piece a).fst = (piece b).fst) :
      block rows W (piece a).fst (v a) ≠ block rows W (piece a).fst (v b) := by
    have ne : piece a ≠ piece b := by
      intro e
      have val := congrArg Fin.val (bridge.distinctArcs e)
      simp at val
      omega
    exact different ne eq (useStep a (by omega)).1 (useStep b bl).1
  let w : Chain rows W h T (fun i x => x = v (d+1) → i < R) :=
    ⟨d+1,v,fun j => (piece j).fst,fun j hj => project (useStep j hj),guard,
      fun j hj => (mem_marked.mp (useStep j hj).2.1).2.2,fun j hj => same (useStep j hj),
      apart,size,quiet⟩
  have off := w.outside one (show d+1 ≤ h+3 by omega) (project river)
    (mem_marked.mp river.1).2.2 (same river) diff
  obtain ⟨u,route,nd,len,used⟩ := w.reduce (Nat.zero_le w.l) le_rfl
  have absent : R ∉ u := by
    intro hit
    obtain ⟨j,_,hj,e⟩ := used R hit
    exact off j hj e
  obtain ⟨m,short,old,id,arrival⟩ := route.bridge nd absent (project river)
    (show u.length+1 ≤ k by change u.length ≤ d+1-0 at len; omega)
  exact free short old (by rw [id]; exact arrival rfl)

end OnlineReachabilityPreservers.HalfCrossing
