import OnlineReachabilityPreservers.CascadeBypass

/-! Project a hypothetical bridge as in Span.split. Here the trace is
excluded by the absence of active crossings, even if short cycles remain. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cascade
open Finset MixedBlock OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p W k r : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

private theorem different {i j : ListBlockIndex rows W} {x y : Fin n}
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

theorem split (ss : ∀ i, (rows i).Nodup) (h : Quiet rows W k r T)
    (supply : Supply rows W (r+1) T) :
    BridgeFree (Before (marked rows W T)) k := by
  let retained := marked rows W T
  have project {j x y} (step : Before retained j x y) : Before rows j.fst x y :=
    (splitListPaths_disjointContiguousPieces rows W).project ss
      (listBefore_of_sublist (paths := splitListPaths rows W) (cut := retained)
        (List.filter_sublist.nodup (ss j.fst)) List.filter_sublist step)
  intro d small
  refine ⟨fun bridge => ?_⟩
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
  suffices w : Nonempty (Trace rows W k (r+1) T) from h.impossible w.some
  refine ⟨d+1,v,fun a => (piece a).fst,bridge.river.fst,supply,fun _ => by have := h.high; omega,
    small,project river,same river,
    (mem_marked.mp river.2.1).2.2,(mem_marked.mp river.1).2.2,fun a ha => project (useStep a ha),
    fun a ha => (mem_marked.mp (useStep a ha).2.1).2.2,fun a ha => same (useStep a ha),?_,?_⟩
  · intro a b ab bl eq
    have ne : piece a ≠ piece b := by
      intro e
      have val := congrArg Fin.val (bridge.distinctArcs e)
      simp at val
      omega
    exact different ne eq (useStep a (by omega)).1 (useStep b bl).1
  intro j hj eq
  exact Ne.symm (different (bridge.river_ne_arc _) eq.symm river.1 (useStep j hj).1)

end OnlineReachabilityPreservers.Cascade
