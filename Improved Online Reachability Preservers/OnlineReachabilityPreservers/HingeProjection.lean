import OnlineReachabilityPreservers.HingeCover

/-! Copy a vertex according to the seed of its path. Equality of the
copies along a terminal return gives the event for every internal turn. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hinge
open Tangle
local notation "Before" => SourceAudit.BeforeIn
variable {I V Ω T : Type*} [LinearOrder I] [DecidableEq V] {q : V → ℕ} {rows : I → List V}
  {c : ∀ v, Ω → Fin (q v)} {f : I → Ω} {Z : V → Finset I}
  {F : T → List (Step V I)} {j : T → V} {x : T → I} {k : ℕ} {R : V → V → Prop}

theorem legal (plan : Cover rows k R F j x) (ok : Refines R c)
    (away : ∀ t, x t ∈ Z (j t) → event c (F t) f ≠ 1)
    (free : HalfBridgeFree (Before rows) k)
    (copies : I → List (Σ v, Fin (q v)))
    (project : ∀ ⦃i u v⦄, Before copies i u v → Before rows i u.1 v.1)
    (placed : ∀ ⦃i u⦄, u ∈ copies i → i ∈ Z u.1 ∧ u.2 = c u.1 (f i)) :
    HalfBridgeFree (Before copies) k := by
  refine VertexTrace.project_safe (copies := copies) free Sigma.fst (fun {_ _ _} h => project h) ?_
  intro d v a inj len step same
  cases d with
  | zero => rfl
  | succ d =>
    have left (l) := placed (step l).1
    have right (l) := placed (step l).2.1
    have link (l : Fin d) : c (v l.succ.castSucc).1 (f (a l.castSucc)) =
        c (v l.succ.castSucc).1 (f (a l.succ)) :=
      (right l.castSucc).2.symm.trans (left l.succ).2
    have eq := intercept plan ok away (Sigma.fst ∘ v) a inj len (fun l => project (step l))
      same (fun l => ⟨(left l).1,(right l).1⟩) link
    have color (i : I) (u : Σ w, Fin (q w)) (h : u.2 = c u.1 (f i)) :
        u = ⟨u.1,c u.1 (f i)⟩ := by rw [← h]
    exact (color _ _ (left 0).2).trans ((congrArg (Sigma.mk (v 0).1) eq).trans
      ((congrArg (fun w => Sigma.mk w (c w (f (a (Fin.last d))))) same).trans
        (color _ _ (right (Fin.last d)).2).symm))

end OnlineReachabilityPreservers.Hinge
