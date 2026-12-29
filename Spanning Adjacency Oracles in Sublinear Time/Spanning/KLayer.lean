import Spanning.KBranch

namespace Spanning.CertRead
open Finset Sampling Sampling.Machine State Memory Memory.Register Memory.Bounds
variable {n L R b f : ℕ} {I : Input n} {o : Order n} {A B : Type}
  {ds : List (RAM.Local n)} {ss : List (State (Vertex n))}

/-- Each roll denotes independent ideal samples. The indexing set
specifies the distribution. The continuation only receives its tape. -/
def stage (I : Input n) (o : Order n) (ds : List (RAM.Local n)) (L Q j : ℕ)
    (next : RAM.Local n → Dice A) : ℕ → Frame n L → Dice A
| 0, a => next (packStage o.base a.cells a.heap)
| f+1, a =>
  if a.b < L then
    let E := tapes (sourcePool I (ready o a) a.b) (lengthAt Q j a.b)
    if h : E.Nonempty then
      .roll E h fun w => stage I o ds L Q j next f
        (commitStage I o a (select ds (ready o a) a.b w)).val
    else stage I o ds L Q j next f (commitStage I o a none).val
  else next (packStage o.base a.cells a.heap)

theorem stage_sim (h : Limits n L R) (old : Linked n ds ss)
    (Q j : ℕ) (next : RAM.Local n → Dice A) (post : RunState (Vertex n) → Dice B)
    (p : A → B → Prop)
    (finish : ∀ d (z : RunState (Vertex n)), Linked n (d::ds) (z.cur::ss) → Coupled p (next d) (post z))
    {a : Frame n L} {z : RunState (Vertex n)} (r : Rel I o f a z) :
    Coupled p (stage I o ds L Q j next f a)
      (layer I.graph (remaining I.graph ss) L Q j post f z) := by
  induction f generalizing a z with
  | zero => exact finish _ _ (r.attach h old)
  | succ f ih =>
    rw [stage,layer]
    obtain ⟨m,v⟩ := r.2
    have t : sourcePool I (ready o a) a.b = State.pool I.graph z.cur a.b := v.pool_eq
    rw [← r.1,t]
    split
    · rename_i yes
      dsimp only
      split
      · apply Coupled.roll
        intro w hw
        have legal : ∀ i, w i ∈ I.graph := fun i =>
          (mem_filter.mp (Fintype.mem_piFinset.mp hw i)).1
        rw [ready,select_eq old v.model v.valid w legal]
        apply ih
        apply do_commit h r yes
        intro x eq
        rw [← r.1]
        exact included (first_some eq)
      · exact ih (do_commit h r yes (fun _ e => by contradiction) (e := none))
    · exact finish _ _ (r.attach h old)

end Spanning.CertRead
