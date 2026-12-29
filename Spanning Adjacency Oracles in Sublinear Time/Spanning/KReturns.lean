import Spanning.KOutputs

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Register Memory.Bounds State Finset
variable {n L R f : ℕ} {I : Input n} {a : Frame n L} {o : Order n}
  {z : RunState (Vertex n)} {ds : List (RAM.Local n)} {ss : List (State (Vertex n))}
  {A : Type} {P : A → Prop}

theorem pass_outputs (h : Limits n L R) (old : Linked n ds ss)
    (Q j : ℕ) (next : RAM.Local n → Op L A)
    (finish : ∀ u (w : RunState (Vertex n)), Linked n (u::ds) (w.cur::ss) →
      (next u).outputs P) (r : Rel I o f a z) :
    (pass I o ds L Q j next f a).outputs P := by
  induction f generalizing a z with
  | zero =>
    rw [pass,Op.outputs]
    exact finish _ _ (r.attach h old)
  | succ f ih =>
    rw [pass]
    obtain ⟨M,v⟩ := r.2
    split
    · rename_i yes
      have step (e : Option (Edge n)) (ok : ∀ x, e = some x → x ∈ successes I.graph z.cur z.b) :
          (update I o a e (pass I o ds L Q j next f)).outputs P := by
        unfold update
        rw [Op.outputs]
        exact ih (do_commit h r yes ok)
      dsimp only
      rw [Op.outputs]
      split
      · refine collect_outputs h yes v ?_
        intro w hw
        have legal : ∀ i, w i ∈ I.graph := fun i =>
          (mem_filter.mp (Fintype.mem_piFinset.mp hw i)).1
        rw [Op.outputs,ready,select_eq old v.model v.valid w legal]
        apply step
        intro x eq
        rw [← r.1]
        exact included (first_some eq)
      · exact step none (fun _ he => by contradiction)
    · rw [Op.outputs]
      exact finish _ _ (r.attach h old)

theorem construct_outputs (h : Limits n L R) (old : Linked n ds ss)
    (I : Input n) (o : Order n) (j k t : ℕ) :
    (construct I o L R j k t ds).outputs fun us =>
      us.length = k + ds.length ∧ ∃ vs, Linked n us vs := by
  induction k generalizing ds ss t with
  | zero =>
    rw [construct,Op.outputs,Op.outputs]
    exact ⟨by omega,ss,old⟩
  | succ k ih =>
    rw [construct,Op.outputs]
    refine pass_outputs h old _ _ _ ?_ (start_rel h I o)
    intro d z link
    have v := ih link (t+1)
    simp only [List.length_cons,show k+(ds.length+1) = k+1+ds.length by omega] at v
    exact v

end Spanning.CertRead
