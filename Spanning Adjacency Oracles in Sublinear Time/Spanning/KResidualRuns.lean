import Spanning.ClientCert

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Register Memory.Bounds State Finset
variable {n L R f : ℕ} {I : Input n} {a : Frame n L} {o : Order n}
  {z : RunState (Vertex n)} {ds : List (RAM.Local n)} {ss : List (State (Vertex n))}
  {A : Type} {P : A → Prop}

theorem pass_residual (h : Limits n L R) (old : Linked n ds ss)
    (Q j : ℕ) (next : RAM.Local n → Op L A)
    (finish : ∀ u (w : RunState (Vertex n)), Linked n (u::ds) (w.cur::ss) →
      State.Built (remaining I.graph ss) w.cur → (next u).outputs P)
    (r : Rel I o f a z) (built : State.Built (remaining I.graph ss) z.cur) :
    (pass I o ds L Q j next f a).outputs P := by
  induction f generalizing a z with
  | zero =>
    rw [pass,Op.outputs]
    exact finish _ _ (r.attach h old) built
  | succ f ih =>
    rw [pass]
    obtain ⟨M,v⟩ := r.2
    split
    · rename_i yes
      have step (e : Option (Edge n)) (ok : ∀ x, e = some x → x ∈ successes (remaining I.graph ss) z.cur z.b) :
          (update I o a e (pass I o ds L Q j next f)).outputs P := by
        unfold update
        rw [Op.outputs]
        apply ih (do_commit h r yes fun x eq => included (ok x eq))
        cases e with
        | none => exact built
        | some x =>
          obtain ⟨mem,ne,_⟩ := mem_filter.mp (ok x rfl)
          exact State.Built.add built mem ne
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
        exact first_some eq
      · exact step none (fun _ he => by contradiction)
    · rw [Op.outputs]
      exact finish _ _ (r.attach h old) built

theorem weaken_output {Q : A → Prop} {p : Op L A} (v : p.outputs P)
    (u : ∀ x, P x → Q x) : p.outputs Q := by
  induction p with
  | finish a => exact u a v
  | fail => trivial
  | pay _ _ ih => exact ih v
  | flip g ih =>
    rw [Op.outputs] at v ⊢
    exact fun a => ih a (v a)

theorem residual_stages (h : Limits n L R) (old : Linked n ds ss)
    (I : Input n) (o : Order n) (j k t : ℕ) :
    (construct I o L R j k t ds).outputs fun us =>
      ∃ vs, Linked n us (vs.reverse ++ ss) ∧ Runs (remaining I.graph ss) vs ∧ vs.length = k := by
  induction k generalizing ds ss t with
  | zero =>
    rw [construct,Op.outputs,Op.outputs]
    exact ⟨[],old,Runs.nil _,rfl⟩
  | succ k ih =>
    rw [construct,Op.outputs]
    refine pass_residual h old _ _ _ ?_ (start_rel h I o) State.Built.init
    intro d z link built
    have v := ih link (t+1)
    rw [remaining_cons] at v
    exact weaken_output v (by
      rintro us ⟨vs,joined,runs,len⟩
      exact ⟨z.cur::vs,by simpa using joined,Runs.cons built runs,by simp [len]⟩)

end Spanning.CertRead
