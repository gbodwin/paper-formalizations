import Spanning.KStep

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Register Memory.Bounds State Finset
variable {n L R f : ℕ} {I : Input n} {a : Frame n L} {o : Order n}
  {z : RunState (Vertex n)} {ds : List (RAM.Local n)} {ss : List (State (Vertex n))}
  {A : Type}

theorem pass_time (h : Limits n L R) (old : Linked n ds ss)
    (Q j : ℕ) (next : RAM.Local n → Op L A) (cap : ℕ)
    (finish : ∀ u (w : RunState (Vertex n)), Linked n (u::ds) (w.cur::ss) →
      FitsTime L A (next u) cap) (r : Rel I o f a z) :
    FitsTime L A (pass I o ds L Q j next f a) (balance L Q j ds.length f z + cap) := by
  induction f generalizing a z with
  | zero =>
    exact .weaken (.pay (finish _ _ (r.attach h old))) (by unfold balance;omega)
  | succ f ih =>
    rw [pass]
    obtain ⟨M,v⟩ := r.2
    split
    · rename_i yes
      let m := lengthAt Q j a.b
      let p := 7*L+21 + m * sampleFee n L ds.length
      let q := balance L Q j ds.length (f+1) z
      have step (e : Option (Edge n)) (ok : ∀ x, e = some x → x ∈ successes I.graph z.cur z.b) :
          FitsTime L A (update I o a e (pass I o ds L Q j next f)) (q-p+cap) := by
        have cost := one_step h yes r.1 v Q j ds.length e ok
        refine .weaken (.pay (ih (do_commit h r yes ok))) ?_
        unfold q p m;omega
      have fit : p ≤ q := by
        have cost := one_step h yes r.1 v Q j ds.length none (fun _ he => by contradiction)
        unfold q p m;omega
      obtain ⟨c,hdr⟩ := header_test h (a := a) v
      dsimp only
      rw [c]
      change FitsTime L A _ (q+cap)
      split
      · rename_i pos
        refine FitsTime.weaken (.pay (collect_time h yes v (hdr.mp pos)
          (k := m*scanPrice n ds.length + (q-p+cap)) ?_)) ?_
        · intro w hw
          have legal : ∀ i, w i ∈ I.graph := fun i =>
            (mem_filter.mp (Fintype.mem_piFinset.mp hw i)).1
          rw [ready,select_eq old v.model v.valid w legal]
          apply FitsTime.pay
          apply step
          intro x eq
          rw [← r.1]
          exact included (first_some eq)
        · unfold p sampleFee m at *
          rw [Nat.mul_add] at fit
          rw [Nat.mul_add (lengthAt ..) (drawCost L)]
          omega
      · refine FitsTime.weaken (.pay (step none (fun _ he => by contradiction))) ?_
        unfold p at *
        omega
    · exact .weaken (.pay (finish _ _ (r.attach h old))) (by unfold balance;omega)

end Spanning.CertRead
