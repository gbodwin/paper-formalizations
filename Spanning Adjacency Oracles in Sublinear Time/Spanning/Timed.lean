import Spanning.IdealMachine
import Spanning.Batch
import Spanning.First

/-! The probability of failure with a single global vertex-trial deadline.
The execution carries a proof of the data invariants. Proofs and the exit
history are ghosts and supply no branch decisions to the live store. -/
namespace Spanning.Sampling.Machine
open Finset State
variable {n : ℕ} {I : Input n} {m : Machine n} {z : RunState (Vertex n)} {L : ℕ}

theorem Valid.next_ok (v : Valid m I z.cur z.b) (o : Order n) (lt : z.b < L)
    {r : ℕ} (w : Fin r → Edge n) :
    let e := first (tests I m z.b) w
    Valid (transition m I o z.b e).1 I (take z e).cur (take z e).b := by
  have legal : ∀ e, first (tests I m z.b) w = some e → e ∈ successes I.graph z.cur z.b := by
    intro e eq
    rw [← v.test_eq]
    exact first_some eq
  exact (v.progress o lt 0 z rfl rfl legal).1

noncomputable def timed (I : Input n) (o : Order n) (L R j : ℕ)
    (large : n ≤ 2^L) (P : Outcome n → Prop) [DecidablePred P] :
    ℕ → (z : RunState (Vertex n)) → (m : Machine n) → Valid m I z.cur z.b →
      ℕ → ℕ → ℕ → ℚ
| 0, _, m, _, d, u, _ => if P ⟨m.oracle,d,u⟩ then 1 else 0
| fuel+1, z, m, v, d, u, t =>
  if lt : z.b < L then
    if live : (pool I.graph z.cur z.b).Nonempty then
      let a := actual v.data.group large live
      a.batch (lengthAt R j z.b) (fun w =>
        let e := first (tests I m z.b) w
        let x := transition m I o z.b e
        timed I o L R j large P fuel (take z e) x.1 (v.next_ok o lt w)
          (d+lengthAt R j z.b) (u+x.2)) t
    else timed I o L R j large P fuel (advance z) (m.reindex I o z.b)
      (v.rebuild o) d (u+2*n) t
  else if P ⟨m.oracle,d,u⟩ then 1 else 0

theorem batch_live {A : Type} {E : Finset A} (live : E.Nonempty) (k : ℕ) :
    (tapes E k).Nonempty := by
  obtain ⟨x,hx⟩ := live
  exact ⟨fun _ => x,Fintype.mem_piFinset.mpr fun _ => hx⟩

theorem batch_void {A : Type} {E : Finset A} (empty : ¬E.Nonempty) {k : ℕ} (pos : 0 < k) :
    ¬(tapes E k).Nonempty := by
  rintro ⟨w,hw⟩
  exact empty ⟨_,Fintype.mem_piFinset.mp hw ⟨0,pos⟩⟩

end Spanning.Sampling.Machine
