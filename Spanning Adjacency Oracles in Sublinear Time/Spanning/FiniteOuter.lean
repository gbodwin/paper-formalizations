import Spanning.FiniteSweep

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b : ℕ}

def count (L R b : ℕ) :=
  mul (mul (plus (hi L b) (enc L 1)) (enc L R)) (enc L (L*99))

theorem count_eq (h : Limits n L R) (stage : b < L) :
    (count L R b).val = State.lengthAt R (L*99) b := by
  obtain ⟨_,r,j,q⟩ := batches_cap h stage.le
  obtain ⟨a,c⟩ := len_steps h stage.le
  have p : (plus (hi L b) (enc L 1)).val = 2^(b+1)+1 := by
    rw [plus_eq (by rw [hi_eq h stage,one]; exact a),hi_eq h stage,one]
  have t : (mul (plus (hi L b) (enc L 1)) (enc L R)).val = (2^(b+1)+1)*R := by
    rw [mul_eq (by rw [p,exact_enc r]; exact c),p,exact_enc r]
  rw [count,mul_eq (by rw [t,exact_enc j]; exact q),t,exact_enc j]
  rfl

def loop (deg : Vertex n → ℕ) (o : Order n) (L R : ℕ) :
    ℕ → ℕ → Live (Vertex n) → RAM.Heap → ℕ → ℕ → ℕ → Meter n (Result n)
| 0, _, a, H, d, u, _ => .visit 4 (Meter.endRun H a d u)
| fuel+1, b, a, H, d, u, t =>
  .visit 5 (if b < L then
    let h := head a 0 L
    .visit (h.steps+10) (if 0 < h.val.mass then
      sweep a deg b L (fun e q =>
        let z := maintain L a deg o b H e
        let change := (commit a deg o b e).2
        .visit (z.steps+8) (loop deg o L R fuel (if e.isSome then b else b+1)
          z.val.1 z.val.2 (d+(count L R b).val) (u+change) q))
        (count L R b).val none t
    else
      let z := rebuild L a deg o (b+1)
      .visit (z.steps+5) (loop deg o L R fuel (b+1) z.val H d (u+2*n) t))
  else .visit 4 (Meter.endRun H a d u))

theorem same_loop (I : Input n) (h : Limits n L R) (o : Order n)
    (fuel b : ℕ) (a : Live (Vertex n)) (H : RAM.Heap) (d u t : ℕ) (z : Safe a H b L fuel) :
    Twin (loop I.degree o L R fuel b a H d u t)
      (CPU.execute I.degree o L R (L*99) fuel b a H d u t) := by
  have small : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le h.basic.2.2.1
  induction fuel generalizing b a H d u t with
  | zero => rw [loop,CPU.execute]; exact .visit _ (.halt _)
  | succ fuel ih =>
    rw [loop,CPU.execute]
    apply Twin.visit
    by_cases yes : b < L
    · simp only [ite_eq_left yes,head_eq (space h) z.live.rows,count_eq h yes]
      apply Twin.visit
      by_cases mass : 0 < (header a.index 0 L).val.mass
      · simp only [ite_eq_left mass]
        refine same_sweep h z yes I ?_ _ _ (by trivial) _
        intro e q r
        apply Twin.visit
        rw [(maintain_spec a I.degree o b H e small h.nLarge).1]
        obtain ⟨ok,link⟩ := update_cells z.live h.nLarge I o yes r
        apply ih
        exact next_cells z ok (tree_cells z.heap e)
          (by split <;> omega) link (RAM.update_cost H e)
      · simp only [ite_eq_right mass]
        apply Twin.visit
        rw [(rebuild_spec a I.degree o (b+1) small h.nLarge).1]
        apply ih
        exact next_cells z (refill_cells z.live h.nLarge I _ o) z.heap yes
          (Nat.le_add_right ..) (Nat.le_add_right ..)
    · simp only [ite_eq_right yes]
      exact .visit _ (.halt _)

end Spanning.Memory.Register
