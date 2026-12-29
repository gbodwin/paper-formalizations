import Spanning.WordHeap

namespace Spanning.Memory.Bounds
open Sampling Sampling.Machine Random CPU
variable {n L : ℕ}

open Classical in
/-- Replace the first invalid frame, including a terminal frame, by an arbitrary trap. -/
noncomputable def guarded (trap : Meter n (Result n)) (deg : Vertex n → ℕ) (o : Order n) (L R j : ℕ) :
    ℕ → ℕ → Live (Vertex n) → RAM.Heap → ℕ → ℕ → ℕ → Meter n (Result n)
| 0, b, a, H, d, u, _ => if Safe a H b L 0 then .visit 4 (Meter.endRun H a d u) else trap
| fuel+1, b, a, H, d, u, t =>
  if Safe a H b L (fuel+1) then .visit 5 (if b < L then
    let h := header a.index 0 L
    .visit (h.steps+10) (if 0 < h.val.mass then
      scanBatch a deg b L (fun e q =>
        let z := maintain L a deg o b H e
        let change := (commit a deg o b e).2
        .visit (z.steps+8) (guarded trap deg o L R j fuel (if e.isSome then b else b+1)
          z.val.1 z.val.2 (d+State.lengthAt R j b) (u+change) q))
        (State.lengthAt R j b) none t
    else
      let z := rebuild L a deg o (b+1)
      .visit (z.steps+5) (guarded trap deg o L R j fuel (b+1) z.val H d (u+2*n) t))
  else .visit 4 (Meter.endRun H a d u)) else trap

theorem untrapped (I : Input n) (hn : 2 ≤ n) (large : n ≤ 2^L)
    (trap : Meter n (Result n)) (o : Order n) (R j fuel b : ℕ)
    (a : Live (Vertex n)) (H : RAM.Heap) (d u t : ℕ) (h : Safe a H b L fuel) :
    guarded trap I.degree o L R j fuel b a H d u t =
      CPU.execute I.degree o L R j fuel b a H d u t := by
  have small : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le large
  induction fuel generalizing b a H d u t with
  | zero => rw [guarded,ite_eq_left h,CPU.execute]
  | succ fuel ih =>
    rw [guarded,ite_eq_left h,CPU.execute]
    by_cases yes : b < L
    · simp only [ite_eq_left yes]
      by_cases mass : 0 < (header a.index 0 L).val.mass
      · simp only [ite_eq_left mass]
        apply congrArg (Meter.visit _)
        apply congrArg (Meter.visit _)
        apply batch_congr
        · intro e q r
          rw [(maintain_spec a I.degree o b H e small hn).1]
          obtain ⟨ok,link⟩ := update_cells h.live hn I o yes r
          apply congrArg (Meter.visit _)
          apply ih
          exact next_cells h ok (tree_cells h.heap e)
            (by split <;> omega) link (RAM.update_cost H e)
        · trivial
      · simp only [ite_eq_right mass,(rebuild_spec a I.degree o (b+1) small hn).1]
        apply congrArg (Meter.visit _)
        apply congrArg (Meter.visit _)
        apply congrArg (Meter.visit _)
        apply ih
        exact next_cells h (refill_cells h.live hn I _ o) h.heap yes
          (Nat.le_add_right ..) (Nat.le_add_right ..)
    · simp only [ite_eq_right yes]

end Spanning.Memory.Bounds
