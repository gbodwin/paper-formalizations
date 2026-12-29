import Spanning.CPUMaintain
import Spanning.PaySweep

namespace Spanning.Memory.CPU
open Sampling Sampling.Machine Random
variable {n L : ℕ}

/-- The output counters d and u are ghost fields used for coupling.
The live state and heap on recursive calls come from the scalar programs.
The length formula uses a shift, addition and two products. -/
def execute (deg : Vertex n → ℕ) (o : Order n) (L R j : ℕ) :
    ℕ → ℕ → Live (Vertex n) → RAM.Heap → ℕ → ℕ → ℕ → Meter n (Result n)
| 0, _, a, H, d, u, _ => .visit 4 (Meter.endRun H a d u)
| fuel+1, b, a, H, d, u, t =>
  .visit 5 (if b < L then
    let h := header a.index 0 L
    .visit (h.steps+10) (if 0 < h.val.mass then
      scanBatch a deg b L (fun e q =>
        let z := maintain L a deg o b H e
        let change := (commit a deg o b e).2
        .visit (z.steps+8) (execute deg o L R j fuel (if e.isSome then b else b+1)
          z.val.1 z.val.2 (d+State.lengthAt R j b) (u+change) q))
        (State.lengthAt R j b) none t
    else
      let z := rebuild L a deg o (b+1)
      .visit (z.steps+5) (execute deg o L R j fuel (b+1) z.val H d (u+2*n) t))
  else .visit 4 (Meter.endRun H a d u))

theorem afford {v s : ℕ} (h : s ≤ (v+1)*(12*L+32)) :
    s+8+4 ≤ reserve L-1 + rate L*v := by
  have a : 1 ≤ reserve L := by unfold reserve; omega
  have z := Nat.sub_add_cancel a
  unfold rate reserve at *
  nlinarith

theorem pay_execute (deg : Vertex n → ℕ) (small : ∀ x, deg x < 2^L) (hn : 2 ≤ n)
    (o : Order n) (R j fuel b : ℕ) (a : Live (Vertex n)) (H : RAM.Heap) (d u t : ℕ) :
    Pays (rate L) (execute deg o L R j fuel b a H d u t)
      (Meter.loop deg o L R j fuel b a H d u t) 4 := by
  induction fuel generalizing b a H d u t with
  | zero => exact .spend 4 (k := 0) (by decide) (.finish _ _)
  | succ fuel ih =>
    rw [execute,Meter.loop]
    refine .fund 1 (k := 4+rate L) (by omega) ?_
    refine .spend 5 (k := rate L-1) (by unfold rate; omega) ?_
    by_cases yes : b < L
    · simp only [ite_eq_left yes,(header_spec a.index 0 L).1,(header_spec a.index 0 L).2]
      refine .spend _ (k := reserve L) (by unfold rate reserve; omega) ?_
      change Pays _ (if 0 < (view a).massAt L then _ else _) _ _
      by_cases live : 0 < (view a).massAt L
      · simp only [ite_eq_left live]
        apply pay_batch
        intro e q
        obtain ⟨eq,c⟩ := maintain_spec a deg o b H e small hn
        rw [eq]
        exact .fund _ (afford c) (.spend _ (by omega) (ih _ _ _ _ _ _))
      · simp only [ite_eq_right live]
        obtain ⟨eq,c⟩ := rebuild_spec a deg o (b+1) small hn
        rw [eq]
        refine .fund _ (k := (rebuild L a deg o (b+1)).steps+5+4) ?_
          (.spend _ le_rfl (ih _ _ _ _ _ _))
        unfold rate reserve
        nlinarith
    · simp only [ite_eq_right yes]
      exact .spend 4 (k := 0) (by unfold rate reserve; omega) (.finish _ _)

end Spanning.Memory.CPU
