import Spanning.PayRow

namespace Spanning.Memory.CPU
open Sampling Random
variable {n L : ℕ} {A : Type}

def untilDraw (a : Live (Vertex n)) (d : Vertex n → ℕ) (b L : ℕ)
    (next : Edge n → ℕ → Meter n A) : ℕ → ℕ → Meter n A
| 0, _ => .visit 1 (.halt none)
| t+1, i =>
  let retry := untilDraw a d b L next t
  .visit 3 (attemptRow a d b i (fun e => next e t) (retry i) (chooseRow a L retry))

theorem pay_draw (a : Live (Vertex n)) (d : Vertex n → ℕ) (b : ℕ)
    {f g : Edge n → ℕ → Meter n A}
    (ok : ∀ e t, Pays (rate L) (f e t) (g e t) (reserve L+32)) (t i : ℕ) :
    Pays (rate L) (untilDraw a d b L f t i)
      (Meter.atBin d (view a) b L g t i) (reserve L) := by
  induction t generalizing i with
  | zero => exact .spend 1 (k := 0) (by unfold reserve; omega) (.finish _ _)
  | succ t ih =>
    rw [untilDraw,Meter.atBin]
    exact .spend 3 (by unfold reserve; omega)
      (pay_attempt a d b i (fun e => ok e t) (ih i)
        ((pay_row a ih).relax (by unfold reserve; omega)))

def scanBatch (a : Live (Vertex n)) (d : Vertex n → ℕ) (b L : ℕ)
    (next : Option (Edge n) → ℕ → Meter n A) :
    ℕ → Option (Edge n) → ℕ → Meter n A
| 0, x, t => .visit 1 (next x t)
| k+1, x, t =>
  .visit 3 (chooseRow a L (untilDraw a d b L (fun e q =>
    let z := eligible a (2^b) (2^(b+1)) e
    .visit (z.steps+6) (scanBatch a d b L next k (keep x (if z.val then some e else none)) q)) t))

theorem pay_batch (a : Live (Vertex n)) (d : Vertex n → ℕ) (b : ℕ)
    {f g : Option (Edge n) → ℕ → Meter n A}
    (ok : ∀ e t, Pays (rate L) (f e t) (g e t) (reserve L-1))
    (k : ℕ) (x : Option (Edge n)) (t : ℕ) :
    Pays (rate L) (scanBatch a d b L f k x t)
      (Meter.sweep d (view a) b L g k x t) (reserve L) := by
  induction k generalizing t x with
  | zero =>
    rw [scanBatch,Meter.sweep]
    exact .spend 1 (by unfold reserve; omega) (ok _ _)
  | succ k ih =>
    rw [scanBatch,Meter.sweep]
    refine .spend 3 (k := 16*L+16) (by unfold reserve; omega) ?_
    apply pay_row
    intro i
    apply pay_draw
    intro e q
    simp only [(eligible_spec a b e).1,(eligible_spec a b e).2,observe]
    exact .spend _ (by omega) (ih _ _)

end Spanning.Memory.CPU
