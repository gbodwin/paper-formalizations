import Spanning.FiniteBankAttempt

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b f : ℕ} {a : Live (Vertex n)} {H : RAM.Heap} {A : Type} {B : Banks n L}

def drawB (B : Banks n L) (a : Live (Vertex n)) (d : Vertex n → ℕ) (b : ℕ)
    (next : Edge n → ℕ → Meter n A) : ℕ → ℕ → Meter n A
| 0, _ => .visit 1 (.halt none)
| k+1, i =>
  let retry := drawB B a d b next k
  .visit 3 (bankAttempt B a d b i (fun e => next e k) (retry i) (selectRow B retry))

def sweepB (B : Banks n L) (a : Live (Vertex n)) (d : Vertex n → ℕ) (b : ℕ)
    (next : Option (Edge n) → ℕ → Meter n A) :
    ℕ → Option (Edge n) → ℕ → Meter n A
| 0, x, t => .visit 1 (next x t)
| k+1, x, t =>
  .visit 3 (selectRow B (drawB B a d b (fun e q =>
    .visit 17 (sweepB B a d b next k (keep x (if use a b L e then some e else none)) q)) t))

theorem same_drawB (lim : Limits n L R) (z : Safe a H b L f) (stage : b < L) (m : Represents a.index B)
    (I : Input n) {p q : Edge n → ℕ → Meter n A} (step : ∀ e t, Twin (p e t) (q e t))
    (k i : ℕ) (row : i < L) :
    Twin (drawB B a I.degree b p k i) (untilDraw a I.degree b L q k i) := by
  induction k generalizing i with
  | zero => rw [drawB,untilDraw]; exact .visit _ (.halt _)
  | succ k ih =>
    rw [drawB,untilDraw]
    exact .visit _ (same_bank_attempt lim z stage m I row (fun e => step e k)
      (ih i row) (select_row (space lim) m z.live.rows ih))

theorem same_sweepB (lim : Limits n L R) (z : Safe a H b L f) (stage : b < L) (m : Represents a.index B)
    (I : Input n) {p q : Option (Edge n) → ℕ → Meter n A}
    (step : ∀ x t, Retained a b x → Twin (p x t) (q x t))
    (k : ℕ) (x : Option (Edge n)) (ok : Retained a b x) (t : ℕ) :
    Twin (sweepB B a I.degree b p k x t) (scanBatch a I.degree b L q k x t) := by
  induction k generalizing x t with
  | zero => rw [sweepB,scanBatch]; exact .visit _ (step x t ok)
  | succ k ih =>
    rw [sweepB,scanBatch]
    apply Twin.visit
    apply select_row (space lim) m z.live.rows
    intro i row
    refine same_drawB lim z stage m I ?_ _ i row
    intro e q
    simp only [use_eq lim z stage,(eligible_spec a b e).1,(eligible_spec a b e).2]
    exact .visit _ (ih _ (kept ok e) q)

end Spanning.Memory.Register
