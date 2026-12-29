import Spanning.FiniteAttempt

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b f : ℕ} {a : Live (Vertex n)} {H : RAM.Heap} {A : Type}

def draw (a : Live (Vertex n)) (d : Vertex n → ℕ) (b L : ℕ)
    (next : Edge n → ℕ → Meter n A) : ℕ → ℕ → Meter n A
| 0, _ => .visit 1 (.halt none)
| k+1, i =>
  let retry := draw a d b L next k
  .visit 3 (attempt a d b L i (fun e => next e k) (retry i) (Register.choose a L retry))

def sweep (a : Live (Vertex n)) (d : Vertex n → ℕ) (b L : ℕ)
    (next : Option (Edge n) → ℕ → Meter n A) :
    ℕ → Option (Edge n) → ℕ → Meter n A
| 0, x, t => .visit 1 (next x t)
| k+1, x, t =>
  .visit 3 (Register.choose a L (draw a d b L (fun e q =>
    .visit 17 (sweep a d b L next k (keep x (if use a b L e then some e else none)) q)) t))

theorem same_draw (lim : Limits n L R) (z : Safe a H b L f) (stage : b < L)
    (I : Input n) {p q : Edge n → ℕ → Meter n A} (step : ∀ e t, Twin (p e t) (q e t))
    (k i : ℕ) (row : i < L) :
    Twin (draw a I.degree b L p k i) (untilDraw a I.degree b L q k i) := by
  induction k generalizing i with
  | zero => rw [draw,untilDraw]; exact .visit _ (.halt _)
  | succ k ih =>
    rw [draw,untilDraw]
    exact .visit _ (same_attempt lim z stage I row (fun e => step e k)
      (ih i row) (same_choose (space lim) z.live.rows ih))

theorem same_sweep (lim : Limits n L R) (z : Safe a H b L f) (stage : b < L)
    (I : Input n) {p q : Option (Edge n) → ℕ → Meter n A}
    (step : ∀ x t, Retained a b x → Twin (p x t) (q x t))
    (k : ℕ) (x : Option (Edge n)) (ok : Retained a b x) (t : ℕ) :
    Twin (sweep a I.degree b L p k x t) (scanBatch a I.degree b L q k x t) := by
  induction k generalizing x t with
  | zero => rw [sweep,scanBatch]; exact .visit _ (step x t ok)
  | succ k ih =>
    rw [sweep,scanBatch]
    apply Twin.visit
    apply same_choose (space lim) z.live.rows
    intro i row
    refine same_draw lim z stage I ?_ _ i row
    intro e q
    simp only [use_eq lim z stage,(eligible_spec a b e).1,(eligible_spec a b e).2]
    exact .visit _ (ih _ (kept ok e) q)

end Spanning.Memory.Register
