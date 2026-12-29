import Spanning.FiniteLegal

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Bounds Random CPU
variable {n L b f R : ℕ} {a : Live (Vertex n)} {H : RAM.Heap} {A : Type} {I : Input n}

theorem legal_draw {p : Edge n → ℕ → Meter n A} (lim : Limits n L R)
    (z : Safe a H b L f) (h : ∀ e t, Legal I L (p e t)) (k i : ℕ) (small : i < L) :
    Legal I L (untilDraw a I.degree b L p k i) := by
  induction k generalizing i with
  | zero => rw [untilDraw,Legal,Legal]; trivial
  | succ k ih =>
    rw [untilDraw,Legal]
    exact legal_attempt lim z small (fun e => h e k) (ih i small) (legal_row (space lim) z ih)

theorem legal_batch {p : Option (Edge n) → ℕ → Meter n A} (lim : Limits n L R)
    (z : Safe a H b L f) (h : ∀ x t, Retained a b x → Legal I L (p x t))
    (k : ℕ) (x : Option (Edge n)) (ok : Retained a b x) (t : ℕ) :
    Legal I L (scanBatch a I.degree b L p k x t) := by
  induction k generalizing t x with
  | zero => rw [scanBatch,Legal]; exact h x t ok
  | succ k ih =>
    rw [scanBatch,Legal]
    apply legal_row (space lim) z
    intro i hi
    apply legal_draw lim z _ _ _ hi
    intro e q
    simp only [Legal,(eligible_spec a b e).1]
    exact ih _ (kept ok e) q

end Spanning.Memory.Register
