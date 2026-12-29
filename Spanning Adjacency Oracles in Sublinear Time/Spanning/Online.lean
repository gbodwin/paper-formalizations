import Spanning.ScanCons

namespace Spanning.Memory
open Sampling Sampling.Machine Random
variable {n : ℕ} {A : Type}

def keep (x y : Option (Edge n)) := match x with
| none => y
| some e => some e

def observe (m : Machine n) (b : ℕ) (x : Option (Edge n)) (e : Edge n) :=
  keep x (if hit m b e then some e else none)

theorem observe_eq (m : Machine n) (b : ℕ) (x : Option (Edge n)) (e : Edge n)
    {k : ℕ} (w : Fin k → Edge n) :
    keep (observe m b x e) (m.scanTape b w) =
      keep x (m.scanTape b (Lottery.push e w)) := by
  rw [scan_cons,observe]
  cases x <;> split <;> rfl

/-- Store one optional edge. Once found, retain it while consuming
the remaining draws so that even the deadline semantics is unchanged. -/
def online (d : Vertex n → ℕ) (m : Machine n) (b L : ℕ)
    (next : Option (Edge n) → ℕ → Port n A) : ℕ → Option (Edge n) → ℕ → Port n A
| 0, x, t => next x t
| k+1, x, t =>
  Port.bin m L (Port.atBin d m b L (fun e => online d m b L next k (observe m b x e)) t)

theorem online_eq (d : Vertex n → ℕ) (m : Machine n) (b L : ℕ)
    (next : Option (Edge n) → ℕ → Port n A) (k : ℕ) (x : Option (Edge n)) (t : ℕ) :
    online d m b L next k x t =
    Port.sample d m b L k (fun w => next (keep x (m.scanTape b w))) t := by
  induction k generalizing x t with
  | zero => cases x <;> rfl
  | succ k ih =>
    rw [online,Port.sample]
    apply congrArg (fun f => Port.bin m L (Port.atBin d m b L f t))
    funext e u
    rw [ih]
    simp only [observe_eq]

end Spanning.Memory
