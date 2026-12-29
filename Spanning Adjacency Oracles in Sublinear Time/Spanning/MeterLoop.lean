import Spanning.Track

namespace Spanning.Memory.Meter
open Sampling Sampling.Machine Random
variable {n : ℕ}

def endRun (H : RAM.Heap) (a : Live (Vertex n)) (d u : ℕ) : Meter n (Result n) :=
  halt (some ⟨⟨H,a.names⟩,d,u⟩)

/-- Each outer iteration visits one header. A merge or rebuild charges
its actual list/array iteration count. Integer choices count at their
own nodes. Initialization is added by the caller. -/
def loop (deg : Vertex n → ℕ) (o : Order n) (L R j : ℕ) :
    ℕ → ℕ → Live (Vertex n) → RAM.Heap → ℕ → ℕ → ℕ → Meter n (Result n)
| 0, _, a, H, d, u, _ => endRun H a d u
| fuel+1, b, a, H, d, u, t =>
  visit 1 (if b < L then
    if 0 < (view a).massAt L then
      sweep deg (view a) b L (fun e q =>
        let y := commit a deg o b e
        visit y.2 (loop deg o L R j fuel (if e.isSome then b else b+1) y.1
          (RAM.update H e) (d+State.lengthAt R j b) (u+y.2) q)) (State.lengthAt R j b) none t
    else visit (2*n) (loop deg o L R j fuel (b+1)
      (refill a o.base deg (b+1) o.listed) H d (u+2*n) t)
  else endRun H a d u)

theorem erase_loop (deg : Vertex n → ℕ) (o : Order n) (L R j fuel b : ℕ)
    (a : Live (Vertex n)) (H : RAM.Heap) (d u t : ℕ) :
    erase (loop deg o L R j fuel b a H d u t) = streaming deg o L R j fuel b a H d u t := by
  induction fuel generalizing b a H d u t with
  | zero => rfl
  | succ k ih =>
    rw [loop,erase,streaming]
    split
    · split
      · simp only [erase_sweep,erase,ih]
      · rw [erase,ih]
    · rfl

theorem track_loop (deg : Vertex n → ℕ) (o : Order n) (L R j fuel b : ℕ)
    (a : Live (Vertex n)) (H : RAM.Heap) (d u t s C : ℕ)
    (lt : s+fuel+5*t+1 ≤ C+u) :
    Track (fun x => C+x.changes) (loop deg o L R j fuel b a H d u t) s := by
  induction fuel generalizing b a H d u t s with
  | zero => exact (show s ≤ C+u by omega)
  | succ k ih =>
    rw [loop,Track]
    split
    · split
      · apply track_sweep (B := s+1+5*t+1)
        · intro e q z h
          rw [Track]
          exact ih _ _ _ _ _ _ _ (by omega)
        · exact le_rfl
      · rw [Track]
        exact ih _ _ _ _ _ _ _ (by omega)
    · exact (show s+1 ≤ C+u by omega)

end Spanning.Memory.Meter
