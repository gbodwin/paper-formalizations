import Spanning.Protocol
import Spanning.Commit
import Spanning.Online

namespace Spanning.Memory
open Sampling Sampling.Machine Random
variable {n : ℕ}

def streaming (deg : Vertex n → ℕ) (o : Order n) (L R j : ℕ) :
    ℕ → ℕ → Live (Vertex n) → RAM.Heap → ℕ → ℕ → ℕ → Port n (Result n)
| 0, _, a, H, d, u, _ => stop H a d u
| fuel+1, b, a, H, d, u, t =>
  if b < L then
    if 0 < (view a).massAt L then
      online deg (view a) b L (fun e =>
        let y := commit a deg o b e
        streaming deg o L R j fuel (if e.isSome then b else b+1) y.1
          (RAM.update H e) (d+State.lengthAt R j b) (u+y.2)) (State.lengthAt R j b) none t
    else streaming deg o L R j fuel (b+1) (refill a o.base deg (b+1) o.listed) H d (u+2*n) t
  else stop H a d u

theorem streaming_eq (deg : Vertex n → ℕ) (o : Order n) (L R j fuel b : ℕ)
    (a : Live (Vertex n)) (H : RAM.Heap) (d u t : ℕ) :
    streaming deg o L R j fuel b a H d u t = process deg o L R j fuel b a H d u t := by
  induction fuel generalizing b a H d u t with
  | zero => rfl
  | succ k ih =>
    rw [streaming,process]
    split
    · split
      · rw [online_eq]
        apply congrArg (fun f => Port.sample deg (view a) b L (State.lengthAt R j b) f t)
        funext w u'
        exact ih _ _ _ _ _ _
      · exact ih _ _ _ _ _ _
    · rfl

def fast (hn : 2 ≤ n) (L R : ℕ) (seed : Port.Tape n L R) :=
  let o := Port.canonical hn
  Port.degrees fun d => Port.tree seed (streaming d o L R (L*99) (n+L) 0
    (startLive o d) RAM.nilHeap 0 (2*n) (verticesTried n L R))

theorem start_eq (o : Order n) (d : Vertex n → ℕ) :
    Models (startLive o d) (Port.beginState d o).store := by
  let r : Store (Vertex n) := ⟨id,single,fun _ => Packed.empty o.base⟩
  have h : Models (blank o.base) r := ⟨rfl,init_ok _,rfl⟩
  exact refill_ok h o.base d 0 o.listed

theorem fast_eq (hn : 2 ≤ n) (L R : ℕ) (seed : Port.Tape n L R) :
    fast hn L R seed = Port.protocol hn L R seed := by
  unfold fast Port.protocol
  apply congrArg Port.degrees
  funext d
  rw [streaming_eq,process_eq _ _ _ _ _ _ _ (start_eq _ _)]

end Spanning.Memory
