import Spanning.ReadView
import Spanning.Refill

namespace Spanning.Memory
open Sampling Sampling.Machine Random
variable {n : ℕ} {a : Live (Vertex n)} {m : Machine n}

def commit (a : Live (Vertex n)) (d : Vertex n → ℕ) (o : Order n) (b : ℕ) :
    Option (Edge n) → Live (Vertex n) × ℕ
| none => (refill a o.base d (b+1) o.listed,2*n)
| some e =>
  let z := merge a d b e
  (z.1,z.2+(height n+1))

theorem commit_ok (h : Models a m.store) (d : Vertex n → ℕ) (o : Order n)
    (b : ℕ) (e : Option (Edge n)) :
    let x := commit a d o b e
    let y := Port.change d m o b e
    Models x.1 y.1.store ∧ x.2 = y.2 ∧
    x.1.table.mem.last ≤ a.table.mem.last+x.2 := by
  cases e with
  | none => exact ⟨refill_ok h ..,rfl,Nat.le_add_right ..⟩
  | some e =>
    obtain ⟨ok,eq,size⟩ := merge_ok h d b e
    simp only [commit,Port.change,Bits.insert_cost]
    exact ⟨ok,congrArg (· + (height n+1)) eq,
      size.trans (Nat.add_le_add_left (eq.symm.le.trans (Nat.le_add_right ..)) _)⟩

def stop (H : RAM.Heap) (a : Live (Vertex n)) (d u : ℕ) : Port n (Result n) :=
  .halt (some ⟨⟨H,a.names⟩,d,u⟩)

theorem stop_eq (h : Models a m.store) (H : RAM.Heap) (d u : ℕ) :
    stop H a d u = Port.returnState H m d u := by
  rw [stop,Port.returnState,h.1]

def process (deg : Vertex n → ℕ) (o : Order n) (L R j : ℕ) :
    ℕ → ℕ → Live (Vertex n) → RAM.Heap → ℕ → ℕ → ℕ → Port n (Result n)
| 0, _, a, H, d, u, _ => stop H a d u
| fuel+1, b, a, H, d, u, t =>
  if b < L then
    if 0 < (view a).massAt L then
      Port.sample deg (view a) b L (State.lengthAt R j b) (fun w =>
        let e := scanTape (view a) b w
        let y := commit a deg o b e
        process deg o L R j fuel (if e.isSome then b else b+1) y.1
          (RAM.update H e) (d+State.lengthAt R j b) (u+y.2)) t
    else process deg o L R j fuel (b+1) (refill a o.base deg (b+1) o.listed) H d (u+2*n) t
  else stop H a d u

theorem process_eq (deg : Vertex n → ℕ) (o : Order n) (L R j fuel b : ℕ)
    (h : Models a m.store) (H : RAM.Heap) (d u t : ℕ) :
    process deg o L R j fuel b a H d u t = Port.build deg o L R j fuel b m H d u t := by
  induction fuel generalizing b a m H d u t with
  | zero => exact stop_eq h .. 
  | succ k ih =>
    rw [process,Port.build,same_mass h]
    split
    · split
      · rw [same_sample h]
        apply congrArg (fun f => Port.sample deg m b L (State.lengthAt R j b) f t)
        funext w
        simp only [same_scan h]
        obtain ⟨ok,eq,_⟩ := commit_ok h deg o b (scanTape m b w)
        rw [eq]
        exact funext fun _ => ih _ ok _ _ _ _
      · exact ih _ (m := Port.rebuild deg m o b) (refill_ok h ..) _ _ _ _
    · exact stop_eq h ..

end Spanning.Memory
