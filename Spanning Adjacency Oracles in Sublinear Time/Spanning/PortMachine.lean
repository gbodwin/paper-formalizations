import Spanning.PortDraw

namespace Spanning.Random.Port
open Sampling Sampling.Machine State
variable {n : ℕ}

def beginState (d : Vertex n → ℕ) (o : Order n) : Machine n :=
  ⟨Store.fresh o.base o.listed id single d 0,.zero⟩

def rebuild (d : Vertex n → ℕ) (m : Machine n) (o : Order n) (b : ℕ) : Machine n :=
  ⟨Store.fresh o.base o.listed m.store.names m.store.table d (b+1),m.bits⟩

def change (d : Vertex n → ℕ) (m : Machine n) (o : Order n) (b : ℕ) :
    Option (Edge n) → Machine n × ℕ
| none => (rebuild d m o b,2*n)
| some e =>
  let a := m.store.update d b e
  let z := Bits.insertAt (height n) m.bits (address e)
  (⟨a.1,z.1⟩,a.2+z.2)

theorem change_eq (I : Input n) (m : Machine n) (o : Order n) (b : ℕ) (e : Option (Edge n)) :
    change I.degree m o b e = transition m I o b e := by
  cases e <;> rfl

def returnState (H : RAM.Heap) (m : Machine n) (d u : ℕ) : Port n (Result n) :=
  halt (some ⟨⟨H,m.store.names⟩,d,u⟩)

def build (deg : Vertex n → ℕ) (o : Order n) (L R j : ℕ) :
    ℕ → ℕ → Machine n → RAM.Heap → ℕ → ℕ → ℕ → Port n (Result n)
| 0, _, m, H, d, u, _ => returnState H m d u
| fuel+1, b, m, H, d, u, t =>
  if b < L then
    if 0 < m.massAt L then
      sample deg m b L (lengthAt R j b) (fun w =>
        let e := scanTape m b w
        let y := change deg m o b e
        build deg o L R j fuel (if e.isSome then b else b+1) y.1
          (RAM.update H e) (d+lengthAt R j b) (u+y.2)) t
    else build deg o L R j fuel (b+1) (rebuild deg m o b) H d (u+2*n) t
  else returnState H m d u

theorem build_eq (I : Input n) (o : Order n) (L R j fuel b : ℕ)
    (m : Machine n) (H : RAM.Heap) (d u t : ℕ) :
    eval I (build I.degree o L R j fuel b m H d u t) =
      execute I o L R j fuel b m H d u t := by
  induction fuel generalizing b m H d u t with
  | zero => rfl
  | succ k ih =>
    rw [build,execute]
    split
    · split
      · simp only [sample_eq,ih,change_eq]
      · exact ih _ _ _ _ _ _
    · rfl

end Spanning.Random.Port
