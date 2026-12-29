import Spanning.Allocation
import Spanning.Timed

namespace Spanning.RAM
open Sampling Sampling.Machine
variable {n h : ℕ} {H : Heap} {t : Bits}

def update (H : Heap) : Option (Edge n) → Heap
| none => H
| some e => (put H H.top (address e) (height n)).1

theorem update_cost (H : Heap) (e : Option (Edge n)) :
    (update H e).top ≤ H.top+(height n+1) := by
  cases e with
  | none => exact Nat.le_add_right .. 
  | some e => exact (put_cost H H.top (address e) (height n)).1.le

theorem update_ok {m : Machine n} (ok : denotes H H.top m.bits (height n))
    (I : Input n) (o : Order n) (b : ℕ) (e : Option (Edge n)) :
    let J := update H e
    denotes J J.top (transition m I o b e).1.bits (height n) := by
  cases e with
  | none => exact ok
  | some e => exact put_ok ok (address e)

structure Local (n : ℕ) where
  mem : Heap
  names : Vertex n → Vertex n

def Local.promised (d : Local n) (u v : Vertex n) : Bool × ℕ :=
  let e := key u v
  let t := lookup d.mem d.mem.top (address e) (height n)
  (t.1 || decide (d.names e.1 ≠ d.names e.2),t.2+2)

def Local.ordinary (d : Local n) (I : Input n) (u v : Vertex n) : Bool × ℕ :=
  let t := d.promised u v
  (I.adj u v && t.1,t.2+1)

theorem promised_eq {m : Machine n} (ok : denotes H H.top m.bits (height n))
    (x y : Vertex n) :
    (Local.mk H m.store.names).promised x y = m.oracle.promised x y := by
  simp only [Local.promised,lookup_ok ok,Machine.oracle,DecoderState.promised]
  rfl

theorem ordinary_eq {m : Machine n} (ok : denotes H H.top m.bits (height n))
    (I : Input n) (x y : Vertex n) :
    (Local.mk H m.store.names).ordinary I x y = m.oracle.ordinary I x y := by
  simp only [Local.ordinary,promised_eq ok,DecoderState.ordinary]

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

def good (I : Input n) (ε : K) (D U B : ℕ) (x : Local n) (d u : ℕ) :=
  x.mem.top ≤ B ∧ d ≤ D ∧ u ≤ U ∧
    ∃ G, Spans I.graph G ∧ (G.card : K) ≤ (1+ε)*n ∧
      (∀ v w, ((x.ordinary I v w).1 = true ↔ key v w ∈ G) ∧
        (x.ordinary I v w).2 = height n+4) ∧
      (∀ v w, key v w ∈ I.graph →
        ((x.promised v w).1 = true ↔ key v w ∈ G) ∧
        (x.promised v w).2 = height n+3)

omit [FloorSemiring K] [IsStrictOrderedRing K] in
theorem output_eq {m : Machine n} (ok : denotes H H.top m.bits (height n))
    {B : ℕ} (cap : H.top ≤ B) (I : Input n) (ε : K) (D U d u : ℕ) :
    good I ε D U B ⟨H,m.store.names⟩ d u ↔ goodOutput I ε D U ⟨m.oracle,d,u⟩ := by
  simp only [good,cap,true_and,ordinary_eq ok,promised_eq ok,goodOutput]

end Spanning.RAM
