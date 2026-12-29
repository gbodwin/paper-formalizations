import Spanning.CPUTrie
import Spanning.Micro

/-! Ordered-pair dictionaries for spanner queries. Inputs may be
asymmetric and may contain diagonal keys. -/
namespace Spanning.PairSet
open RAM Memory.CPU
variable {n : ℕ}

def write : List (Edge n) → Memory.CPU.Task Heap
| [] => ⟨nilHeap,5⟩
| e :: es =>
  let t := write es
  let y := install t.val (height n) e
  ⟨y.val,t.steps+y.steps+5⟩

theorem write_cost (es : List (Edge n)) :
    (write es).val.top = es.length * (height n+1) ∧
    (write es).steps ≤ es.length * (20*(height n+1)+5)+5 := by
  induction es with
  | nil => simp [write,nilHeap]
  | cons e es ih =>
    obtain ⟨eq,c⟩ := install_spec (write es).val e
    simp only [write,eq,RAM.update,(put_cost ..).1,List.length_cons,Nat.succ_mul es.length,ih.1]
    exact ⟨trivial,by have := ih.2; omega⟩

theorem represents (es : List (Edge n)) :
    let H := (write es).val
    ∃ t, denotes H H.top t (height n) ∧ ∀ e : Edge n,
      (Bits.read (height n) t (Spanning.address e)).1 = true ↔ e ∈ es := by
  induction es with
  | nil =>
    exact ⟨.zero,nil_ok _,fun _ => by simp [Bits.empty_read]⟩
  | cons e es ih =>
    obtain ⟨t,h,a⟩ := ih
    simp only [write,(install_spec _ e).1,RAM.update]
    refine ⟨_,put_ok h (Spanning.address e),fun q => ?_⟩
    rw [Bits.read_insert (Spanning.fits e) (Spanning.fits q),a,List.mem_cons,
      Spanning.address_inj.eq_iff,eq_comm (a := e)]

def regs (H : Heap) (e : Edge n) : Regs :=
  {ptr := H.top,key := Spanning.address e}

def read (H : Heap) (e : Edge n) :=
  (run H (route (height n)) (regs H e)).value

theorem read_write (es : List (Edge n)) (e : Edge n) :
    read (write es).val e = true ↔ e ∈ es := by
  obtain ⟨t,h,a⟩ := represents es
  rw [read,route_value,regs]
  dsimp only
  rw [lookup_ok h]
  exact a e

end Spanning.PairSet
