import Spanning.RegularQuery

namespace Spanning.PairSet
open RAM Finset
open Memory.CPU (install install_spec)
variable {n : ℕ} {H : Heap} {S : Graph (Vertex n)}

structure Encodes (H : Heap) (S : Graph (Vertex n)) : Prop where
  count : H.top = S.card*(height n+1)
  raw : ∃ t, denotes H H.top t (height n)
  exactBit : ∀ e, read H e = true ↔ e ∈ S

theorem empty_encodes (n : ℕ) : Encodes nilHeap (∅ : Graph (Vertex n)) := by
  refine ⟨by simp [nilHeap],⟨.zero,nil_ok _⟩,?_⟩
  intro e
  simpa [write] using read_write [] e

theorem Encodes.safe (h : Encodes H S) : Secure H n := by
  intro e
  obtain ⟨t,a⟩ := h.raw
  have size : S.card ≤ n*n := by simpa [Vertex] using card_le_univ S
  have top : H.top ≤ cap n := h.count.le.trans
    ((Nat.mul_le_mul_right _ size).trans (capacity n).1)
  apply route_safe (t := t) a
  exact ⟨top,le_rfl,(fits e).le.trans (capacity n).2,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

def addKey (H : Heap) (e : Edge n) : Memory.CPU.Task Heap :=
  let p := Regular.testKey H e
  if p.val then ⟨H,p.steps+1⟩ else
    let q := install H (height n) e
    ⟨q.val,p.steps+1+q.steps⟩

theorem key_cost (H : Heap) (e : Edge n) :
    (addKey H e).steps ≤ 25*height n+24 := by
  have q := (install_spec H e).2
  simp only [addKey,(Regular.test_key H e).2]
  split <;> dsimp only <;> omega

theorem Encodes.add (h : Encodes H S) (e : Edge n) : Encodes (addKey H e).val (insert e S) := by
  rw [addKey]
  dsimp only
  rw [(Regular.test_key H e).1]
  split
  · rename_i he
    rw [insert_eq_of_mem ((h.exactBit _).mp he)]
    exact h
  · rename_i he
    obtain ⟨t,a⟩ := h.raw
    have no : e ∉ S := mt (h.exactBit _).mpr he
    simp only [(install_spec H e).1,RAM.update]
    have p := put_ok a (Spanning.address e)
    refine ⟨?_,⟨_,p⟩,?_⟩
    · rw [(put_cost ..).1,card_insert_of_notMem no,Nat.succ_mul,h.count]
    intro x
    have q := h.exactBit x
    simp only [read,route_value,regs,lookup_ok a] at q
    simp only [read,route_value,regs,lookup_ok p,Bits.read_insert (fits e) (fits x),
      Spanning.address_inj.eq_iff,mem_insert,q,eq_comm (a := e)]

end Spanning.PairSet
