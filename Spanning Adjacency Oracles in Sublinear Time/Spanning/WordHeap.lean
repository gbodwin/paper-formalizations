import Spanning.WordCommit

namespace Spanning.Memory.Bounds
open Sampling RAM
variable {n L b f : ℕ} {H : Heap} {a : Live (Vertex n)}

def HeapOK (H : Heap) := ∀ p, (H.cells p).left ≤ H.top ∧ (H.cells p).right ≤ H.top

theorem extend_cells (h : HeapOK H) {u : Node} (l : u.left ≤ H.top)
    (r : u.right ≤ H.top) : HeapOK (alloc H u) := by
  intro p
  by_cases t : p = H.top+1
  · rw [t,show (alloc H u).cells (H.top+1) = u from alloc_here ..]
    exact ⟨Nat.le.step l,Nat.le.step r⟩
  · simp only [alloc,Function.update_of_ne t]
    exact ⟨Nat.le.step (h p).1,Nat.le.step (h p).2⟩

theorem put_cells (h : HeapOK H) (p x k : ℕ) : HeapOK (put H p x k).1 := by
  induction k generalizing p x with
  | zero => exact extend_cells h (u := ⟨true,0,0⟩) (Nat.zero_le _) (Nat.zero_le _)
  | succ k ih =>
    rw [put]
    dsimp only
    split
    · exact extend_cells (ih _ _) le_rfl ((h p).2.trans (put_extends ..).1)
    · exact extend_cells (ih _ _) ((h p).1.trans (put_extends ..).1) le_rfl

theorem tree_cells (h : HeapOK H) (e : Option (Edge n)) : HeapOK (RAM.update H e) := by
  cases e
  · exact h
  · exact put_cells h _ _ _

structure Safe (a : Live (Vertex n)) (H : Heap) (b L f : ℕ) : Prop where
  live : LiveOK a
  heap : HeapOK H
  stage : b ≤ L
  links : a.table.mem.last + f*2^L ≤ n + (n+L)*2^L
  nodes : H.top + f*(height n+1) ≤ (n+L)*(height n+1)

theorem next_cells {z : Live (Vertex n)} {J : Heap} {c : ℕ}
    (h : Safe a H b L (f+1)) (ok : LiveOK z) (hp : HeapOK J)
    (s : c ≤ L) (link : z.table.mem.last ≤ a.table.mem.last + 2^L)
    (node : J.top ≤ H.top + (height n+1)) : Safe z J c L f := by
  obtain ⟨_,_,_,u,v⟩ := h
  rw [Nat.succ_mul] at u v
  exact ⟨ok,hp,s,by omega,by omega⟩

theorem first_cells (hn : 2 ≤ n) (I : Input n) (o : Machine.Order n) (L : ℕ) :
    Safe (startLive o I.degree) nilHeap 0 L (n+L) :=
  ⟨begin_cells o I hn,fun _ => ⟨le_rfl,le_rfl⟩,Nat.zero_le _,le_rfl,
    (Nat.zero_add _).le⟩

end Spanning.Memory.Bounds
