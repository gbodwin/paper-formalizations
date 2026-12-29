import Spanning.WordRows

namespace Spanning.Memory.Bounds
open Sampling
variable {n : ℕ}

def ChainOK (m : Chain (Vertex n)) := ∀ p, m.tail p ≤ m.last

structure LiveOK (a : Live (Vertex n)) : Prop where
  links : ChainOK a.table.mem
  heads : ∀ x, a.table.head x ≤ a.table.mem.last
  count : ∀ x, a.table.count x ≤ a.table.mem.last
  rows : Rows a.index n

theorem slide_cells (m : Chain (Vertex n)) (labels : Vertex n → Vertex n)
    (dest : Vertex n) (q k p : ℕ) (ok : ChainOK m) (hq : q ≤ m.last) :
    let z := slide m labels dest q k p
    ChainOK z.mem ∧ z.root ≤ z.mem.last ∧ z.mem.last = m.last+k := by
  induction k generalizing p with
  | zero => exact ⟨ok,hq,rfl⟩
  | succ k ih =>
    obtain ⟨h,t,size⟩ := ih (m.tail p)
    let z := slide m labels dest q k (m.tail p)
    rw [slide]
    refine ⟨?_,le_rfl,congrArg Nat.succ size⟩
    intro i
    change Function.update z.mem.tail (z.mem.last+1) z.root i ≤ z.mem.last+1
    by_cases e : i = z.mem.last+1
    · rw [e,Function.update_self]
      exact Nat.le.step t
    · rw [Function.update_of_ne e]
      exact Nat.le.step (h i)

theorem drop_rows (m : Table (Vertex n)) (d : Vertex n → ℕ) (t : Bool) (i : Vertex n)
    {a : Index (Vertex n)} (h : Rows a n) : Rows (dropOne m d t i a) n := by
  cases t
  · exact h
  · exact remove_rows _ _ _ _ h

theorem merge_cells {a : Live (Vertex n)} (h : LiveOK a)
    (d : Vertex n → ℕ) (b : ℕ) (e : Edge n) :
    let y := (merge a d b e).1
    let i := a.names (if isHere a b e.1 then e.1 else e.2)
    LiveOK y ∧ y.table.mem.last = a.table.mem.last + a.table.count i := by
  intro y i
  let j := a.names (if isHere a b e.1 then e.2 else e.1)
  let z := move a.table a.names i j
  obtain ⟨links,root,size⟩ := slide_cells a.table.mem a.names j (a.table.head j)
    (a.table.count i) (a.table.head i) h.links (h.heads j)
  have s : z.mem.last = a.table.mem.last + a.table.count i := size
  refine ⟨⟨links,?_,?_,?_⟩,size⟩
  · intro x
    change Function.update a.table.head j z.root x ≤ z.mem.last
    by_cases eq : x = j
    · rw [eq,Function.update_self]; exact root
    · rw [Function.update_of_ne eq,s]; exact (h.heads x).trans (Nat.le_add_right ..)
  · intro x
    change Function.update a.table.count j (a.table.count j+a.table.count i) x ≤ z.mem.last
    rw [s]
    by_cases eq : x = j
    · rw [eq,Function.update_self]; exact Nat.add_le_add_right (h.count j) _
    · rw [Function.update_of_ne eq]; exact (h.count x).trans (Nat.le_add_right ..)
  · exact drop_rows _ _ _ _ (drop_rows _ _ _ _ h.rows)

theorem refill_cells {a : Live (Vertex n)} (h : LiveOK a) (hn : 2 ≤ n)
    (I : Input n) (b : ℕ) (o : Machine.Order n) : LiveOK (refill a o.base I.degree b o.listed) := by
  have eq : o.listed.length = n := by
    rw [← List.toFinset_card_of_nodup o.unique,o.all,Finset.card_univ,Fintype.card_fin]
  have z := fill_rows a o.base hn (I.degree_small) b o.listed eq.le
  rw [eq] at z
  exact ⟨h.links,h.heads,h.count,z⟩

theorem begin_cells (o : Machine.Order n) (I : Input n) (hn : 2 ≤ n) :
    LiveOK (startLive o I.degree) := by
  have z : LiveOK (blank o.base) := by
    refine ⟨fun _ => Nat.zero_le _,fun x => x.isLt,fun _ => ?_,?_⟩
    · exact (show 1 ≤ n by omega)
    · exact ⟨fun _ => Nat.zero_le _,fun _ => Nat.zero_le _,fun _ _ => Nat.zero_lt_of_lt o.base.isLt⟩
  exact refill_cells z hn I 0 o

end Spanning.Memory.Bounds
