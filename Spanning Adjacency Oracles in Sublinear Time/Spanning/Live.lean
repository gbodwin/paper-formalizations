import Spanning.Transfer

namespace Spanning.Memory
open Sampling
variable {V : Type} [DecidableEq V] [Fintype V]

structure Live (V : Type) where
  names : V → V
  table : Table V
  index : Index V

def Models (m : Live V) (r : Store V) :=
  m.names = r.names ∧ Represents m.table r.table ∧ m.index = r.index

def isHere (m : Live V) (b : ℕ) (x : V) :=
  let k := m.table.count (m.names x)
  decide (2^b ≤ k ∧ k < 2^(b+1))

def amount (m : Live V) (a : Bool) (x : V) :=
  if a then m.table.count (m.names x) else 0

def merge (m : Live V) (d : V → ℕ) (b : ℕ) (e : V × V) : Live V × ℕ :=
  let l := isHere m b e.1
  let u := isHere m b e.2
  let i := m.names (if l then e.1 else e.2)
  let j := m.names (if l then e.2 else e.1)
  let z := move m.table m.names i j
  let rows := dropOne m.table d u (m.names e.2) (dropOne m.table d l (m.names e.1) m.index)
  let cost := 2*m.table.count i+2*amount m l e.1+amount m u e.2
  (⟨z.labels,amend m.table i j z,rows⟩,cost)

variable {m : Live V} {r : Store V}

omit [DecidableEq V] [Fintype V] in
theorem active_eq (h : Models m r) (b : ℕ) (x : V) :
    isHere m b x = current r.table r.names b x := by
  rw [isHere,current,h.1,(h.2.1 _).2.2]

omit [DecidableEq V] [Fintype V] in
theorem amount_eq (h : Models m r) (a : Bool) (x : V) :
    amount m a x = (if a then (r.table (r.names x)).members else []).length := by
  cases a with
  | false => rfl
  | true => rw [amount,h.1]; exact (h.2.1 _).2.1

omit [Fintype V] in
theorem merge_ok (h : Models m r) (d : V → ℕ) (b : ℕ) (e : V × V) :
    Models (merge m d b e).1 (r.update d b e).1 ∧
    (merge m d b e).2 = (r.update d b e).2 ∧
    (merge m d b e).1.table.mem.last ≤ m.table.mem.last + (r.update d b e).2 := by
  let l := current r.table r.names b e.1
  let i := r.names (if l then e.1 else e.2)
  let j := r.names (if l then e.2 else e.1)
  obtain ⟨ok,lab,last,_,_⟩ := transfer h.2.1 r.names i j
  simp only [merge,Store.update,active_eq h,amount_eq h,h.1,h.2.2]
  refine ⟨⟨lab,ok,drop_both h.2.1 ..⟩,?_,?_⟩
  · simp only [overwrite_eq,prepend_spec,List.length_append,(h.2.1 _).2.1]
    omega
  · simp only [amend,overwrite_eq,prepend_spec,List.length_append]
    dsimp only [i,j,l] at last
    omega

end Spanning.Memory
