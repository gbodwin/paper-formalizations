import Spanning.Slide
import Spanning.Patch

namespace Spanning.Memory
open Sampling
variable {V : Type} [DecidableEq V] {m : Table V} {r : V → Row V}

def move (m : Table V) (labels : V → V) (i j : V) :=
  slide m.mem labels j (m.head j) (m.count i) (m.head i)

def amend (m : Table V) (i j : V) (z : Move V) : Table V :=
  ⟨z.mem,Function.update m.head j z.root,Function.update m.count j (m.count j+m.count i)⟩

theorem transfer (h : Represents m r) (labels : V → V) (i j : V) :
    let z := move m labels i j
    let row := prepend (r i).members (r j)
    Represents (amend m i j z) (fun p => if p=j then row.1 else r p) ∧
      z.labels = (overwrite labels j (r i).members).1 ∧
      z.mem.last = m.mem.last+(r i).members.length ∧
      z.reads = 2*(r i).members.length ∧ z.writes = 3*(r i).members.length := by
  intro z row
  have e : z = slide m.mem labels j (m.head j) (r i).members.length (m.head i) := by
    rw [← (h i).2.1]; rfl
  obtain ⟨ext,p,l,s,b,c⟩ := slide_ok (h i).1 (h j).1 labels j
  rw [e]
  refine ⟨?_,l,s,b,c⟩
  intro x
  by_cases hx : x=j
  · subst x
    dsimp only [amend]
    simp only [row,ite_true,prepend_spec,Function.update_self,List.length_append,
      (h j).2.2,(h i).2.1,(h j).2.1]
    exact ⟨p,Nat.add_comm _ _,trivial⟩
  · dsimp only [amend]
    simp only [ite_eq_right hx,Function.update_of_ne hx]
    exact ⟨(h x).1.mono ext,(h x).2⟩

def dropOne (m : Table V) (d : V → ℕ) (active : Bool) (i : V) (a : Index V) :=
  if active then remove m.mem d (m.count i) (m.head i) a else a

theorem dropOne_eq (h : Represents m r) (d : V → ℕ) (active : Bool) (i : V) (a : Index V) :
    dropOne m d active i a = deleteRows a d (if active then (r i).members else []) := by
  cases active with
  | false => rfl
  | true =>
    rw [dropOne, (h i).2.1]
    exact remove_eq (h i).1 d a

theorem drop_both (h : Represents m r) (d : V → ℕ) (l u : Bool) (i j : V) (a : Index V) :
    dropOne m d u j (dropOne m d l i a) =
    deleteRows a d ((if l then (r i).members else []) ++ (if u then (r j).members else [])) := by
  rw [dropOne_eq h,dropOne_eq h]
  simp only [deleteRows,List.foldl_append]

end Spanning.Memory
