import Spanning.Chain

namespace Spanning.Memory
open Sampling
variable {V : Type} [DecidableEq V]

structure Move (V : Type) where
  mem : Chain V
  root : ℕ
  labels : V → V
  reads : ℕ
  writes : ℕ

/-- Copy only the source row. Each iteration reads the vertex and tail,
writes both to a new cell, and redirects the vertex's component label. -/
def slide (a : Chain V) (labels : V → V) (dest : V) (q : ℕ) : ℕ → ℕ → Move V
| 0, _ => ⟨a,q,labels,0,0⟩
| k+1, p =>
  let x := a.vertex p
  let z := slide a labels dest q k (a.tail p)
  ⟨push z.mem x z.root,z.mem.last+1,Function.update z.labels x dest,z.reads+2,z.writes+3⟩

variable {a : Chain V} {p q : ℕ} {xs ys : List V}

theorem slide_ok (left : Path a p xs) (right : Path a q ys) (labels : V → V) (dest : V) :
    let z := slide a labels dest q xs.length p
    Extends a z.mem ∧ Path z.mem z.root (xs ++ ys) ∧
    z.labels = (overwrite labels dest xs).1 ∧ z.mem.last = a.last+xs.length ∧
    z.reads = 2*xs.length ∧ z.writes = 3*xs.length := by
  induction xs generalizing p with
  | nil => exact ⟨⟨le_rfl,fun _ _ => ⟨rfl,rfl⟩⟩,right,rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨_,_,v,h⟩ := left
    obtain ⟨ext,ok,eq,f,r,w⟩ := ih h
    simp only [List.length_cons,slide,v,List.cons_append,overwrite]
    refine ⟨ext.trans (push_extends ..),ok.cons _,?_,?_,?_,?_⟩
    · rw [eq]
      funext y
      by_cases hy : y=x
      · subst y
        simp
      · simp [hy]
    · simp only [push,f,Nat.add_assoc]
    · omega
    · omega

end Spanning.Memory
