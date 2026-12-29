import Spanning.Removal

/-! A packed array for one degree group, with an inverse position map. Only
live slots are constrained. Deletion moves the last element into the hole. -/
namespace Spanning.Sampling
open Finset

variable {V : Type} [DecidableEq V] {S : Finset V} {d : V → ℕ} {x : V}

structure Packed (V : Type) where
  count : ℕ
  weight : ℕ
  slot : ℕ → V
  pos : V → ℕ

namespace Packed
variable {a : Packed V}

structure Valid (a : Packed V) (S : Finset V) (d : V → ℕ) : Prop where
  size : a.count = S.card
  mass : a.weight = total S d
  read : ∀ i < a.count, a.slot i ∈ S ∧ a.pos (a.slot i) = i
  find : ∀ y ∈ S, a.pos y < a.count ∧ a.slot (a.pos y) = y

def empty (base : V) : Packed V := ⟨0,0,fun _ => base,fun _ => 0⟩

omit [DecidableEq V] in
theorem empty_valid (base : V) (d : V → ℕ) : (empty base).Valid ∅ d := by
  constructor <;> simp [empty,total]

def push (a : Packed V) (d : V → ℕ) (x : V) : Packed V :=
  ⟨a.count+1,a.weight+d x,
   fun i => if i=a.count then x else a.slot i,
   fun y => if y=x then a.count else a.pos y⟩

theorem Valid.push_valid (v : a.Valid S d) (hx : x ∉ S) :
    (a.push d x).Valid (insert x S) d := by
  constructor
  · simp [push,v.size,hx]
  · simp [push,v.mass,total,sum_insert hx,Nat.add_comm]
  · intro i hi
    change i < a.count+1 at hi
    by_cases eq : i = a.count
    · simp [push,eq]
    · obtain ⟨mem,p⟩ := v.read i (by omega)
      have ne : a.slot i ≠ x := fun e => hx (e ▸ mem)
      simp [push,eq,ne,mem,p]
  · intro y hy
    rcases mem_insert.mp hy with rfl|mem
    · simp [push]
    · obtain ⟨lt,eq⟩ := v.find y mem
      have ne : y ≠ x := fun e => hx (e ▸ mem)
      simp [push,ne,lt.ne,eq,lt.trans (Nat.lt_succ_self _)]

def drop (a : Packed V) (d : V → ℕ) (x : V) : Packed V :=
  let last := a.slot (a.count-1)
  ⟨a.count-1,a.weight-d x,
   fun i => if i=a.pos x then last else a.slot i,
   fun y => if y=last then a.pos x else a.pos y⟩

theorem Valid.drop_valid (v : a.Valid S d) (hx : x ∈ S) :
    (a.drop d x).Valid (S.erase x) d := by
  obtain ⟨pos,back⟩ := v.find x hx
  obtain ⟨hl,pl⟩ := v.read (a.count-1) (by omega)
  constructor
  · simp [drop,v.size,card_erase_of_mem hx]
  · have h : total (S.erase x) d + d x = total S d := sum_erase_add _ _ hx
    simp only [drop,v.mass]
    omega
  · intro i hi
    change i < a.count-1 at hi
    obtain ⟨mem,p⟩ := v.read i (by omega)
    by_cases eq : i = a.pos x
    · have ne : a.slot (a.count-1) ≠ x := fun e => by rw [e] at pl; omega
      simp [drop,eq,ne,hl]
    · have ne : a.slot i ≠ x := fun e => eq (by rwa [e,eq_comm] at p)
      have other : a.slot i ≠ a.slot (a.count-1) := fun e => by rw [e,pl] at p; omega
      simp [drop,eq,mem,ne,other,p]
  · intro y hy
    obtain ⟨ne,mem⟩ := mem_erase.mp hy
    obtain ⟨lt,eq⟩ := v.find y mem
    have diff : a.pos y ≠ a.pos x := fun e => ne (by rw [← eq,e,back])
    by_cases last : y = a.slot (a.count-1)
    · have py := congrArg a.pos last
      have small : a.pos x < a.count-1 := by omega
      simp [drop,last,small]
    · have small : a.pos y < a.count-1 := by
        have : a.pos y ≠ a.count-1 := fun e => last (by rw [← eq,e])
        omega
      simp [drop,last,diff,eq,small]

end Packed
end Spanning.Sampling
