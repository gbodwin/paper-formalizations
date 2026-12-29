import Spanning.IntegerMachine

/-! The preprocessing program has no graph parameter. Each random choice
may request at most one list position. A degree vector is read separately. -/
namespace Spanning.Random
open Sampling Sampling.Machine
variable {n : ℕ} {A : Type}

inductive Port (n : ℕ) (A : Type) where
| halt (x : Option A)
| coin (m : ℕ) (pos : 0 < m) (next : ℕ → Port n A)
| listAt (x : Vertex n) (m : ℕ) (pos : 0 < m) (next : Edge n → Port n A)

namespace Port

def pair (x : Vertex n) (z : ℕ) :=
  if h : z < n then key x ⟨z,h⟩ else key x x

theorem pair_eq (I : Input n) (x : Vertex n) (z : ℕ) :
    pair x (I.reply (.entry x z)) = readEdge I x z := by
  by_cases h : z < I.degree x
  · have a : z < (I.neighbors x).length := h
    simp only [Input.reply,Input.entry,List.getElem?_eq_getElem a,Option.map_some,
      Option.getD_some,readEdge,dite_eq_left h]
    rw [pair,dite_eq_left (Fin.isLt _)]
    rfl
  · have a : (I.neighbors x).length ≤ z := Nat.le_of_not_lt h
    simp [Input.reply,Input.entry,List.getElem?_eq_none a,pair,readEdge,h]

def eval (I : Input n) : Port n A → Code A
| halt y => .stop y
| coin m p f => .ask m p fun k => eval I (f k)
| listAt x m p f => .ask m p fun k =>
    eval I (f (pair x (I.reply (.entry x k))))

def toss (m : ℕ) (next : ℕ → Port n A) :=
  if h : 0 < m then coin m h next else halt none

def item (x : Vertex n) (m : ℕ) (next : Edge n → Port n A) :=
  if h : 0 < m then listAt x m h next else halt none

theorem toss_eq (I : Input n) (m : ℕ) (f : ℕ → Port n A) :
    eval I (toss m f) = pick m fun k => eval I (f k) := by
  unfold toss pick
  split <;> rfl

theorem item_eq (I : Input n) (x : Vertex n) (m : ℕ) (f : Edge n → Port n A) :
    eval I (item x m f) = pick m fun k => eval I (f (readEdge I x k)) := by
  unfold item pick
  split
  · simp only [eval,pair_eq]
  · rfl

def canonical (hn : 2 ≤ n) : Order n where
  base := ⟨0,by omega⟩
  listed := List.finRange n
  all := by ext; simp
  unique := List.nodup_finRange _

end Port
end Spanning.Random
