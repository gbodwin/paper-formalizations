import Spanning.FiniteBankCost
import Spanning.FiniteBankSweep

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b f : ℕ} {H : RAM.Heap}

def joinCells (v : Vertex n) (s : Cells n L) (d : Vertex n → ℕ)
    (l u : Bool) (x y : Vertex n) : CPU.Task (Cells n L) :=
  let t := Register.transfer L (view v s) (if l then x else y) (if l then y else x)
  let r := subtractBoth s.table d l u x y s.rows
  let c := groupCost L s.table d l x
  let q := groupCost L s.table d u y
  ⟨⟨t.val.1.labels,t.val.2,r⟩,c+(q+(1+(t.steps+0)))⟩

theorem join_view (h : Limits n L R) (v : Vertex n) (s : Cells n L)
    (z : Safe (view v s) H b L f) (I : Input n) (l u : Bool) (x y : Vertex n) :
    let t := joinCells v s I.degree l u x y
    let r := Register.join (view v s) I.degree L l u x y
    view v t.val = r.val ∧ t.steps = r.steps := by
  constructor
  · have eq := subtract_both h v s z I l u x y
    exact congrArg (fun rows => Live.mk (joinCells v s I.degree l u x y).val.names
      (joinCells v s I.degree l u x y).val.table rows) eq
  · simp only [joinCells,Register.join,← group_cost]
    rfl

def mergeCells (v : Vertex n) (s : Cells n L) (d : Vertex n → ℕ)
    (lo up : W L) (e : Edge n) : CPU.Task (Cells n L) :=
  let l := inside (view v s) lo up e.1
  let u := inside (view v s) lo up e.2
  let t := joinCells v s d l.val u.val (s.names e.1) (s.names e.2)
  ⟨t.val,l.steps+(u.steps+(1+(1+t.steps)))⟩

theorem merge_view (h : Limits n L R) (v : Vertex n) (s : Cells n L)
    (z : Safe (view v s) H b L f) (I : Input n) (lo up : W L) (e : Edge n) :
    let t := mergeCells v s I.degree lo up e
    let r := mergeAt L (view v s) I.degree lo up e
    view v t.val = r.val ∧ t.steps = r.steps := by
  obtain ⟨eq,c⟩ := join_view h v s z I (inside (view v s) lo up e.1).val
    (inside (view v s) lo up e.2).val (s.names e.1) (s.names e.2)
  exact ⟨eq,congrArg (fun k : ℕ => 5+(5+(1+(1+k)))) c⟩

end Spanning.Memory.Register
