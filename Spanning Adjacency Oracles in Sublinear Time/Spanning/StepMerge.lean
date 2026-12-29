import Spanning.Relocate
namespace Spanning.Memory.CPU
open Sampling
variable {n L : ℕ}

def execMerge (a : Live (Vertex n)) (d : Vertex n → ℕ) (L : ℕ)
    (l u : Bool) (x y : Vertex n) : Task (Live (Vertex n)) :=
  let f := subtractRow L a.table d l x a.index
  let g := subtractRow L a.table d u y f.val
  let here := test l
  let z := relocate a (if here.val then x else y) (if here.val then y else x)
  ⟨⟨z.val.1.labels,z.val.2,g.val⟩,f.steps+(g.steps+(here.steps+(z.steps+0)))⟩

def combine (L : ℕ) (a : Live (Vertex n)) (d : Vertex n → ℕ) (lo hi : ℕ)
    (e : Edge n) : Task (Live (Vertex n)) :=
  let l := check a lo hi e.1
  let u := check a lo hi e.2
  let x := load a.names e.1
  let y := load a.names e.2
  let z := execMerge a d L l.val u.val x.val y.val
  ⟨z.val,l.steps+(u.steps+(x.steps+(y.steps+z.steps)))⟩

theorem combine_arith (l u c v w L : ℕ) (one : v ≤ l*(7*L+32)+4)
    (two : w ≤ u*(7*L+32)+4) :
    5+(5+(1+(1+(v+(w+(1+(14*c+8+0)))))) ) ≤ (2*c+2*l+u)*(7*L+32)+29 := by
  have q : 14*c ≤ 2*c*(7*L+32) := by nlinarith
  have t : 0 ≤ l*(7*L+32) := Nat.zero_le _
  linarith

theorem combine_spec (a : Live (Vertex n)) (d : Vertex n → ℕ) (small : ∀ x, d x < 2^L)
    (b : ℕ) (e : Edge n) :
    let z := combine L a d (2^b) (2^(b+1)) e
    z.val = (merge a d b e).1 ∧ z.steps ≤ (merge a d b e).2*(7*L+32)+29 := by
  let l := isHere a b e.1
  let u := isHere a b e.2
  let x := a.names e.1
  let y := a.names e.2
  let i := if l then x else y
  let j := if l then y else x
  let f := dropOne a.table d l x a.index
  have a1 := check_spec a b e.1
  have a2 := check_spec a b e.2
  have one := subtract_spec a.table d small l x a.index
  have two := subtract_spec a.table d small u y f
  have rr := relocate_spec a i j
  have h1 : a.names (if l then e.1 else e.2) = i := by unfold i; cases l <;> rfl
  have h2 : a.names (if l then e.2 else e.1) = j := by unfold j; cases l <;> rfl
  simp only [combine,load,a1.1,a1.2,a2.1,a2.2]
  change (execMerge a d L l u x y).val = _ ∧ 5+(5+(1+(1+(execMerge a d L l u x y).steps))) ≤ _
  simp only [execMerge,test,one.1]
  change Live.mk (relocate a i j).val.1.labels (relocate a i j).val.2
    (subtractRow L a.table d u y f).val = _ ∧
    5+(5+(1+(1+((subtractRow L a.table d l x a.index).steps+((subtractRow L a.table d u y f).steps+
    (1+((relocate a i j).steps+0))))))) ≤ _
  rw [two.1,rr.1,rr.2]
  have h : (merge a d b e) =
      (⟨(move a.table a.names i j).labels,amend a.table i j (move a.table a.names i j),
      dropOne a.table d u y f⟩,2*a.table.count i+2*amount a l e.1+amount a u e.2) := by
    unfold merge
    dsimp only
    rw [h1,h2]
  rw [h]
  exact ⟨rfl,combine_arith (amount a l e.1) (amount a u e.2) (a.table.count i) _ _ L one.2 two.2⟩

end Spanning.Memory.CPU
