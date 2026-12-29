import Spanning.FiniteCopy
import Spanning.FiniteDrop

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b f : ℕ} {a : Live (Vertex n)} {H : RAM.Heap}

def join (a : Live (Vertex n)) (d : Vertex n → ℕ) (L : ℕ)
    (l u : Bool) (x y : Vertex n) : CPU.Task (Live (Vertex n)) :=
  let f := removeGroup L a.table d l x a.index
  let g := removeGroup L a.table d u y f.val
  let z := Register.transfer L a (if l then x else y) (if l then y else x)
  ⟨⟨z.val.1.labels,z.val.2,g.val⟩,f.steps+(g.steps+(1+(z.steps+0)))⟩

theorem join_eq (h : Limits n L R) (z : Safe a H b L (f+1)) (I : Input n)
    (l u : Bool) (x y : Vertex n)
    (cap : Fits L (a.table.mem.last + a.table.count (if l then x else y))) :
    Register.join a I.degree L l u x y = execMerge a I.degree L l u x y := by
  have d : ∀ v, I.degree v < 2^L := fun v => (I.degree_small v).trans_le h.basic.2.2.1
  have ok : Rows (subtractRow L a.table I.degree l x a.index).val n := by
    rw [(subtract_spec _ _ d _ _ _).1]
    exact drop_rows _ _ _ _ z.live.rows
  simp only [Register.join,execMerge,remove_group h z I l x z.live.rows,remove_group h z I u y ok,
    transfer_eq (space h) z _ _ cap,test]
  rfl

def mergeAt (L : ℕ) (a : Live (Vertex n)) (d : Vertex n → ℕ) (lo up : W L)
    (e : Edge n) : CPU.Task (Live (Vertex n)) :=
  let l := inside a lo up e.1
  let u := inside a lo up e.2
  let z := Register.join a d L l.val u.val (a.names e.1) (a.names e.2)
  ⟨z.val,l.steps+(u.steps+(1+(1+z.steps)))⟩

theorem mergeAt_eq (h : Limits n L R) (z : Safe a H b L (f+1)) (I : Input n)
    (yes : b < L) {e : Edge n} (t : Retained a b (some e)) (lo up : W L)
    (left : lo.val = 2^b) (right : up.val = 2^(b+1)) :
    mergeAt L a I.degree lo up e = combine L a I.degree (2^b) (2^(b+1)) e := by
  have tag : Tags L a := fun x => ((fields z (space h)).2.2.2 x).2
  have cap := (copy_range (space h) z yes t e.1 _ le_rfl).2.1
  rw [apply_ite a.names] at cap
  simp only [mergeAt,combine,inside_eq tag,left,right,load,(check_spec ..).1,
    join_eq h z I _ _ _ _ cap]

end Spanning.Memory.Register
