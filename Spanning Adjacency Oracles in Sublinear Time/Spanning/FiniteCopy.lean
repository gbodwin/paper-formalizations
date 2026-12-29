import Spanning.FinitePut

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b f k : ℕ} {a : Live (Vertex n)} {H : RAM.Heap}

def copy (c : Chain (Vertex n)) (labels : Vertex n → Vertex n) (dest : Vertex n)
    (q : W L) : ℕ → W L → CPU.Task (Move (Vertex n))
| 0, _ => ⟨⟨c,q.val,labels,0,0⟩,1⟩
| k+1, p =>
  let x := c.vertex p.val
  let t := enc L (c.tail p.val)
  let z := copy c labels dest q k t
  let j := plus (enc L z.val.mem.last) (enc L 1)
  let r := enc L z.val.root
  let m := z.val.mem
  let w := Function.update m.vertex j.val x
  let v := Function.update m.tail j.val r.val
  ⟨⟨⟨j.val,w,v⟩,j.val,Function.update z.val.labels x dest,z.val.reads+2,z.val.writes+3⟩,z.steps+14⟩

theorem copy_eq (c : Chain (Vertex n)) (labels : Vertex n → Vertex n) (dest : Vertex n)
    (q p : W L) (ok : ChainOK c) (root : q.val ≤ c.last) (cap : Fits L (c.last+k)) :
    (copy c labels dest q k p).val = slide c labels dest q.val k p.val ∧
      (copy c labels dest q k p).steps = 14*k+1 := by
  induction k generalizing p with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have s := smaller cap (show c.last+k ≤ _ by omega)
    have t := exact_enc (smaller s ((ok p.val).trans (Nat.le_add_right ..)))
    obtain ⟨e,v⟩ := ih (enc L (c.tail p.val)) s
    rw [t] at e
    obtain ⟨_,r,m⟩ := slide_cells c labels dest q.val k (c.tail p.val) ok root
    have y := exact_enc (smaller s (r.trans m.le))
    have j : (plus (enc L (c.last+k)) (enc L 1)).val = c.last+k+1 := by
      rw [plus_eq (by rw [exact_enc s,one,Nat.add_assoc]; exact cap),exact_enc s,one]
    simp only [copy,slide,e,v,m,j,y,Memory.push]
    exact ⟨trivial,by omega⟩

def transfer (L : ℕ) (a : Live (Vertex n)) (i j : Vertex n) :=
  let m := a.table
  let d := enc L (m.count j)
  let t := enc L (m.count i)
  let y := copy m.mem a.names j (enc L (m.head j)) t.val (enc L (m.head i))
  let h := Function.update m.head j y.val.root
  let c := Function.update m.count j (plus d t).val
  CPU.Task.mk (y.val,Memory.Table.mk y.val.mem h c) (7+y.steps)

theorem transfer_eq (s : Space n L) (z : Safe a H b L (f+1)) (i j : Vertex n)
    (cap : Fits L (a.table.mem.last+a.table.count i)) :
    transfer L a i j = relocate a i j := by
  obtain ⟨_,_,_,u⟩ := fields z s
  have ci := exact_enc (u i).2
  have cj := exact_enc (u j).2
  have pi := exact_enc (u i).1
  have pj := exact_enc (u j).1
  have sum : (plus (enc L (a.table.count j)) (enc L (a.table.count i))).val =
      a.table.count j+a.table.count i := by
    rw [plus_eq (by rw [ci,cj]; exact smaller cap (Nat.add_le_add_right (z.live.count j) _)),ci,cj]
  obtain ⟨e,v⟩ := copy_eq a.table.mem a.names j (enc L (a.table.head j))
    (enc L (a.table.head i)) z.live.links (by rw [pj]; exact z.live.heads j) cap
  rw [pj,pi] at e
  apply task_ext
  · rw [(relocate_spec ..).1]
    simp only [transfer,ci,e,sum,move,amend]
  · rw [(relocate_spec ..).2]
    simp only [transfer,ci,v]
    omega

end Spanning.Memory.Register
