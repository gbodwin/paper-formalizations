import Spanning.FinitePut

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R i k : ℕ} {a : Index (Vertex n)}

def update (L : ℕ) (ins : Bool) (a : Index (Vertex n)) (i D : ℕ) (x : Vertex n) :
    CPU.Task (Index (Vertex n)) :=
  let c := enc L (a i).count
  let w := enc L (a i).weight
  let y := enc L D
  if ins then
    let t := plus c (enc L 1)
    let m := plus w y
    let z := CPU.patch a ⟨i,t.val,m.val,c.val,x⟩
    ⟨z.val,5+z.steps⟩
  else
    let t := minus c (enc L 1)
    let m := minus w y
    let k := enc L ((a i).pos x)
    let v := (a i).slot t.val
    let z := CPU.patch a ⟨i,t.val,m.val,k.val,v⟩
    ⟨z.val,11+z.steps⟩

theorem update_insert (h : Limits n L R) (row : i < L) (r : Rows a k) (kn : k < n)
    (I : Input n) (x : Vertex n) :
    update L true a i (I.degree x) x = updateRow true a i (I.degree x) x := by
  obtain ⟨a1,b1,_,_⟩ := row_write h row r _ (I.degree_small x) kn
  have c := exact_enc (smaller a1 (Nat.le_succ _))
  have w := exact_enc (smaller b1 (Nat.le_add_right ..))
  have d := exact_enc (smaller b1 (Nat.le_add_left ..))
  have p : (plus (enc L (a i).count) (enc L 1)).val = (a i).count+1 := by
    rw [plus_eq (by rw [c,one]; exact a1),c,one]
  have q : (plus (enc L (a i).weight) (enc L (I.degree x))).val = (a i).weight+I.degree x := by
    rw [plus_eq (by rw [w,d]; exact b1),w,d]
  simp only [update,ite_true,p,q,c]
  rfl

theorem update_erase (h : Limits n L R) (r : Rows a n) (i : ℕ) (I : Input n) (x : Vertex n) :
    update L false a i (I.degree x) x = updateRow false a i (I.degree x) x := by
  have c := exact_enc (smaller (within h).1 (r.counts i))
  have w := exact_enc (smaller (within h).2 (r.weights i))
  have d := exact_enc (smaller (within h).1 (I.degree_small x).le)
  have pos := exact_enc (smaller (within h).1 (r.positions i x).le)
  simp only [update,Bool.false_eq_true,ite_false,minus_eq,c,w,d,one,pos]
  rfl

end Spanning.Memory.Register
