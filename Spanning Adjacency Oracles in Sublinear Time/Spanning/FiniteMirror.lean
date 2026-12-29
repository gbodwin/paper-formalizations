import Spanning.FinitePatch

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R i k : ℕ} {a : Index (Vertex n)} {B : Banks n L}

def writeSlot (ins : Bool) (B : Banks n L) (i y : W L) (x : Vertex n) : Banks n L :=
  let c := B.count i
  let m := B.mass i
  if ins then
    putRow B i (plus c (enc L 1)) (plus m y) c x
  else
    let t := minus c (enc L 1)
    let j := B.pos (offset n i (enc L x.val))
    let v := B.atSlot (offset n i t)
    putRow B i t (minus m y) j v

theorem read_back {w : W L} {x : ℕ} (h : w.val = x) : w = enc L x := by
  rw [← h]
  exact Fin.ext (exact_enc w.isLt).symm

theorem write_push (h : Limits n L R) (r : Rows a k) (kn : k < n)
    (I : Input n) (x : Vertex n) (row : i < L) (z : Represents a B) :
    Represents (update L true a i (I.degree x) x).val
      (writeSlot true B (enc L i) (enc L (I.degree x)) x) := by
  obtain ⟨cc,mm,_,_⟩ := z i row
  have ei := exact_enc (x := i) (smaller (space h).total (by omega))
  have q := put_row h z (enc L i) (plus (B.count (enc L i)) (enc L 1))
    (plus (B.mass (enc L i)) (enc L (I.degree x))) (B.count (enc L i)) x
    (by rwa [ei]) (by rw [cc];exact (r.counts i).trans_lt kn)
  rw [ei,read_back cc,read_back mm] at q
  simp only [update,writeSlot,ite_true,read_back cc,read_back mm,(patch_spec _ _).1]
  exact q

theorem write_pop (h : Limits n L R) (r : Rows a n)
    (I : Input n) (x : Vertex n) (row : i < L) (z : Represents a B) :
    Represents (update L false a i (I.degree x) x).val
      (writeSlot false B (enc L i) (enc L (I.degree x)) x) := by
  obtain ⟨cc,mm,ss,pp⟩ := z i row
  have ei := exact_enc (x := i) (smaller (space h).total (by omega))
  let t := minus (B.count (enc L i)) (enc L 1)
  have ht : t.val < n := by
    have d := h.nLarge
    have e := r.counts i
    simp only [t,minus_eq,cc,one]
    omega
  have st := ss t.val ht
  rw [← read_back (w := t) rfl] at st
  have q := put_row h z (enc L i) t (minus (B.mass (enc L i)) (enc L (I.degree x)))
    (B.pos (offset n (enc L i) (enc L x.val))) ((a i).slot t.val)
    (by rwa [ei]) (by rw [pp];exact r.positions i x)
  simp only [update,writeSlot,Bool.false_eq_true,ite_false,(patch_spec _ _).1]
  rw [st]
  dsimp [t] at q ⊢
  rw [ei,read_back (pp x),read_back cc,read_back mm] at q
  rw [read_back (pp x),read_back cc,read_back mm]
  exact q

end Spanning.Memory.Register
