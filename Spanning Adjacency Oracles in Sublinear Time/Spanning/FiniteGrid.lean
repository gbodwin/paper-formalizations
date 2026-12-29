import Spanning.FiniteTwin

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds
variable {n L R i j : ℕ} {a : Live (Vertex n)}

def offset (n : ℕ) (i j : W L) := plus (mul i (enc L n)) j

def grid (a : Live (Vertex n)) (L : ℕ) (x : W L) : Vertex n :=
  (a.index (x.val/n)).slot (x.val%n)

def slot (a : Live (Vertex n)) (L i j : ℕ) : Vertex n :=
  grid a L (offset n (enc L i) (enc L j))

theorem offset_eq (h : Limits n L R) (row : i < L) (col : j < n) :
    (offset n (enc L i) (enc L j)).val = i*n+j := by
  have idx := exact_enc (x := i) (smaller (space h).total (by omega))
  have nn := exact_enc (within h).1
  have jj := exact_enc (smaller (within h).1 col.le)
  have z : Fits L (i*n+j) := position (space h) row col
  have p : (mul (enc L i) (enc L n)).val = i*n := by
    rw [mul_eq (by rw [idx,nn]; exact smaller z (Nat.le_add_right ..)),idx,nn]
  rw [offset,plus_eq (by rw [p,jj]; exact z),p,jj]

theorem slot_eq (h : Limits n L R) (row : i < L) (col : j < n) :
    slot a L i j = (a.index i).slot j := by
  rw [slot,grid,offset_eq h row col,Nat.mul_comm i,Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt col,Nat.mul_add_div (by omega : 0 < n),Nat.div_eq_of_lt col,
    Nat.add_zero]

def hi (L i : ℕ) : W L :=
  enc L (2^(plus (enc L i) (enc L 1)).val)

theorem hi_eq (h : Limits n L R) (row : i < L) : (hi L i).val = 2^(i+1) := by
  have p : Fits L (i+1) := smaller (space h).total (by omega)
  have eq := exact_enc (x := i) (smaller p (by omega))
  rw [hi,plus_eq (by rw [eq,one]; exact p),eq,one]
  exact exact_enc (smaller (space h).shift (Nat.pow_le_pow_right (by decide) (by omega)))

end Spanning.Memory.Register
