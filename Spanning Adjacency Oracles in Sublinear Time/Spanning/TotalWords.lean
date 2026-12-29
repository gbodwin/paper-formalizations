import Spanning.TotalRatio

namespace Spanning.Total
open Memory.Bounds Memory.Register
variable {n A B L : ℕ}

def divide (x y : W L) : W L := enc L (x.val/y.val)

theorem divide_eq (x y : W L) :
    (divide x y).val = x.val / y.val := exact_enc (smaller x.isLt (Nat.div_le_self ..))

def wordFactor (n A B l : W L) : W L :=
  let t := plus n (enc L 1)
  if B ≤ mul A t then divide (minus (plus (mul l B) A) (enc L 1)) A
  else mul l t

theorem fit_product (hn : n ≤ 2^L) (hb : B ≤ (2^L)^7) :
    Fits L ((n+1)*B) := by
  apply smaller (fits_pow (by decide : 8 ≤ 8))
  have h : n+1 ≤ 100000000*(2^L) := by
    have := Nat.two_pow_pos L
    omega
  exact (Nat.mul_le_mul h hb).trans_eq (by ring)

theorem factor_register (hn : n ≤ 2^L) (le : L ≤ n) (ab : A ≤ B)
    (hb : B ≤ (2^L)^7) :
    (wordFactor (enc L n) (enc L A) (enc L B) (enc L L)).val = rounded A B n L := by
  have c : 2^L ≤ (2^L)^7 := by
    simpa using Nat.pow_le_pow_right (Nat.two_pow_pos L) (by decide : 1 ≤ 7)
  have m := fit_product hn hb
  have d := fit_product hn (hn.trans c)
  have t : Fits L (n+1) := by
    have u := fit_product hn c
    exact smaller u (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L))
  have nn := exact_enc (smaller t (Nat.le_succ n))
  have aa := exact_enc (smaller m (ab.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))))
  have bb := exact_enc (smaller m (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)))
  have ll := exact_enc (smaller t (le.trans (Nat.le_succ n)))
  obtain ⟨x,y,z⟩ := intermediate_bound le ab
  have k : (plus (enc L n) (enc L 1)).val = n+1 := by
    rw [plus_eq (by rw [nn,one]; exact t),nn,one]
  have u : (mul (enc L A) (plus (enc L n) (enc L 1))).val = A*(n+1) := by
    rw [mul_eq (by rw [aa,k]; exact smaller m y),aa,k]
  have f : (mul (enc L L) (enc L B)).val = L*B := by
    rw [mul_eq (by rw [ll,bb]; exact smaller m ((Nat.le_add_right ..).trans x)),ll,bb]
  have g : (plus (mul (enc L L) (enc L B)) (enc L A)).val = L*B+A := by
    rw [plus_eq (by rw [f,aa]; exact smaller m x),f,aa]
  have h : (mul (enc L L) (plus (enc L n) (enc L 1))).val = L*(n+1) := by
    rw [mul_eq (by rw [ll,k]; exact smaller d (z.trans_eq (Nat.mul_comm ..))),ll,k]
  simp only [wordFactor,rounded,Fin.le_def,bb,u]
  split
  · rw [divide_eq,minus_eq,g,one,aa]
  · exact h

end Spanning.Total
