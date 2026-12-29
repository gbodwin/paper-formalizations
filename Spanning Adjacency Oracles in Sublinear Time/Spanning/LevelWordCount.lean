import Spanning.LevelEncoding
import Spanning.TotalWords

namespace Spanning.Levels
open Memory.Bounds Memory.Register
variable {n A B : ℕ} {K : Type} [Field K] [LinearOrder K] [FloorSemiring K] {ρ : K}

def numerator (n A B d : ℕ) := 2*d*(Nat.clog 2 n*100)*B+A

theorem fits_numerator (ok : Encodes ρ n A B) (I : Input n) (v : Vertex n) :
    Fits (Nat.clog 2 n) (numerator n A B (I.degree v)) := by
  let L := Nat.clog 2 n
  let N := 2^L
  have a : n ≤ N := Nat.le_pow_clog (by decide : 1 < 2) n
  have b : A ≤ 200*N^2 := ok.2.2.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _))
  have u : 200*n*n+1 ≤ 201*N^2 := by
    have p := Nat.mul_le_mul (Nat.mul_le_mul_left 200 a) a
    have q : 1 ≤ N^2 := Nat.one_le_pow _ _ (Nat.two_pow_pos L)
    rw [mul_assoc 200 N N,← sq] at p
    omega
  apply smaller (fits_pow (by decide : 4 ≤ 8))
  apply (ratio_bound I ok.2.1 v).trans
  apply (Nat.mul_le_mul u b).trans
  change _ ≤ 100000000*N^4
  rw [show 201*N^2*(200*N^2) = 40200*N^4 by ring]
  exact Nat.mul_le_mul_right _ (by decide)

def wordCount {L : ℕ} (a b j d : W L) : W L :=
  let x := mul (mul (plus d d) j) b
  Total.divide (minus (plus x a) (enc L 1)) a

theorem word_count {L j d : ℕ} (bp : 0 < B) (jp : 0 < j) (df : Fits L d)
    (jf : Fits L j) (bf : Fits L B) (f : Fits L (2*d*j*B+A)) :
    (wordCount (enc L A) (enc L B) (enc L j) (enc L d)).val = ratioCount A B j d := by
  have af := smaller f (Nat.le_add_left ..)
  have u := smaller f (Nat.le_add_right ..)
  have v := smaller u (Nat.le_mul_of_pos_right _ bp)
  have t := smaller v (Nat.le_mul_of_pos_right _ jp)
  have g : (plus (enc L d) (enc L d)).val = 2*d := by
    rw [plus_eq (by rw [exact_enc df,← two_mul]; exact t),exact_enc df,two_mul]
  have h : (mul (plus (enc L d) (enc L d)) (enc L j)).val = 2*d*j := by
    rw [mul_eq (by rw [g,exact_enc jf]; exact v),g,exact_enc jf]
  have i : (mul (mul (plus (enc L d) (enc L d)) (enc L j)) (enc L B)).val = 2*d*j*B := by
    rw [mul_eq (by rw [h,exact_enc bf]; exact u),h,exact_enc bf]
  unfold wordCount ratioCount
  rw [Total.divide_eq,minus_eq,plus_eq (by rw [i,exact_enc af]; exact f),one,i,exact_enc af]

end Spanning.Levels
