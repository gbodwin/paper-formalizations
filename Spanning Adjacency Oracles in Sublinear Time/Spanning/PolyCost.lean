import Spanning.Priced

namespace Spanning.Price
open Shuffle
variable {n r : ℕ}

/-- For fixed C this expression is a cubic polynomial in L. -/
def overhead (C L : ℕ) :=
  let k := 100*C*L
  let h := L+L
  (k+1)*(effort (25*L) (L+Nat.clog 2 C)+16)+12+5+
    (52+16+33*(426*C^2*L+k)+(25*h+37+k*(60*h+73)+11))

theorem polynomial (hn : 0 < n) (rp : 0 < r) (C : ℕ) :
    total n C r ≤ n*r*overhead C (Nat.clog 2 n) := by
  let L := Nat.clog 2 n
  let k := 100*C*L
  let p := n*r
  let s := n*Color.samples n C r
  let h := height n
  let d := effort (25*L) (Shuffle.width n C)+16
  have eq : s = p*k := by unfold s p k Color.samples L; ring
  have low : n ≤ p := Nat.le_mul_of_pos_right _ rp
  have pos : 1 ≤ p := hn.trans_le low
  have le : slots n C r ≤ p*k+p :=
    Nat.add_le_add ((Nat.mul_le_mul_left n (min_le_left _ _)).trans_eq eq) low
  have ct : coinPrice n C r ≤ (p*k+p)*d + 12*p+5*p := by
    unfold coinPrice
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ le)
      (Nat.mul_le_mul_left 12 low)) (Nat.le_mul_of_pos_right _ pos)
  have a : 426*n*C^2*L ≤ 426*p*C^2*L := by gcongr
  have b : Prepare.budget n (Color.samples n C r) ≤
      p*(25*h+37)+p*k*(60*h+73)+11*p := by
    unfold Prepare.budget
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ low)
      (Nat.mul_le_mul_right _ eq.le)) (Nat.le_mul_of_pos_right _ pos)
  have u : limit n C r ≤ 52*p+16*p+33*(426*p*C^2*L+p*k)+
      (p*(25*h+37)+p*k*(60*h+73)+11*p) := by
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ low) (Nat.le_mul_of_pos_right _ pos))
      (Nat.mul_le_mul_left _ (Nat.add_le_add a eq.le))) b
  apply (Nat.add_le_add ct u).trans_eq
  unfold k p d h L overhead height Shuffle.width
  ring

end Spanning.Price
