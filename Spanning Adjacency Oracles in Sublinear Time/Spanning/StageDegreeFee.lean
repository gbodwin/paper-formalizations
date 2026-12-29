import Spanning.StageDegree

namespace Spanning.Stage
open Multi Color Scan Shuffle
variable {n b : ℕ}

def degreeTime (n b : ℕ) :=
  let j := rounds n
  setupFee n+9+(Nat.clog 2 n+1)*(fee n j (2*b*j) (degreeScan n j b)+14)

theorem degree_factor (bp : 0 < b) :
    degreeScan n (rounds n) b ≤ n*b*scanFactor (Nat.clog 2 n) := by
  let j := rounds n
  let p := n*b
  have a : n ≤ p := Nat.le_mul_of_pos_right _ bp
  have h : degreeScan n j b ≤ (Nat.clog 2 n+1)*(16*j*p+4*j*p)+p :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ a) _)) _
  apply h.trans_eq
  unfold j p rounds scanFactor
  ring

theorem degree_fee (hn : 2 ≤ n) (bp : 0 < b) :
    let j := rounds n
    fee n j (2*b*j) (degreeScan n j b) ≤ n*b*feeFactor (Nat.clog 2 n) := by
  intro j
  let p := n*b
  let k := 2*b*j
  let v := scanFactor (Nat.clog 2 n)
  let h := height n
  have a : n ≤ p := Nat.le_mul_of_pos_right _ bp
  have pp : 1 ≤ p := (by omega : 1 ≤ n).trans a
  have eq : n*k = p*(2*j) := by unfold p k; ring
  have z : Prepare.budget n k ≤ p*(25*h+37)+p*(2*j)*(60*h+73)+11*p := by
    unfold Prepare.budget
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ a)
      (Nat.mul_le_mul_right _ eq.le)) (Nat.le_mul_of_pos_right _ pp)
  have u : limit n k (degreeScan n j b) ≤
      p*(25*h+37)+p*(2*j)*(60*h+73)+11*p+45*(p*(2*j))+70*p+29*p+33*(p*v) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add z (Nat.mul_le_mul_left _ eq.le)) (Nat.mul_le_mul_left _ a))
      (Nat.le_mul_of_pos_right _ pp)) (Nat.mul_le_mul_left _ (degree_factor (n := n) bp))
  have f := Nat.mul_le_mul_right (effort j (Nat.clog 2 n)+16)
    (Nat.add_le_add (Nat.add_le_add eq.le a) (degree_factor (n := n) bp))
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add f (Nat.mul_le_mul_left 24 a))
    (Nat.le_mul_of_pos_right 6 pp)) u).trans_eq
  unfold p v h j height rounds feeFactor
  ring

theorem degree_worst (hn : 2 ≤ n) (bp : 0 < b) :
    degreeTime n b ≤ n*b*multiplier (Nat.clog 2 n) := by
  let L := Nat.clog 2 n
  let p := n*b
  have a : n ≤ p := Nat.le_mul_of_pos_right _ bp
  have pp : 1 ≤ p := (by omega : 1 ≤ n).trans a
  have h : setupFee n+9 ≤ 10*p+3*p+18*p+12*p+(L+1)*(12*p+22*p)+9*p := by
    have b := Nat.mul_le_mul_left (L+1) (Nat.add_le_add (Nat.mul_le_mul_left 12 a)
      (Nat.le_mul_of_pos_right 22 pp))
    unfold setupFee
    unfold L at *
    omega
  have u := Nat.mul_le_mul_left (L+1) (Nat.add_le_add (degree_fee hn bp)
    (Nat.le_mul_of_pos_right 14 pp))
  apply (Nat.add_le_add h u).trans_eq
  unfold multiplier p L
  ring

end Spanning.Stage
