import Spanning.StageWorst

namespace Spanning.Stage
open Multi Color Scan Shuffle
variable {n : ℕ}

def scanFactor (L : ℕ) := (L+1)*(16*(100*L)+4*(100*L))+1

def feeFactor (L : ℕ) :=
  let j := 100*L
  let h := L+L
  (2*j+1+scanFactor L)*(effort j L+16)+24+6+
    (25*h+37+2*j*(60*h+73)+11+45*(2*j)+70+29+33*scanFactor L)

def multiplier (L : ℕ) :=
  10+3+18+12+(L+1)*(12+22)+9+(L+1)*(feeFactor L+14)

theorem scan_factor (hn : 2 ≤ n) :
    worstScan n (rounds n) ≤ n*base .three n*scanFactor (Nat.clog 2 n) := by
  let j := rounds n
  let p := n*base .three n
  have a : n ≤ p := Nat.le_mul_of_pos_right _ (base_spec .three hn).1
  have h : worstScan n j ≤ (Nat.clog 2 n+1)*(16*j*p+4*j*p)+p :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ a) _)) _
  apply h.trans_eq
  unfold j p rounds scanFactor
  ring

theorem fee_factor (hn : 2 ≤ n) :
    let j := rounds n
    fee n j (2*base .three n*j) (worstScan n j) ≤ n*base .three n*feeFactor (Nat.clog 2 n) := by
  intro j
  let p := n*base .three n
  let k := 2*base .three n*j
  let v := scanFactor (Nat.clog 2 n)
  let h := height n
  have a : n ≤ p := Nat.le_mul_of_pos_right _ (base_spec .three hn).1
  have pp : 1 ≤ p := (by omega : 1 ≤ n).trans a
  have b : n*k = p*(2*j) := by unfold p k; ring
  have z : Prepare.budget n k ≤ p*(25*h+37)+p*(2*j)*(60*h+73)+11*p := by
    unfold Prepare.budget
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ a)
      (Nat.mul_le_mul_right _ b.le)) (Nat.le_mul_of_pos_right _ pp)
  have u : limit n k (worstScan n j) ≤
      p*(25*h+37)+p*(2*j)*(60*h+73)+11*p+45*(p*(2*j))+70*p+29*p+33*(p*v) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add z (Nat.mul_le_mul_left _ b.le)) (Nat.mul_le_mul_left _ a))
      (Nat.le_mul_of_pos_right _ pp)) (Nat.mul_le_mul_left _ (scan_factor hn))
  have f := Nat.mul_le_mul_right (effort j (Nat.clog 2 n)+16)
    (Nat.add_le_add (Nat.add_le_add b.le a) (scan_factor hn))
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add f (Nat.mul_le_mul_left 24 a))
    (Nat.le_mul_of_pos_right 6 pp)) u).trans_eq
  unfold p v h j height rounds feeFactor
  ring

end Spanning.Stage
