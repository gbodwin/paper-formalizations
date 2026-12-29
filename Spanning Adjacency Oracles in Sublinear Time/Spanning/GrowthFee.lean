import Spanning.GrowthPrices
import Spanning.StageWhp

namespace Spanning.Stage
open Multi Color Scan Shuffle
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def scaleBill (n k x h a u : K) :=
  (k+n+x)*a+24*n+6*u+
    (n*(25*h+37)+k*(60*h+73)+11*u+45*k+70*n+29*u+33*x)

theorem fee_scale (n : ℕ) {r x p : K} (np : (n:K) ≤ p) (pp : 1 ≤ p)
    (kr : n*(2*r*rounds n) ≤ p*(2*rounds n))
    (xp : x ≤ p*(scanFactor (Nat.clog 2 n):K)) :
    charge n (rounds n) r x ≤ p*(feeFactor (Nat.clog 2 n):K) := by
  let h := (height n:K)
  let j := rounds n
  let a := (effort j (Nat.clog 2 n):K)+16
  let b := (scanFactor (Nat.clog 2 n):K)
  have hp : 0 ≤ h := Nat.cast_nonneg _
  have ap : 0 ≤ a := by unfold a; positivity
  rw [show charge n (rounds n) r x = scaleBill (n:K) (n*(2*r*j)) x h a 1 by
    simp [charge,scaleBill,j,h,a]]
  calc
    _ ≤ scaleBill p (p*(2*j)) (p*b) h a p := by
      unfold scaleBill
      gcongr
    _ = _ := by
      unfold scaleBill b a h j rounds
      unfold feeFactor height
      dsimp only
      push_cast
      ring

theorem setup_scale (n : ℕ) {p : K} (np : (n:K) ≤ p) (pp : 1 ≤ p) :
    (setupFee n:K)+9 ≤ p*(10+3+18+12+((Nat.clog 2 n:K)+1)*(12+22)+9) := by
  unfold setupFee
  push_cast
  calc
    _ ≤ 10*p+3*p+18*p+12*p+((Nat.clog 2 n:K)+1)*(12*p+22*p)+9*p := by
      have a : (3:K) ≤ 3*p := le_mul_of_one_le_right (by norm_num) pp
      have b : (12:K) ≤ 12*p := le_mul_of_one_le_right (by norm_num) pp
      have c : (22:K) ≤ 22*p := le_mul_of_one_le_right (by norm_num) pp
      have d : (9:K) ≤ 9*p := le_mul_of_one_le_right (by norm_num) pp
      gcongr
    _ = _ := by ring

end Spanning.Stage
