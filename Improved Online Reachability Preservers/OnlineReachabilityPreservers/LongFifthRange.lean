import OnlineReachabilityPreservers.LongFifthFull
import OnlineReachabilityPreservers.SlenderBudget
import OnlineReachabilityPreservers.LiftedBoxPower

/-! Separate numerical tests. This is a comparison of inequalities,
without a realizability assertion about bridge-free inputs. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LongFifth

theorem box_limit {n p M : ℕ} (np : n ≤ p) (hp : 0 < p)
    (box : LiftedPowerRange n p M) : M^6 ≤ 2^6*p^7 := by
  obtain ⟨d,hd,test⟩ := box
  let X := (d+1)*(d+2)
  have degree : (2*d+2+d*(d+2))*6 ≤ 7*X := by
    unfold X
    by_cases e : d = 1
    · subst d; decide
    have ge : 2 ≤ d := by omega
    nlinarith
  apply (Nat.pow_le_pow_iff_left (by unfold X; positivity : X ≠ 0)).mp
  calc
    _ = (M^X)^6 := by rw [← pow_mul,← pow_mul,mul_comm 6 X]
    _ ≤ (2^X*p^(2*d+2)*p^(d*(d+2)))^6 := Nat.pow_le_pow_left
      (test.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left np _)))) _
    _ = (2^X)^6*p^((2*d+2+d*(d+2))*6) := by rw [mul_assoc,← pow_add,mul_pow,pow_mul p]
    _ ≤ (2^X)^6*p^(7*X) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp degree)
    _ = _ := by rw [mul_pow (2^6),← pow_mul 2,← pow_mul 2,pow_mul p,mul_comm X 6]

theorem range_test (h t : ℕ) (pos : 0 < h) (large : (40*cost h)^5 ≤ t) :
    let n := t^11
    let p := 8*t^11
    let M := 8*t^13
    let q := t^10
    let b := t^11
    Fits n p h M q b ∧ ¬ Slender.Fits n p h M q b ∧ M^5 < n^3*p^3 ∧ ¬ LiftedPowerRange n p M := by
  intro n p M q b
  let K := 40*cost h
  have low : 40 ≤ K := Nat.le_mul_of_pos_right _ (by unfold cost; positivity)
  have kt : K ≤ t := (Nat.le_self_pow (by decide : 5 ≠ 0) K).trans large
  have ht : 40 ≤ t := low.trans kt
  have tpos : 0 < t := by omega
  have square : 8 ≤ t^2 := by nlinarith
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · calc
      _ = 8*t^11*8 := by dsimp [p]; ring
      _ ≤ 8*t^11*t^2 := Nat.mul_le_mul_left _ square
      _ = M := by dsimp [M]; ring
  · change K*max (t^11) (t^11) ≤ _
    rw [max_self]
    calc
      _ ≤ (8*t^2)*t^11 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = M := by dsimp [M]; ring
  · calc
      _ ≤ t*(n^3*b*q^2) := Nat.mul_le_mul_right _ large
      _ = 1*t^65 := by dsimp [n,b,q]; ring
      _ ≤ 8^5*t^65 := Nat.mul_le_mul_right _ (by decide)
      _ = M^5 := by dsimp [M]; ring
  · intro old
    have sk : 8 ≤ 40*Slender.cost h :=
      (show 8 ≤ 40 by decide).trans (Nat.le_mul_of_pos_right _ (by unfold Slender.cost; positivity))
    have lt : M^4 < (40*Slender.cost h)^4*(n^2*b*q^2) := by
      calc
        _ = 8^4*t^52 := by dsimp [M]; ring
        _ < 8^4*t^53 := Nat.mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by omega) (by decide)) (by decide)
        _ = 8^4*(n^2*b*q^2) := by dsimp [n,b,q]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sk _)
    exact lt.not_ge old.power
  · calc
      _ = 8^3*(64*t^65) := by dsimp [M]; ring
      _ < 8^3*(t*t^65) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right (by nlinarith [show 40^5 ≤ t from
          (Nat.pow_le_pow_left low 5).trans large] : 64 < t) (by positivity)) (by decide)
      _ = _ := by dsimp [n,p]; ring
  intro box
  have upper := box_limit (show n ≤ p by dsimp [n,p]; omega) (by dsimp [p]; positivity) box
  have big : 512 < t := (show 512 < 40^5 by decide).trans_le
    ((Nat.pow_le_pow_left low 5).trans large)
  apply upper.not_gt
  calc
    _ = 8^6*(512*t^77) := by dsimp [p]; ring
    _ < 8^6*(t*t^77) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right big (by positivity)) (by decide)
    _ = M^6 := by dsimp [M]; ring

end OnlineReachabilityPreservers.LongFifth
