prelude
import Join38

namespace Event38
open LocalGraph JointCover PairLaw WalkMix Branch38

structure Window (n N W a T P Q : Nat) : Prop where
  pos : 0 < n
  order : n ≤ N
  active : 0 < W
  ratio : 0 < a
  num : 0 < P
  den : P ≤ Q
  log : 36*Q*Sharp.floorDeg Sharp.K N ≤ n*P
  lower : 10*(W*Q) ≤ a*(n*P)
  upper : 6*(n*P) ≤ W*Q
  hops : n*Q^T ≤ (n*P)^T

def floorLoad (W a : Nat) := (W-1)/a+1

structure Ready (W a T : Nat) {n : Nat} (f : State n) : Prop where
  pos : 0 < floorLoad W a
  low : ∀ x, floorLoad W a ≤ load id (graph f) x
  high : Fits f W
  every : UnitRouter f T

variable {n N W a T P Q s t A : Nat} {f : State n}

theorem floor_ok (ha : 0 < a) : W ≤ a * floorLoad W a := by
  have h := Nat.lt_mul_div_succ (W-1) ha
  unfold floorLoad; omega

theorem eligible (w : Window n N W a T P Q) (h : PairLaw.Success P Q T f) :
    Ready W a T f := by
  have hp := Nat.lt_of_lt_of_le w.num w.den
  refine ⟨Nat.succ_pos _,?_,?_,h.2⟩
  · intro x
    have h1 : W ≤ load id (graph f) x * a := by
      apply Nat.le_of_mul_le_mul_right _ hp
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10)
      apply Nat.le_trans w.lower
      apply Nat.le_trans (Nat.mul_le_mul_left a (h.1 x).1)
      exact Nat.le_of_eq (by ac_rfl)
    exact (Nat.div_lt_iff_lt_mul w.ratio).mpr
      (Nat.lt_of_lt_of_le (Nat.sub_lt w.active (by decide)) h1)
  · intro x
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans (h.1 x).2 w.upper) hp

theorem virtual (w : Window n N W a T P Q) :
    risk (ER n P Q) (Ready W a T) 1 (N^5) := by
  have h := lemma_B_1 w.num w.den w.order w.log w.hops
  refine ⟨h.1,?_⟩
  rw [Nat.mul_one]
  apply Nat.le_trans _ h.2
  apply Nat.mul_le_mul_right
  apply mono
  intro x _
  by_cases hh : PairLaw.Success P Q T x
  · simp [eligible w hh]
  · simp [hh,Sample.bit];split <;> omega

theorem factor (u : Nat) (h : s ≤ A*n) (hd : 216*A*u ≤ W) : 36*(6*s)*u ≤ n*W := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 36 (Nat.mul_le_mul_left 6 h)))
  apply Nat.le_trans _ (Nat.mul_le_mul_left n hd)
  rw [show 216=36*6 by decide]
  exact Nat.le_of_eq (by ac_rfl)

/-- s is the order used in the denominator. Choose n for local order, N for host order. -/
theorem calibrate (hn : 0 < n) (ho : n ≤ N) (hs : n ≤ s) (hA : s ≤ A*n)
    (ha : 0 < A) (hw : (6*A)^2 ≤ W) (hu : W ≤ 6*s)
    (hd : 216*A*Sharp.floorDeg Sharp.K N ≤ W) (ht : n ≤ W^t) :
    Window n N W (60*A) (2*t) W (6*s) := by
  have hp : 0 < W := Nat.lt_of_lt_of_le (Nat.pow_pos (Nat.mul_pos (by decide) ha)) hw
  refine ⟨hn,ho,hp,Nat.mul_pos (by decide) ha,hp,hu,?_,?_,?_,?_⟩
  · exact factor _ hA hd
  · apply Nat.le_trans (Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left W (Nat.mul_le_mul_left 6 hA)))
    rw [show 60=6*10 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  · exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left W (Nat.mul_le_mul_left 6 hs))
  · have step : W*(6*s)^2 ≤ (n*W)^2 := by
      apply Nat.le_trans (Nat.mul_le_mul_left W (Nat.pow_le_pow_left
        (show 6*s ≤ (6*A)*n by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left 6 hA) 2))
      rw [Nat.mul_pow]
      apply Nat.le_trans (Nat.mul_le_mul_left W (Nat.mul_le_mul_right _ hw))
      rw [Nat.mul_pow,Nat.pow_two W]
      exact Nat.le_of_eq (by ac_rfl)
    rw [Nat.pow_mul,Nat.pow_mul]
    apply Nat.le_trans (Nat.mul_le_mul_right _ ht)
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left step _
end Event38
