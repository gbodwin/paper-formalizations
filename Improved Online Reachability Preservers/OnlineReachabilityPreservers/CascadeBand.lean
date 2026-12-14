import OnlineReachabilityPreservers.CascadeMargin
import OnlineReachabilityPreservers.CascadeSelection

/-! A cap test on the original lengths, with lengths above 6x
only credited up to 6x. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cascade
open Finset SharedBins
variable {n p M a L : ℕ}

theorem width (hp : 0 < p) (high : 8*p < M) (w : L = 4*M/p)
    (pos : 0 < a) (small : 180*(a*L) ≤ 97*M) :
    let q := p/(2*a)
    0 < q ∧ 2*(a*q) ≤ p ∧ 31*M ≤ 16*(a*(q*L)+a*L) := by
  let q := p/(2*a)
  have len : 31*M ≤ 8*(p*L) := by
    rw [w]
    have := Nat.mod_add_div (4*M) p
    have := Nat.mod_lt (4*M) hp
    omega
  have low : 2*a ≤ p := by
    by_contra! h
    have := Nat.mul_le_mul_right L h.le
    rw [mul_assoc] at this
    omega
  have count : 2*a*q ≤ p := by rw [mul_comm]; exact Nat.div_mul_le_self ..
  have excess : p < 2*a*q+2*a := by
    have := Nat.mod_add_div p (2*a)
    have := Nat.mod_lt p (show 0 < 2*a by omega)
    unfold q
    omega
  refine ⟨(Nat.le_div_iff_mul_le (by omega : 0 < 2*a)).mpr (by omega),by rwa [← mul_assoc],?_⟩
  have rhs := Nat.mul_le_mul_right L excess.le
  rw [add_mul,mul_assoc,mul_assoc,mul_assoc] at rhs
  exact len.trans ((Nat.mul_le_mul_left 8 rhs).trans_eq (by dsimp [q]; ring))

theorem band {I : Type*} (len : I → ℕ) (A : Finset I) (x D : ℕ)
    (pos : 0 < A.card) (low : ∀ i ∈ A, x ≤ len i)
    (share : 83*M+180*(A.card*L) ≤ 180*∑ i ∈ A, min (6*x) (len i))
    (upper : (∑ i ∈ A, len i) ≤ M) (room : 31*M ≤ 16*(A.card*D+A.card*L)) :
    4*M ≤ 9*∑ i ∈ A, min D (len i) := by
  let B := exceed len A D
  have upper' := (sum_le_sum (s := A) (fun i _ => min_le_right (6*x) (len i))).trans upper
  apply margin (x := x) (b := B.card) pos (card_le_card (filter_subset ..)) share upper' room
  · have c : B.card*D = ∑ _ ∈ B, D := by simp
    have d : 6*B.card*x = ∑ _ ∈ B, 6*x := by simp; ring
    rw [c,d]
    unfold B exceed
    rw [sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun i _ => by split <;> omega
  have c : B.card*D = ∑ _ ∈ B, D := by simp
  have d : B.card*x = ∑ _ ∈ B, x := by simp
  have e : A.card*x = ∑ _ ∈ A, x := by simp
  rw [c,d,e]
  unfold B exceed
  rw [sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i h => by have := low i h; split <;> omega

end OnlineReachabilityPreservers.Cascade
