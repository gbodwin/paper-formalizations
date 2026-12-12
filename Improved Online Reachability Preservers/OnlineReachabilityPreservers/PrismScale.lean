import OnlineReachabilityPreservers.PrismIncidence
import OnlineReachabilityPreservers.LiftedBoxPower

/-! A prime just above both thresholds saves one layer-width factor
in the branch governed by squared distances. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Prism

theorem scale {w d h : ℕ} (long : 2 ≤ w) (many : 2 ≤ d) (pos : 0 < h) :
    ∃ m : ℕ, 0 < m ∧ Regular w d m ∧ Regular d w m ∧
      (m^h ≤ (2*h)^h*w^(h*h)*d^(h+2) ∨ m^h ≤ (2*h)^h*w^(h*(h+1))*d^h) := by
  have possible : ∃ b : ℕ, d ≤ (b+1)^h :=
    ⟨d,(Nat.le_succ d).trans (Nat.le_self_pow (by omega) _)⟩
  let a := Nat.find possible
  have fit : d ≤ (a+1)^h := Nat.find_spec possible
  have ha : 0 < a := by
    by_contra! n
    rw [show a = 0 by omega,zero_add,one_pow] at fit
    omega
  have small : a^h ≤ d := by
    have := Nat.find_min possible (show a-1 < a by omega)
    rw [Nat.sub_add_cancel ha] at this
    exact le_of_not_ge this
  have base : radix w a ≤ w*a := by
    calc
      _ ≤ (w-1)*a+a := Nat.add_le_add_left ha _
      _ = w*a := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  obtain ⟨q,pq,lt,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (max (h*a^2) w) (by omega)
  let : Fact (Nat.Prime q) := ⟨pq⟩
  obtain ⟨s,sep⟩ := slopes fit (by omega : h*a^2 < q) (by omega : w-1 < q)
  have mq : 0 < space w h a q := by
    have := pq.pos
    unfold space radix
    positivity
  let : NeZero (space w h a q) := ⟨mq.ne'⟩
  obtain ⟨one,two⟩ := both long many sep
  refine ⟨_,mq,one,two,?_⟩
  rcases le_total w (h*a^2) with first|second
  · left
    rw [max_eq_left first] at hi
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left base h) hi) h).trans ?_
    calc
      _ = (2*h)^h*w^(h*h)*(a^h)^(h+2) := by simp only [mul_pow,← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)
  right
  rw [max_eq_right second] at hi
  have bound := hi.trans (Nat.mul_le_mul_right w (show 2 ≤ 2*h by omega))
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left base h) bound) h).trans ?_
  calc
    _ = (2*h)^h*w^(h*(h+1))*(a^h)^h := by simp only [mul_pow,← pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)

end OnlineReachabilityPreservers.Prism
