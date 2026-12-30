import SampleMoment
set_option autoImplicit false
namespace Bridge.Clean.Sampling
variable {P V X : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V}
  {a b q r t : P} {x y z u v : V} {h n d : Nat}
open scoped Classical
open Dye Time.Nest
variable {Y : Type} {l : List X} {m : List Y} {L C K p n' : Nat}

variable {R H j : Nat}

/-- Use an integral height one above the scale at which the diagonal
events could absorb half the ordered pair estimate. -/
theorem payoff (pp : 0<p) (ll : 0<L) (dd : 0<d) (hh : 0<H)
    (cover : 2048*p<L*d^2*H) (cap : K*H≤1024*L)
    (low : p*((L*L)*(d*d))≤R)
    (bill : R*R ≤ p*(p*K)*(R+2*(p*(13825*(p*(j*j))+
      48*((256*L)*(256*L*(256*d*(H+1)))))))) :
    H*L^3*d^4 ≤ (1024*110600)*(p^2*j^2) ∨
    L*d^3 ≤ 1024*384*256^3*2*p := by

  have diag : 2*(p*(p*K)) < R := by
    apply Nat.lt_of_mul_lt_mul_left (a:=H)
    have e := Nat.mul_le_mul_left (2*(p*p)) cap
    have f := Nat.mul_lt_mul_of_pos_left cover (Nat.mul_pos pp ll)
    have a : H*(2*(p*(p*K)))≤(p*L)*(2048*p) := by
      rw [show 2048=2*1024 by decide]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : H*(2*(p*(p*K)))=2*(p*p)*(K*H)))
        (Nat.le_trans e (Nat.le_of_eq (by ac_rfl)))
    apply Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt a f)
    rw [Nat.pow_two]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl :
      p*L*(L*(d*d)*H)=H*(p*((L*L)*(d*d))))) (Nat.mul_le_mul_left H low)
  let Z := (256*L)*(256*L*(256*d*(H+1)))
  have diag' := Nat.mul_le_mul_right R (Nat.le_of_lt diag)
  change R*R ≤ p*(p*K)*(R+2*(p*(13825*(p*(j*j))+48*Z))) at bill
  have either : (p*((L*L)*(d*d)))^2≤p*(p*K)*(8*(p*(13825*(p*(j*j))))) ∨
      (p*((L*L)*(d*d)))^2≤p*(p*K)*(8*(p*(48*Z))) := by
    have low2 := Nat.mul_le_mul low low
    simp only [Nat.pow_two,Nat.mul_add,Nat.mul_assoc, Nat.mul_left_comm p 2,
      Nat.mul_left_comm K 2,Nat.mul_left_comm p 8,Nat.mul_left_comm K 8] at bill diag' low2 ⊢
    omega
  rcases either with e|e
  · left
    have m := Nat.mul_le_mul_right H e
    have z := Nat.mul_le_mul_right (p^4*(8*(13825*j^2))) cap
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos pp (n:=2)) ll)
    rw [show 110600=8*13825 by decide]
    exact Nat.le_trans (Nat.le_of_eq (by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl :
      p^2*L*(H*L^3*d^4)=(p*((L*L)*(d*d)))^2*H)) (Nat.le_trans m (Nat.le_trans
      (Nat.le_of_eq (by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl)) (Nat.le_trans z
      (Nat.le_of_eq (by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl)))))
  right
  have z := Nat.mul_le_mul_right (p^3*(8*48*256^3*L^2*d))
    (Nat.le_trans (Nat.mul_le_mul_left K (by omega : H+1≤2*H))
      (show K*(2*H)≤2*(1024*L) by rw [Nat.mul_left_comm];omega))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos
    (Nat.pow_pos pp (n:=2)) (Nat.pow_pos ll (n:=3))) dd)
  rw [show 384=8*48 by decide]
  exact Nat.le_trans (Nat.le_of_eq (by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl :
    p^2*L^3*d*(L*d^3)=(p*((L*L)*(d*d)))^2)) (Nat.le_trans e (Nat.le_trans
    (Nat.le_of_eq (by unfold Z;simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl)) (Nat.le_trans z
    (Nat.le_of_eq (by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl)))))
end Bridge.Clean.Sampling
