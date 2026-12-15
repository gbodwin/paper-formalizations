import OnlineReachabilityPreservers.ZoneMulberryTrim

/-! The loss is quadratic in selected mass. A chord on the relevant interval
turns the failed peeling estimates into linear inequalities. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Mulberry
open Finset HundredMean
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k r S T : ℕ} {rows : Fin p → List (Fin n)} {B : Finset (Fin p)}

variable {u v P z a b : ℕ}

theorem chord (low : a*P ≤ b*u) (high : u ≤ P) :
    b*u^2 + a*P^2 ≤ (a+b)*P*u := by
  zify at *
  nlinarith only [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)]

theorem plain (pos : 0 < P) (high : u ≤ P)
    (loss : 31*P*u ≤ 31*P*v + 2*u^2) (fee : 2*v ≤ P) :
    500*u ≤ 259*P := by
  by_contra! big
  have a := chord big.le high
  nlinarith only [a,loss,Nat.mul_le_mul_left P fee,Nat.mul_lt_mul_of_pos_left big pos,
    show 0 ≤ P^2 by omega]

theorem colored (pos : 0 < P) (high : u ≤ P)
    (loss : 31*P*u ≤ 31*P*v + 2*u^2) (fee : 18*v ≤ 5*(P+z)) :
    512*u ≤ 145*P + 155*z := by
  by_cases big : 5*P ≤ 18*u
  · have a := chord big high
    apply Nat.le_of_mul_le_mul_left _ pos
    nlinarith only [a,loss,Nat.mul_le_mul_left P fee]
  omega

theorem third (pos : 0 < P) (high : u ≤ P)
    (loss : 31*P*u ≤ 31*P*v + 2*u^2) (fee : 18*v ≤ 5*(P+z))
    (fit : 31*z ≤ 16*u) : 1000*u < 333*P := by
  by_contra! big
  have a := chord big high
  nlinarith only [a,loss,Nat.mul_le_mul_left P fee,Nat.mul_le_mul_left P fit,
    Nat.mul_le_mul_left P big,show 0 < P^2 by positivity]

end OnlineReachabilityPreservers.Mulberry
