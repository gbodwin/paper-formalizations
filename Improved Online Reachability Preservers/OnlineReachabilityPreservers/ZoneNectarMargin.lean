import OnlineReachabilityPreservers.ZoneNectarGrowth

/-! Margins for an explicit comparison with the earlier lifted power criterion, allowing that test to optimize its dimension too. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Nectar
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k r H A G a b h j q : ℕ}


variable {s u : ℕ}

theorem margin (hs : 4 ≤ s) (large : A+32*s^3 = 128*s^4) :
    32*s^2*(4*A^2+2*(128*s^3)^2) ≤ A*(128*s^3)^2 := by
  zify at *
  have eq : A = (128:ℤ)*s^4-32*s^3 := by linarith
  rw [eq]
  have pos : 0 ≤ (s:ℤ)^8*(4*s-9) := mul_nonneg (by positivity) (by linarith)
  linarith only [pos]

theorem obstruction (hs : 4 ≤ s) (large : A+32*s^3 = 128*s^4)
    (gain : u+s = 32*s^2) (j : ℕ) :
    128*s^3*j+(j*(j+1)) < A+u*(j*(j+1)) := by
  zify at *
  let c : ℤ := 32*s^2-2*s
  let g : ℤ := 128*s^3
  have pc : 0 < c := by unfold c; nlinarith
  have disc : (c-g)^2 < 4*c*A := by
    rw [show (A:ℤ) = 128*s^4-32*s^3 by linarith]
    unfold c g
    have small : 0 ≤ (s:ℤ)^2*(32*s-1) := mul_nonneg (by positivity) (by linarith)
    have big : 0 < (s:ℤ)^4*(12*s-5) := mul_pos (by positivity) (by linarith)
    linarith only [small,big]
  have key : g*j < (A:ℤ)+c*(j*(j+1)) := by
    apply lt_of_mul_lt_mul_left _ pc.le
    linarith only [disc,sq_nonneg (2*c*j+c-g)]
  have extra : 0 ≤ ((s:ℤ)-1)*(j*(j+1)) :=
    mul_nonneg (by linarith) (by positivity)
  rw [show (u:ℤ) = 32*s^2-s by linarith]
  unfold c g at key
  linarith only [key,extra]

end OnlineReachabilityPreservers.Nectar
