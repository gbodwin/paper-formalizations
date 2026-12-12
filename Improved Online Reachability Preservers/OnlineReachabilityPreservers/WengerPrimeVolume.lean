import OnlineReachabilityPreservers.PathHeavyWengerFullThree

/-! The cubic bound has enough slack for a factor ten in the volume
comparison. The fractional error in both floors is at most 1/256. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.WengerPrime

open Finset

theorem half_mass {n p scale : ℕ} (hn : 0 < n) (hp : 0 < p)
    (volume : (n*p)^2 ≤ 10*scale^3) (charge : 64*(64*n+p) ≤ scale)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (SourceAudit.BeforeIn paths) 3) :
    (∑ i, (paths i).length) ≤ 4*scale := by
  let M := ∑ i, (paths i).length
  let S := M-M/64-(64*n+p)
  have cube : S^3 ≤ 6*(n*p)^2 :=
    half_three_latest_intersection_shifted_mass_cube_le hn hp paths simple half le_rfl 63
  by_contra! excess
  change 4*scale < M at excess
  have floor : 64*(M/64) ≤ M := Nat.mul_div_le _ _
  have gap : 251*scale < 64*S := by dsimp only [S]; omega
  have cap : (64*S)^3 ≤ (251*scale)^3 := calc
    _ = 64^3*S^3 := by ring
    _ ≤ 64^3*(6*(n*p)^2) := Nat.mul_le_mul_left _ cube
    _ ≤ 64^3*(6*(10*scale^3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ volume)
    _ = (64^3*6*10)*scale^3 := by ring
    _ ≤ 251^3*scale^3 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring
  exact (not_lt_of_ge cap) (pow_lt_pow_left₀ gap (Nat.zero_le _) (by decide : 3 ≠ 0))

theorem unsaturated {n p S T : ℕ}
    (positive : 0 < n*p) (vol : 4*S^3 ≤ 39*(n*p))
    (cap : 256^2*(n*p) ≤ 257^2*(T*S)) : (n*p)^2 ≤ 10*T^3 := by
  apply Nat.le_of_mul_le_mul_right (c := n*p) _ positive
  apply Nat.le_of_mul_le_mul_left (c := 4*256^6) _ (by decide)
  calc
    _ = 4*(256^2*(n*p))^3 := by ring
    _ ≤ 4*(257^2*(T*S))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
    _ = (257^6*T^3)*(4*S^3) := by ring
    _ ≤ (257^6*T^3)*(39*(n*p)) := Nat.mul_le_mul_left _ vol
    _ = (39*257^6)*(T^3*(n*p)) := by ring
    _ ≤ (40*256^6)*(T^3*(n*p)) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem saturation {n p T s : ℕ}
    (cube : 2*(n*p)^2 ≤ 19*s^3) (loss : 256*s ≤ 257*T) :
    (n*p)^2 ≤ 10*T^3 := by
  apply Nat.le_of_mul_le_mul_left (c := 2*256^3) _ (by decide)
  calc
    _ = 256^3*(2*(n*p)^2) := by ring
    _ ≤ 256^3*(19*s^3) := Nat.mul_le_mul_left _ cube
    _ = 19*(256*s)^3 := by ring
    _ ≤ 19*(257*T)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left loss _)
    _ = (19*257^3)*T^3 := by ring
    _ ≤ (20*256^3)*T^3 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

/-- The output mass itself, before padding, suffices for the cubic estimate.
Both axes cannot saturate together at the chosen scale. -/
theorem volume {n p q w d : ℕ} (positive : 0 < n*p)
    (lo : 12*(n*p) ≤ 5*q^6) (hi : 4*q^6 ≤ 39*(n*p))
    (nSquare : 2*n^2 ≤ 19*p*q^3) (pSquare : p^2 ≤ 76*n*q^3)
    (nw : w*q^2 ≤ n) (pd : d*q^2 ≤ p)
    (widthFit : 256*n ≤ 257*(w*q^2) ∨ w = q)
    (degreeFit : 256*p ≤ 257*(d*q^2) ∨ d = 2*q) :
    (n*p)^2 ≤ 10*(w*d*q^2)^3 := by
  rcases widthFit with hw | rfl <;> rcases degreeFit with hd | rfl
  · exact unsaturated (S := q^2) positive (by rw [← pow_mul]; exact hi) (by convert Nat.mul_le_mul hw hd using 1 <;> ring)
  · apply saturation (s := n*(2*q))
    · calc
        _ = 2*n^2*p^2 := by ring
        _ ≤ 2*n^2*(76*n*q^3) := Nat.mul_le_mul_left _ pSquare
        _ = _ := by ring
    · convert Nat.mul_le_mul_right (2*q) hw using 1 <;> ring
  · apply saturation (s := p*w)
    · calc
        _ = p^2*(2*n^2) := by ring
        _ ≤ p^2*(19*p*w^3) := Nat.mul_le_mul_left _ nSquare
        _ = _ := by ring
    · convert Nat.mul_le_mul_right w hd using 1 <;> ring
  · have bound : 2*w^6 ≤ n*p := by convert Nat.mul_le_mul nw pd using 1; ring
    omega

end OnlineReachabilityPreservers.WengerPrime
