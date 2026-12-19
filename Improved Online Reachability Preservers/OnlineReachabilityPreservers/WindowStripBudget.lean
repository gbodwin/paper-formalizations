import OnlineReachabilityPreservers.WindowStripCensus

/-! The supports and terminal paths carry at most a 1/(2r) share of
the main mass for positive r. The mean length controls the number of slots. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip

theorem budget {N W t d r G A H M P : ℕ} (len : W = N+1)
    (big : 16 ≤ d) (ratio : 16*r ≤ d) (fit : d ≤ W)
    (tail : 15*W ≤ 16*t) (small : t ≤ W) (positive : 0 < G)
    (arms : A*(d*d) = 2*N*G) (ports : H*d = 2*t*G)
    (mass : M = G*W + (A*(2*d)+H*2)) (count : P = G+A+H) :
    2*r*(A*(2*d)+H*2) ≤ G*W ∧ d/4 ≤ M/P ∧ M/P ≤ d := by
  have pd : 0 < d := by omega
  have pp : 0 < P := by omega
  let U := A*(2*d)+H*2
  have u : U*d ≤ 8*(G*W) := by
    calc
      _ = 2*(A*(d*d))+2*(H*d) := by unfold U; ring
      _ = 4*(N+t)*G := by rw [arms,ports]; ring
      _ ≤ 4*(W+W)*G := by gcongr;omega
      _ = _ := by ring
  have low : 2*r*U ≤ G*W := by
    have e := (Nat.mul_le_mul_left U ratio).trans u
    rw [show U*(16*r) = 8*(2*r*U) by ring] at e
    omega
  have cheap : 2*U ≤ G*W := by
    have e := (Nat.mul_le_mul_left U big).trans u
    omega
  have ad : A*d ≤ G*W := by
    apply Nat.le_of_mul_le_mul_right _ pd
    rw [mul_assoc,arms]
    calc
      _ ≤ d*W*G := by gcongr <;> omega
      _ = _ := by ring
  have top : P*d ≤ 4*(G*W) := by
    rw [count,add_mul,add_mul,ports]
    calc
      _ ≤ G*W+G*W+2*W*G := by gcongr
      _ = _ := by ring
  have bot : 15*(G*W) ≤ 8*(P*d) := by
    calc
      _ = 15*W*G := by ring
      _ ≤ 16*t*G := Nat.mul_le_mul_right G tail
      _ = 8*(H*d) := by rw [ports];ring
      _ ≤ _ := by gcongr;omega
  change M = G*W+U at mass
  refine ⟨low,(Nat.le_div_iff_mul_le pp).mpr ?_,Nat.div_le_of_le_mul ?_⟩
  · have h := Nat.mul_le_mul_left P (Nat.div_mul_le_self d 4)
    rw [← mul_assoc,mul_comm P] at h
    omega
  omega

theorem slots {W d L : ℕ} (big : 16 ≤ d) (bound : d/4 ≤ L) :
    1+W/L ≤ 8*(1+W/d) := by
  have pos : 0 < d := by omega
  have h := Nat.mul_le_mul_left (W/L) (show d ≤ 8*L by omega)
  rw [show W/L*(8*L) = 8*(W/L*L) by ring] at h
  have lt : W < (W/d+1)*d := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have e : W/L < 8*(W/d+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    rw [mul_assoc]
    exact lt_of_le_of_lt (h.trans (Nat.mul_le_mul_left 8 (Nat.div_mul_le_self W L)))
      (Nat.mul_lt_mul_of_pos_left lt (by decide))
  omega

end OnlineReachabilityPreservers.WindowStrip
