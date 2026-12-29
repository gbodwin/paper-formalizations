import ReachabilityPreservers.Extremal
namespace ReachabilityPreservers

/-- The page 17 hypothesis contradicts the page 22 length choice throughout
the intended regime, independently of asymptotic rounding of h and r. -/
theorem length_incompatible (h r l : ℕ) (scale : 4*r ≤ h)
    (ceil : h ≤ (l+1)*r) : ¬ 3*l*r < h := by
  rw [add_mul,one_mul] at ceil
  rw [mul_assoc]
  omega

set_option exponentiation.threshold 300 in
/-- An unbounded family well inside the feasible domain. The displayed
choice of length is zero, even with arbitrarily large slack in 4p ≤ ns.
The intended bound is in the regime where a dense graph suffices. -/
theorem zero_length (x : ℕ) (hx : 2 ≤ x) :
    let n := x^20
    let s := x^20
    let p := x^30
    let h := x^5
    let w := x^19
    let r := x^9
    2 ≤ n ∧ 1 ≤ s ∧ s ≤ n ∧ 1 ≤ p ∧ 4*p ≤ n*s ∧ x^10*p = n*s ∧
    n^4*s^6 ≤ p^9 ∧ h^2*p = n*s ∧ r^10*n^3 = (s*p)^3 ∧
    w^10*n^3*s^7 = p^13 ∧ 1 ≤ r ∧ h ≤ w ∧ 0 < h ∧
    x^4*h = r ∧ h < r ∧ (∀ l : ℕ, l*r < h → l = 0) ∧
    n^4*p*s ≤ p^5 := by
  have hp : 0 < x := by omega
  have z (i : ℕ) : 1 ≤ x^i := Nat.pow_pos hp
  have b : 4 ≤ x^10 := (show 4 ≤ 2^10 by decide).trans (Nat.pow_le_pow_left hx _)
  have t : x^5 < x^9 := Nat.pow_lt_pow_right hx (by decide)
  dsimp only
  refine ⟨hx.trans (Nat.le_self_pow (by decide) _),z _,le_rfl,z _,?_,by ring,?_,by ring,
    by ring,by ring,z _,Nat.pow_le_pow_right hp (by decide),z _,by ring,t,?_,?_⟩
  · exact (Nat.mul_le_mul_right _ b).trans (by apply le_of_eq; ring)
  · rw [← pow_mul,← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right hp (by decide)
  · intro l h
    by_contra! m
    have q : x^9 ≤ l*x^9 := by simpa using Nat.mul_le_mul_right (x^9) (show 1 ≤ l by omega)
    omega
  · rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right hp (by decide)

end ReachabilityPreservers
