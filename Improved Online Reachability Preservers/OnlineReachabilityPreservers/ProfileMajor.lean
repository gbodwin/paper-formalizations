import OnlineReachabilityPreservers.ProfileMinor

/-! The same linear expression bounds every competitor from above
by applying the lower estimate on the complementary budgets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Profile
open Finset
variable {n p N P t i j k M A : ℕ} {half : Bool}

private theorem dual {T U : ℕ} (am : A ≤ M) (hi : i ≤ t) (hj : j ≤ t)
    (joint : T+U ≤ M)
    (lower : (t-i)*A + (t-j)*(M-A) ≤ t*U+2*M) :
    t*T ≤ i*A + j*(M-A) + 2*M := by
  have cap := Nat.mul_le_mul_left t joint
  rw [mul_add] at cap
  have eq : (t-i)*A + (t-j)*(M-A)+(i*A + j*(M-A)) = t*M := calc
    _ = (t-i+i)*A + (t-j+j)*(M-A) := by ring
    _ = _ := by rw [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj,← mul_add,Nat.add_sub_of_le am]
  omega

private theorem complement {x y : ℕ} (frac : t*x ≤ i*y) :
    (t-i)*y ≤ t*(y-x) := by
  rw [Nat.sub_mul,Nat.mul_sub]
  omega

theorem Parts.major {paths : Fin P → List (Fin N)} (s : Parts paths t M)
    (ss : ∀ a, (paths a).Nodup) (ok : localOrderAdmissible half k paths)
    (top : Bound half k N P M) (hi : i < t) (hj : j < t)
    (nx : n ≤ N) (px : p ≤ P) (nf : t*n ≤ i*N) (pf : t*p ≤ j*P)
    (other : Fin p → List (Fin n)) (nd : ∀ a, (other a).Nodup)
    (legal : localOrderAdmissible half k other) :
    t*(∑ a, (other a).length) ≤ i*s.R.card+j*(M-s.R.card)+2*M := by
  have whole : Bound half k (n+(N-n)) (p+(P-p)) M := by
    rwa [Nat.add_sub_of_le nx,Nat.add_sub_of_le px]
  obtain ⟨out,ns,valid,lower⟩ := s.minor ss ok
    (show 1 ≤ t-i by omega) (show 1 ≤ t-j by omega) (Nat.sub_le ..) (Nat.sub_le ..)
    (complement nf) (complement pf)
  have := s.total
  exact dual (by omega) hi.le hj.le (complementary whole other out nd ns legal valid) lower

end OnlineReachabilityPreservers.Profile
