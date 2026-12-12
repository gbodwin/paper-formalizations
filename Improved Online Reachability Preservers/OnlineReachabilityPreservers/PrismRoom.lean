import OnlineReachabilityPreservers.PrismScale

/-! Fit one modulus simultaneously on both sides of the incidence graph. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Prism
variable {n p M h u v w d m : ℕ}

def Fits (n p M h u v : ℕ) : Prop :=
  (2*h)^h*(3*M)^(u+v+h) ≤ 8^(u+v+h)*n^(v+h)*p^(u+h)

private theorem side (hn : 0 < n) (hp : 0 < p) (pos : 0 < h)
    (lw : (8*p)*w ≤ 3*M) (ld : (8*n)*d ≤ 3*M)
    (size : m^h ≤ (2*h)^h*w^u*d^v) (test : Fits n p M h u v) : w*m ≤ n := by
  apply le_of_pow_le_pow_left₀ pos.ne' (Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (8*p)^(u+h)*(8*n)^v)
  calc
    _ ≤ (2*h)^h*w^u*d^v*w^h*((8*p)^(u+h)*(8*n)^v) := by
      rw [mul_pow w,mul_comm (w^h)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size)
    _ = (2*h)^h*(((8*p)*w)^(u+h)*((8*n)*d)^v) := by
      simp only [mul_pow,pow_add]
      ring
    _ ≤ (2*h)^h*((3*M)^(u+h)*(3*M)^v) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_left lw _) (Nat.pow_le_pow_left ld _))
    _ = (2*h)^h*(3*M)^(u+v+h) := by rw [← pow_add,show u+h+v = u+v+h by omega]
    _ ≤ 8^(u+v+h)*n^(v+h)*p^(u+h) := test
    _ = _ := by simp only [mul_pow,pow_add]; ring

def Test (n p M : ℕ) : Prop :=
  ∃ h, 0 < h ∧ Fits n p M h (h*h) (h+2) ∧ Fits n p M h (h*(h+1)) h

theorem room (hn : 0 < n) (hp : 0 < p) (denseV : 8*n ≤ M) (denseP : 8*p ≤ M)
    (test : Test n p M) :
    let w := frozenLowerWidth M p
    let d := frozenLowerWidth M n
    ∃ m, 0 < m ∧ w*m ≤ n ∧ d*m ≤ p ∧ Regular w d m ∧ Regular d w m := by
  intro w d
  obtain ⟨h,pos,first,second⟩ := test
  have cap {b : ℕ} (dense : 8*b ≤ M) : (8*b)*frozenLowerWidth M b ≤ 3*M := by
    unfold frozenLowerWidth
    have floor := Nat.div_mul_le_self (M-1) (4*b)
    calc
      _ = 2*(((M-1)/(4*b))*(4*b))+8*b := by ring
      _ ≤ 3*M := by omega
  obtain ⟨m,positive,one,two,size⟩ := scale
    (frozenLowerWidth_bounds hp denseP).1 (frozenLowerWidth_bounds hn denseV).1 pos
  have finish {u v : ℕ} (fits : Fits n p M h u v) (le : m^h ≤ (2*h)^h*w^u*d^v) :
      w*m ≤ n ∧ d*m ≤ p := by
    refine ⟨side hn hp pos (cap denseP) (cap denseV) le fits,?_⟩
    apply side hp hn pos (cap denseV) (cap denseP) (u := v) (v := u)
    · rwa [mul_right_comm]
    unfold Fits
    rw [add_comm v u,mul_right_comm _ (p^(u+h))]
    exact fits
  have both := size.elim (finish first) (finish second)
  exact ⟨m,positive,both.1,both.2,one,two⟩

end OnlineReachabilityPreservers.Prism
