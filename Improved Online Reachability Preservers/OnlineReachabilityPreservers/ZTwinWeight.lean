import OnlineReachabilityPreservers.ZTwinRoot

/-! The weight has linear growth in each coordinate plus a term with
seventh-root growth. Only that second term pays for clipping. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.Twin
variable {n p q M L : ℕ} {s : ℝ}

def weight (n p : ℕ) := (n:ℝ)*root p + (p:ℝ)*root n

theorem swap (n p : ℕ) : weight n p = weight p n := add_comm _ _

theorem positive (hn : 0 < n) (hp : 0 < p) : 0 < weight n p := by
  unfold weight root
  positivity

theorem mono {v : ℕ} (hv : v ≤ n) (hq : q ≤ p) : weight v q ≤ weight n p := by
  unfold weight root
  gcongr

theorem clip (hp : 0 < p) (big : 8*p ≤ M) (hs : 0 ≤ s)
    (eq : s*weight n p = M) (bound : (L:ℝ)+(4*M/p:ℕ)*(q:ℝ) ≤ s*weight n q) :
    2*(L:ℝ) ≤ s*((n:ℝ)*root p) := by
  have floor := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (4*M/p))
  rw [Nat.succ_mul (4*M/p)] at floor
  have f : 31*M ≤ 8*p*(4*M/p) := by rw [mul_assoc,mul_comm p]; omega
  have g : 31*(M:ℝ) ≤ 8*p*(4*M/p:ℕ) := by exact_mod_cast f
  rw [← eq] at g
  have a := mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) q)
  have b := mul_le_mul_of_nonneg_left (upper p q) (show 0 ≤ s*n by positivity)
  have c : 0 ≤ s*p*q*root n := by unfold root; positivity
  unfold weight at a bound
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*p by positivity)
  linarith only [a,b,c,mul_le_mul_of_nonneg_left bound (show (0:ℝ) ≤ p by positivity)]

theorem deletion (hq : q < p) (big : 8*p ≤ M) (hs : 0 ≤ s)
    (eq : s*weight n p = M) (bound : (M:ℝ) ≤ s*weight n q + L) : 2 ≤ L := by
  have hp : 0 < p := by omega
  have a := mul_le_mul_of_nonneg_left (near p q) (show 0 ≤ s*n by positivity)
  have b := mul_le_mul_of_nonneg_left (show (q:ℝ)+1 ≤ p by exact_mod_cast hq)
    (show 0 ≤ s*p*root n by unfold root; positivity)
  have c := mul_le_mul_of_nonneg_left (show (q:ℝ)+1 ≤ p by exact_mod_cast hq)
    (show 0 ≤ s*n*root p by unfold root; positivity)
  have d := mul_le_mul_of_nonneg_left bound (show (0:ℝ) ≤ 7*p by positivity)
  have e := congrArg (fun z : ℝ => (7*p-1)*z) eq
  unfold weight at d e
  have key : (M:ℝ) ≤ 7*p*(L:ℝ) := by linarith only [a,b,c,d,e,show 0 ≤ s*p*root n by unfold root; positivity]
  have h : M ≤ 7*p*L := by exact_mod_cast key
  by_contra! small
  have := Nat.mul_le_mul_left (7*p) (show L ≤ 1 by omega)
  omega

end OnlineReachabilityPreservers.Twin
