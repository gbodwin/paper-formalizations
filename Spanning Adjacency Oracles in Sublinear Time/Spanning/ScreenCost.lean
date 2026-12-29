import Spanning.ScreenRun

namespace Spanning.Screen
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {n w h : ℕ} {D δ r s u : K}

def combined (n w : ℕ) := rate n+1025*w

theorem first_cost (n w : ℕ) (up : 0 ≤ u) (rp : 0 < r) (e : (h:K) ≤ n*r*(rate n:K)) :
    (h:K) ≤ (n*u+n*r)*(combined n w:K) := by
  unfold combined
  push_cast
  have p : 0 ≤ (n:K)*u := mul_nonneg (Nat.cast_nonneg _) up
  have a : 0 ≤ (n:K)*r := mul_nonneg (Nat.cast_nonneg _) rp.le
  exact e.trans (mul_le_mul (le_add_of_nonneg_left p)
    (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _) (add_nonneg p a))

theorem both_cost {h' : ℕ} (rp : 0 < r) (e : (h:K) ≤ n*r*(rate n:K))
    (g : (h':K) ≤ (n*u+n*1)*(w:K)) (a : 1 ≤ 1024*u) :
    ((h+h':ℕ):K) ≤ (n*u+n*r)*(combined n w:K) := by
  have up : 0 ≤ u := by linarith
  have p := mul_nonneg (Nat.cast_nonneg n) up
  have b := mul_nonneg (Nat.cast_nonneg n) rp.le
  have c := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n)
  unfold combined
  push_cast
  linarith only [e,g,mul_nonneg p (Nat.cast_nonneg (α := K) (rate n)),
    mul_nonneg b (Nat.cast_nonneg (α := K) w),
    mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α := K) w)]

theorem monotone_size (n f : ℕ) (rp : 0 < r) (ru : r ≤ 1) (dp : 0 < δ) :
    (f:K)*((n:K)^2/δ^2+(n:K)^2/(1*δ)+n) ≤
    (f:K)*((n:K)^2/δ^2+(n:K)^2/(r*δ)+n) := by
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos rp dp)
      (mul_le_mul_of_nonneg_right ru dp.le))) le_rfl) (Nat.cast_nonneg _)

theorem input_size (n f : ℕ) (rp : 0 < r) (dp : 0 < δ) (fp : 1 ≤ f) :
    (n:K)^2/(r*δ) ≤ (f:K)*((n:K)^2/δ^2+(n:K)^2/(r*δ)+n) := by
  have p : (1:K) ≤ f := by exact_mod_cast fp
  have a := div_nonneg (sq_nonneg (n:K)) (sq_nonneg δ)
  have c := div_nonneg (sq_nonneg (n:K)) (mul_pos rp dp).le
  have e := le_mul_of_one_le_left (add_nonneg (add_nonneg a c) (Nat.cast_nonneg n)) p
  exact (le_add_of_nonneg_left a).trans ((le_add_of_nonneg_right (Nat.cast_nonneg n)).trans e)

theorem three_size (n f : ℕ) (rp : 0 < r) (ru : r ≤ 1) (dp : 0 < δ) (fp : 1 ≤ f) :
    (n:K)^2 ≤ (f:K)*((n:K)^2/δ+(n:K)^2/r) := by
  have p : (1:K) ≤ f := by exact_mod_cast fp
  have a := div_nonneg (sq_nonneg (n:K)) dp.le
  have c := div_nonneg (sq_nonneg (n:K)) rp.le
  have e := le_mul_of_one_le_left (add_nonneg a c) p
  exact ((le_div_iff₀ rp).mpr (mul_le_of_le_one_right (sq_nonneg (n:K)) ru)).trans
    ((le_add_of_nonneg_left a).trans e)

end Spanning.Screen
