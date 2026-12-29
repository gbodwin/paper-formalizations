import Spanning.LevelRegular
import Mathlib.Algebra.Order.Ring.Pow

namespace Spanning.Levels
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {p : K} {d m j : ℕ}

theorem product_pow (hp : 0 ≤ p) (sp : p ≤ 1) (k : ℕ) :
    (1+p)^k * (1-p)^k ≤ 1 := by
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr sp)) (by nlinarith [sq_nonneg p])

theorem block_decay (hp : 0 ≤ p) (sp : p ≤ 1) (enough : 1 ≤ d*p)
    (le : d*j ≤ m) : (2:K)^j * (1-p)^m ≤ 1 := by
  have lo : (2:K) ≤ (1+p)^d := by
    have h := one_add_mul_le_pow (a := p) (by linarith) d
    linarith
  have h := pow_le_pow_of_le_one (sub_nonneg.mpr sp)
    (by linarith : 1-p ≤ 1) le
  apply (mul_le_mul (pow_le_pow_left₀ (by norm_num) lo j) h
    (pow_nonneg (sub_nonneg.mpr sp) _) (by positivity)).trans
  rw [← pow_mul]
  exact product_pow hp sp _

theorem block_growth (hp : 0 ≤ p) (sp : p ≤ 1) (small : 2*d*p ≤ 1)
    (le : m ≤ d*j) : (1+p)^m ≤ (2:K)^j := by
  have lo : (1:K) ≤ 2*(1-p)^d := by
    have h := one_add_mul_le_pow (a := -p) (by linarith) d
    rw [← sub_eq_add_neg] at h
    linarith
  have hi : (1+p)^d ≤ (2:K) := by
    have a := mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (1+p)^d)
    nlinarith [product_pow hp sp d]
  apply (pow_le_pow_right₀ (by linarith : 1 ≤ 1+p) le).trans
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) hi _

theorem growth_rate (pos : 0 < p) (sp : p ≤ 1) (rate : m*p ≤ j) :
    (1+p)^m ≤ (2:K)^(4*j) := by
  have hp := pos.le
  by_cases high : m ≤ 4*j
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+p ≤ 2) m).trans
      (pow_le_pow_right₀ (by norm_num) high)
  have jp : 0 < j := by
    by_contra! bad
    have e : j = 0 := by omega
    rw [e,Nat.cast_zero] at rate
    have mp : (0:K) < m := by exact_mod_cast (show 0 < m by omega)
    exact (not_lt_of_ge rate (mul_pos mp pos))
  let d := m/(2*j)
  have a : d*(2*j) ≤ m := Nat.div_mul_le_self ..
  have b : m ≤ d*(4*j) := by
    have c : m < (d+1)*(2*j) := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*j)).mp
      (Nat.lt_succ_self d)
    have z : 1 ≤ d := Nat.div_pos (by omega) (by omega)
    exact c.le.trans ((Nat.mul_le_mul_right (2*j) (by omega : d+1 ≤ 2*d)).trans_eq (by ring))
  apply block_growth hp sp _ b
  have u : (d:K)*(2*j) ≤ m := by exact_mod_cast a
  apply le_of_mul_le_mul_right _ (by exact_mod_cast jp : (0:K) < j)
  nlinarith [mul_le_mul_of_nonneg_right u hp]

end Spanning.Levels
