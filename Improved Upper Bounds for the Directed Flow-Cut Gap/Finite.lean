import Repair
namespace Directed.Difference
open Fair Adaptive Online Maker Ties Finset
variable {X : Type}

theorem geometric (c : Code X) (b : ℕ) :
    c.tail b ≤ (2:ℝ)^c.depth * (3/4:ℝ)^b := by
  induction b generalizing c with
  | zero =>
    cases c with
    | emit => simp [Code.tail,Code.fair,Code.pending,Code.read,Code.depth]
    | fork => simp only [Code.tail,Code.fair,Code.pending,Code.read,pow_zero,mul_one]
              exact one_le_pow₀ (by norm_num)
  | succ b ih =>
    cases c with
    | emit =>
      have t : (Code.emit (X:=X) ‹X›).tail (b+1) = 0 := by
        simp [Code.tail,Code.stable,Code.pending,Code.const]
      rw [t]; positivity
    | fork q l r =>
      let c := Code.fork q l r
      have p : (2:ℝ)^l.depth ≤ 2^max l.depth r.depth :=
        pow_le_pow_right₀ (by norm_num) (le_max_left ..)
      have s : (2:ℝ)^r.depth ≤ 2^max l.depth r.depth :=
        pow_le_pow_right₀ (by norm_num) (le_max_right ..)
      have j : (2:ℝ)^(c.step false).depth + 2^(c.step true).depth ≤ 3*2^max l.depth r.depth := by
        simp only [c,Code.step,Bool.false_eq_true,↓reduceIte]
        split <;> simp only [Code.depth,pow_succ] <;> linarith
      change ((c.step false).tail b + (c.step true).tail b)/2 ≤ _
      rw [Code.depth,pow_succ,pow_succ]
      linarith only [ih (c.step false),ih (c.step true),
        mul_le_mul_of_nonneg_right j (by positivity : (0:ℝ) ≤ (3/4:ℝ)^b)]

def limitBits (n d k : ℕ) := 3*(d+(n.log2+1)*k)
theorem timeout {n d : ℕ} (hn : 0 < n) {c : Code X} (hd : c.depth ≤ d) (k : ℕ) :
    c.tail (limitBits n d k) ≤ 1/(n:ℝ)^k := by
  apply (geometric c _).trans
  have a : (n:ℝ) ≤ 2^(n.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=n)).le
  have g : (2:ℝ)^c.depth ≤ 2^d := pow_le_pow_right₀ (by norm_num) hd
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_right_comm,limitBits,pow_mul]
  have j := mul_le_mul g (pow_le_pow_left₀ (by positivity) a k) (by positivity) (by positivity)
  rw [← pow_mul,← pow_add] at j
  apply (mul_le_mul_of_nonneg_right j (by positivity)).trans
  rw [← mul_pow]
  exact pow_le_one₀ (by norm_num) (by norm_num)
end Directed.Difference
