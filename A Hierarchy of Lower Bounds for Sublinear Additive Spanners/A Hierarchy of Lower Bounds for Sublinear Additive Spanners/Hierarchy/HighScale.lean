import Hierarchy.Clusters
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
noncomputable section
variable {γ K w n : ℕ}

def den (γ i : ℕ) := (γ+1)*2^i-1

theorem denPositive (hg : 0 < γ) (i : ℕ) : 0 < den γ i := by
  have := Nat.le_mul_of_pos_right (γ+1) (show 0 < 2^i by positivity)
  unfold den;omega

theorem next_den (γ i : ℕ) : den γ (i+1) = 2*den γ i + 1 := by
  have := Nat.le_mul_of_pos_right (γ+1) (show 0 < 2^i by positivity)
  unfold den
  rw [pow_succ, ← mul_assoc];omega

def highH (γ K : ℕ) := (numerator K:ℝ)/den γ K
def growthRate (n γ K w : ℕ) := (n:ℝ)^((1:ℝ)/den γ K) * (w:ℝ)^highH γ K

theorem highH_lt (hg : 0 < γ) (hk : 1 ≤ K) :
    highH γ K < 3/(2*((γ:ℝ)+1)) := by
  have e : numerator K * (2*(γ+1)) < 3*den γ K := by
    have a := growth K hk
    have b := Nat.sub_add_cancel a
    have c := Nat.le_mul_of_pos_right (γ+1) (show 0 < 2^K by positivity)
    unfold numerator den
    have d := Nat.sub_add_cancel (show 1 ≤ (γ+1)*2^K by omega)
    have eq : 2^K = 2^(K-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hk]
    nlinarith only [hg, hk, congrArg (· * (2*(γ+1))) b, d, congrArg ((γ+1)*·) eq,
      Nat.zero_le (K*γ)]
  have hp : 0 < (den γ K:ℝ) := by exact_mod_cast denPositive hg K
  unfold highH
  rw [div_lt_div_iff₀ hp (by positivity)]
  exact_mod_cast e

theorem rate_ge (hn : 0 < n) (γ K : ℕ) (hw : 0 < w) : 1 ≤ growthRate n γ K w := by
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by exact_mod_cast hn) (by positivity))
    (Real.one_le_rpow (by exact_mod_cast hw) (by unfold highH;positivity))

theorem rate_pow (hg : 0 < γ) (n K w : ℕ) :
    growthRate n γ K w ^ den γ K = n*(w:ℝ)^numerator K := by
  have hp : 0 < (den γ K:ℝ) := by exact_mod_cast denPositive hg K
  unfold growthRate highH
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ)),
    div_mul_cancel₀ _ hp.ne',Real.rpow_one,← Real.rpow_mul_natCast (by positivity : 0 ≤ (w:ℝ)),
    div_mul_cancel₀ _ hp.ne',Real.rpow_natCast]

theorem rate_size (n γ K w : ℕ) : n*growthRate n γ K w =
    (n:ℝ)^((1:ℝ)+1/den γ K)*(w:ℝ)^highH γ K := by
  by_cases h : n=0
  · subst n; simp only [Nat.cast_zero,zero_mul,Real.zero_rpow (show 1+(1:ℝ)/den γ K ≠ 0 by positivity)]
  rw [Real.rpow_add (by positivity : 0 < (n:ℝ)),Real.rpow_one,mul_assoc];rfl

def target (n γ w : ℕ) (a : ℝ) (i : ℕ) := n*(w:ℝ)^(if i = 0 then 0 else numerator i)/a^den γ i
def weight (w i : ℕ) := if i=1 then 1 else w^i

theorem target_step (hn : 0 < n) {a : ℝ} (ha : 0 < a) (γ w i : ℕ) :
    target n γ w a (i+1) = (target n γ w a i)^2 * weight w (i+1)/(n*a) := by
  unfold target
  rw [next_den,pow_add a,pow_mul',pow_one]
  cases i with
  | zero =>
    norm_num [numerator,weight]
    field_simp
  | succ i =>
    simp only [Nat.succ_ne_zero,↓reduceIte]
    rw [num_step (by omega : 1 ≤ i+1),pow_add (w:ℝ),pow_mul' (w:ℝ)]
    simp only [weight,show i+1+1 ≠ 1 by omega,↓reduceIte,Nat.cast_pow]
    field_simp

end
end Hierarchy.Upper
