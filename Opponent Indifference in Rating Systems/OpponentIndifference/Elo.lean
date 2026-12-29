import Mathlib.Analysis.SpecialFunctions.Exp
import OpponentIndifference.Paper
noncomputable section
open Set Filter Topology
namespace OpponentIndifference.System
variable {R : System} {P a b x y u m s : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

open Real

def logistic (t : ℝ) := exp t / (exp t + 1)

theorem logistic_mono : StrictMono logistic := by
  intro x y h
  unfold logistic
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [exp_lt_exp.mpr h]

theorem logistic_cap (rate c : ℝ) (l : 0 < rate) (hc : 0 < c) :
    (∀ d : ℝ, logistic (rate * clip c d) ≤ 96/100) ↔ exp (rate*c) ≤ 24 := by
  have e : logistic (rate*c) ≤ 96/100 ↔ exp (rate*c) ≤ 24 := by
    rw [logistic,div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [← e]
  exact ⟨fun h => by simpa only [clip_eq (abs_of_pos hc).le] using h c,
    fun h t => (logistic_mono.monotone (mul_le_mul_of_nonneg_left
      (show clip c t ≤ c from min_le_left ..) l.le)).trans h⟩

theorem logistic_diff (l x y : ℝ) :
    logistic (l*(x-y)) = exp (l*x) / (exp (l*x)+exp (l*y)) := by
  rw [logistic,mul_sub,exp_sub]
  field_simp

private theorem gap (A B z : ℝ) (ha : 0 < A) (hb : 0 < B) (hz : 0 < z) :
    |A/(A+z) - B/(B+z)| = |A-B| * (z/((A+z)*(B+z))) := by
  rw [show A/(A+z) - B/(B+z) = (A-B)*z/((A+z)*(B+z)) by field_simp; ring,
    abs_div,abs_mul,abs_of_pos hz,abs_of_pos (show 0 < (A+z)*(B+z) by positivity),mul_div_assoc]

theorem logistic_peak (l x u y : ℝ) :
    |logistic (l*(u-y)) - logistic (l*(x-y))| ≤
    |logistic (l*(u-(x+u)/2)) - logistic (l*(x-(x+u)/2))| := by
  simp only [logistic_diff, gap _ _ _ (exp_pos _) (exp_pos _) (exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : exp (l*u)*exp (l*x) = exp (l*((x+u)/2))^2 := by
    rw [sq,← exp_add,← exp_add]
    congr 1
    ring
  let M := exp (l*((x+u)/2))
  let z := exp (l*y)
  change exp (l*u)*exp (l*x) = M^2 at e
  have pos : 0 < M := exp_pos _
  change z*((exp (l*u)+M)*(exp (l*x)+M)) ≤ M*((exp (l*u)+z)*(exp (l*x)+z))
  linear_combination (z-M)*e + M * sq_nonneg (z-M)

theorem elo_midpoint (l : ℝ) (curve : ∀ a b, R.σ a b = logistic (l*(a-b)))
    (k : ∀ y, R.K x y = R.K x x) (u y : ℝ) :
    |R.gain x u y y| ≤ |R.gain x u ((x+u)/2) ((x+u)/2)| := by
  simp only [lemma1,d,curve,sub_sub_sub_cancel_right,abs_mul,k]
  exact mul_le_mul_of_nonneg_left (logistic_peak ..) (abs_nonneg _)

private theorem clip_logistic (l c : ℝ) (hl : 0 < l) (_hc : 0 < c) (t : ℝ) :
    logistic (l*clip c t) =
      min (logistic (l*c)) (max (logistic (l*(-c))) (logistic (l*t))) := by
  have mono : Monotone (fun z => logistic (l*z)) :=
    fun _ _ h => logistic_mono.monotone (mul_le_mul_of_nonneg_left h hl.le)
  exact (mono.map_min).trans (congrArg (min (logistic (l*c))) (mono.map_max))

private theorem clamp_bound (a b i j : ℝ) (h : i ≤ j) :
    |min j (max i a) - min j (max i b)| ≤ min (j-i) |a-b| := by
  rw [le_min_iff,abs_le,abs_le]
  have l := neg_le_abs (a-b)
  have r := le_abs_self (a-b)
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> constructor <;> linarith

theorem clipped_midpoint {l c : ℝ} (hl : 0 < l) (hc : 0 < c)
    (curve : ∀ a b, R.σ a b = logistic (l*clip c (a-b)))
    (k : ∀ y, R.K x y = R.K x x) (u y : ℝ) :
    |R.gain x u y y| ≤ |R.gain x u ((x+u)/2) ((x+u)/2)| := by
  simp only [lemma1,d,curve,sub_sub_sub_cancel_right,abs_mul,k]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [clip_logistic l c hl hc (u-y),clip_logistic l c hl hc (x-y)]
  have h := logistic_mono.monotone (mul_le_mul_of_nonneg_left (neg_le_self hc.le) hl.le)
  refine (clamp_bound _ _ _ _ h).trans ?_
  have t : x-(x+u)/2 = -(u-(x+u)/2) := by ring
  rcases le_total |u-(x+u)/2| c with a|a
  · rw [clip_eq a,clip_eq (show |x-(x+u)/2| ≤ c by rw [t,abs_neg];exact a)]
    exact (min_le_right ..).trans (logistic_peak ..)
  apply le_trans (min_le_left ..)
  rw [t,clip_neg hc]
  rcases le_abs.mp a with b|b
  · rw [show clip c (u-(x+u)/2) = c by
      rw [clip,min_eq_left (b.trans (le_max_right ..))]]
    exact le_abs_self _
  · rw [show clip c (u-(x+u)/2) = -c by
      rw [clip,max_eq_left (by linarith),min_eq_right (by linarith)],neg_neg,abs_sub_comm]
    exact le_abs_self _


/-- A fair logistic system in which a stake depending on both ratings
defeats the unrestricted midpoint claim. -/
theorem varying_stake :
    ∃ T : System, (∀ a b, T.σ a b = logistic (a-b)) ∧
      |T.gain 0 2 1 1| < |T.gain 0 2 0 0| := by
  have zero : logistic 0 = 1/2 := by norm_num [logistic]
  have pos : 0 < logistic 2 - 1/2 :=
    sub_pos.mpr (zero ▸ logistic_mono (show (0:ℝ) < 2 by norm_num))
  let k := fun a b : ℝ => if a = b then 2/(logistic 2 - 1/2) else 1
  have kp' : ∀ a b, 0 < k a b := by
    intro a b
    unfold k
    split
    · exact div_pos (by norm_num) pos
    exact one_pos
  have c : Continuous (fun p : ℝ × ℝ => logistic (p.1-p.2)-1/2) := by
    have q := Real.continuous_exp.comp (continuous_fst.sub continuous_snd :
      Continuous (fun p : ℝ × ℝ => p.1-p.2))
    exact (q.div (q.add continuous_const) (fun p =>
      (add_pos (exp_pos _) one_pos).ne')).sub continuous_const
  have r (a b : ℝ) : logistic (a-b)-1/2 ≤ 1/2 := by
    have e : logistic (a-b) ≤ 1 := by
      rw [logistic,div_le_iff₀ (by positivity)]
      linarith
    linarith
  have sym' (a b : ℝ) : logistic (a-b)-1/2 = -(logistic (b-a)-1/2) := by
    have t (x y : ℝ) : logistic (x-y) = exp x / (exp x + exp y) := by
      simpa using logistic_diff 1 x y
    rw [t,t,add_comm (exp b)]
    field_simp
    ring
  let T := make (fun a b => logistic (a-b)-1/2) k c
    (fun _ _ _ e => sub_le_sub (logistic_mono.monotone (sub_le_sub e le_rfl)) le_rfl)
    r sym' (fun a b => by simp [k,eq_comm]) kp'
  have sk (a b : ℝ) : T.σ a b = logistic (a-b) := sub_add_cancel _ _
  have kt (a b : ℝ) : T.K a b = k a b := make_K a b
  refine ⟨T,sk,?_⟩
  have e : T.gain 0 2 0 0 = 2 := by
    rw [lemma1,T.diag,sub_zero,d,sk,sub_zero,kt]
    simp only [k,ite_true,div_mul_cancel₀ _ pos.ne']
  rw [e,abs_of_pos (by norm_num : (0:ℝ) < 2),lemma1,kt,
    show k 0 1 = 1 by norm_num [k],one_mul,abs_lt,d,d]
  constructor <;> linarith [(T.prob 2 1).1,(T.prob 2 1).2,(T.prob 0 1).1,(T.prob 0 1).2]

end OpponentIndifference.System
