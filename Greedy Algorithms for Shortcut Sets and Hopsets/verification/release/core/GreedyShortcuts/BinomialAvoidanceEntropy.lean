import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! The binomial covering inequality forces logarithmic population growth. -/
namespace GreedyShortcuts.LayerAvoidance

private theorem descFactorial_ratio {s t : ℕ} (hts : t ≤ s) (q : ℕ) :
    s ^ q * t.descFactorial q ≤ t ^ q * s.descFactorial q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hstep : s * (t-q) ≤ t * (s-q) := by
      rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,Nat.mul_comm s t]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hts) _
    rw [pow_succ,pow_succ,Nat.descFactorial_succ,Nat.descFactorial_succ]
    calc
      _ = (s^q * t.descFactorial q) * (s * (t-q)) := by ac_rfl
      _ ≤ (t^q * s.descFactorial q) * (t * (s-q)) := Nat.mul_le_mul ih hstep
      _ = _ := by ac_rfl

private theorem choose_ratio {s t : ℕ} (hts : t ≤ s) (q : ℕ) :
    s ^ q * t.choose q ≤ t ^ q * s.choose q := by
  have h := descFactorial_ratio hts q
  simp only [Nat.descFactorial_eq_factorial_mul_choose] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos q)
  simpa only [mul_assoc,mul_left_comm] using h

/-- If each of N sets omits at least b elements, and the sets together
cover all q-subsets of an s-element universe, then ln N is at least bq/s. -/
theorem log_lower_of_binomial_bound {s b q N : ℕ}
    (hb : b ≤ s) (hq : 0 < q) (hqs : q ≤ s)
    (hbin : s.choose q ≤ N * (s-b).choose q) :
    (b : ℝ) * q / s ≤ Real.log N := by
  let t := s-b
  have hspos : 0 < s := hq.trans_le hqs
  have hqt : q ≤ t := by
    by_contra h
    have hz := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)
    have hpos := Nat.choose_pos hqs
    change s.choose q ≤ N * t.choose q at hbin
    rw [hz,Nat.mul_zero] at hbin
    omega
  have hn : 0 < N := by
    by_contra h
    have he : N=0 := by omega
    rw [he,Nat.zero_mul] at hbin
    have hpos := Nat.choose_pos hqs
    omega
  have hp := (choose_ratio (Nat.sub_le s b) q).trans (Nat.mul_le_mul_left (t^q) hbin)
  have hpow : s^q ≤ N * t^q := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hqt)
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hp
  have hs : (0 : ℝ) < s := by exact_mod_cast hspos
  have ht : (0 : ℝ) < t := by exact_mod_cast (hq.trans_le hqt)
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have hpow' : (s : ℝ)^q ≤ (N : ℝ)*(t : ℝ)^q := by exact_mod_cast hpow
  have hlog := Real.log_le_log (pow_pos hs q) hpow'
  rw [Real.log_mul hn'.ne' (pow_ne_zero q ht.ne'),Real.log_pow,Real.log_pow] at hlog
  have hgap := Real.log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div ht.ne' hs.ne'] at hgap
  have hsum : (t : ℝ)+(b : ℝ)=s := by exact_mod_cast Nat.sub_add_cancel hb
  have hlinear : (t : ℝ) / s - 1 = -((b : ℝ) / s) := by
    field_simp [hs.ne']
    linarith
  rw [hlinear] at hgap
  calc
    _ = (q : ℝ) * ((b : ℝ) / s) := by ring
    _ ≤ (q : ℝ) * (Real.log s - Real.log t) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ _ := by rw [mul_sub]; linarith

end GreedyShortcuts.LayerAvoidance
