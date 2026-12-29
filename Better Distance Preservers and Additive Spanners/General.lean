import Necessary

namespace Better.Balls
open Real
universe u
variable {a b ε n E : ℝ} {K : ℕ}

theorem formula_dominates (hn : 1 ≤ n) (he : 1 ≤ E) (upper : E ≤ n^(1/3:ℝ))
    (ha : 1 ≤ a) (hb : 0 < b) (den : 0 < 3*b-a+1) (dense : 2 ≤ a+2*b) :
    n^(3/7:ℝ)/E^(9/7:ℝ) ≤ formula a b n E := by
  have np : 0 < n := by linarith
  have ep : 0 < E := by linarith
  have up := (log_le_log_iff ep (by positivity)).mpr upper
  rw [log_rpow np] at up
  unfold formula
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_rpow np,log_rpow ep,log_rpow np,log_rpow ep]
  apply le_of_mul_le_mul_left _ den
  rw [mul_sub (3*b-a+1) (_ * _) (_ * _),mul_sub (3*b-a+1) (_ / _ * _) (_ / _ * _),
    show 6*b-2*a+2=2*(3*b-a+1) by ring]
  have u : (3*b-a+1)*((2*b+a-1)/(3*b-a+1)*log n) = (2*b+a-1)*log n := by field_simp
  have v : (3*b-a+1)*((2*b+a+4)/(2*(3*b-a+1))*log E) = (2*b+a+4)*log E/2 := by field_simp
  rw [u,v]
  have x : 0 ≤ b+2*a-2 := by linarith
  linarith only [mul_le_mul_of_nonneg_left up x,
    mul_le_mul_of_nonneg_right dense (log_nonneg he)]

/-- Section 3.4 in its entire positive-denominator domain. No separately
assumed exponent signs, dense condition or upper limit on a. -/
theorem single_positive (hε : 0 < ε) (den : 0 < 3*b-a+1) (pres : Single.{u} a b K) :
    ∃ C : ℝ, 0 < C ∧ Tradeoff.{u} ε C (formula a b) := by
  have strong := dense_necessary pres
  have hb : 0 < b := by linarith
  have hab := sparse_necessary pres hb.le
  rcases le_total a 1 with ha|ha
  · apply tradeoff _ hε (2*K)
    intro n E hn he upper
    have hr := formula_large hn he upper ha hb strong
    obtain ⟨hq,bal⟩ := width_good hn he hr
    have limit := width_limit hn he hr ha hb hab le_rfl
    refine ⟨hr,_,hq,bal,?_⟩
    intro B Q k _ br lq ek
    exact single_batch pres ha hab hr he hq limit br lq ek
  obtain ⟨C,hc,sp⟩ := combined_real.{u} hε
  refine ⟨C,hc,?_⟩
  intro V inst G E he upper
  obtain ⟨H,d,le,s,c,err⟩ := sp G E he upper
  let n := (Fintype.card V:ℝ)
  have hn : 1 ≤ n := by
    by_cases pos : 0 < Fintype.card V
    · unfold n;exact_mod_cast pos
    rw [Nat.eq_zero_of_not_pos pos,Nat.cast_zero,Real.zero_rpow (by norm_num)] at upper
    linarith
  have np : 0 < n := by linarith
  refine ⟨H,d,le,s,c,err.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left (formula_dominates hn he upper ha hb den strong)
    (show 0 ≤ C*n^ε by positivity)
  apply le_trans _ h
  change C * n ^ (3/7+ε) / E^(9/7:ℝ) ≤ _
  rw [rpow_add np]
  exact le_of_eq (by ring)
end Better.Balls
