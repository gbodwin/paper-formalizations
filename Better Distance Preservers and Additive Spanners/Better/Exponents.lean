import Better.Tradeoff

namespace Better.Balls
open Real
universe u
variable {n E r q a b ε : ℝ}

/-- The balanced single-term expression from Section 3.4. -/
noncomputable def formula (a b n E : ℝ) :=
  n^((2*b+a-1)/(3*b-a+1)) / E^((2*b+a+4)/(6*b-2*a+2))

noncomputable def width (n E r : ℝ) :=
  Real.exp (max 0 ((2*log n-3*log r-log E)/5))

theorem width_good (hn : 1 ≤ n) (he : 1 ≤ E) (hr : 1 ≤ r) :
    1 ≤ width n E r ∧ n^2 ≤ r^3*(width n E r)^5*E := by
  have np : 0 < n := by linarith
  have rp : 0 < r := by linarith
  have ep : 0 < E := by linarith
  unfold width
  refine ⟨one_le_exp_iff.mpr (le_max_left _ _),?_⟩
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) ep.ne',log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_exp]
  push_cast
  linarith [le_max_right 0 ((2*log n-3*log r-log E)/5)]

theorem width_limit (hn : 1 ≤ n) (he : 1 ≤ E) (hr : 1 ≤ r)
    (ha : a ≤ 1) (hb : 0 < b) (_hab : 1 ≤ a+b) (rate : formula a b n E ≤ r) :
    (2*b+a-1)*log (width n E r) ≤ (1-a)*log r + log E := by
  have np : 0 < n := by linarith
  have rp : 0 < r := by linarith
  have ep : 0 < E := by linarith
  unfold formula at rate
  have l := (log_le_log_iff (by positivity) rp).mpr rate
  rw [log_div (by positivity) (by positivity),log_rpow np,log_rpow ep] at l
  have den : 0 < 3*b-a+1 := by linarith
  have l' := mul_le_mul_of_nonneg_left l den.le
  have eq : (3*b-a+1)*((2*b+a-1)/(3*b-a+1)*log n -
      (2*b+a+4)/(6*b-2*a+2)*log E) =
      (2*b+a-1)*log n - (2*b+a+4)*log E/2 := by
    rw [show 6*b-2*a+2=2*(3*b-a+1) by ring]
    field_simp
  rw [eq] at l'
  unfold width
  rw [log_exp]
  rcases le_total 0 ((2*log n-3*log r-log E)/5) with pos|neg
  · rw [max_eq_right pos]
    linarith only [l']
  rw [max_eq_left neg,mul_zero]
  exact add_nonneg (mul_nonneg (by linarith) (log_nonneg hr)) (log_nonneg he)

theorem width_cube {m : ℕ} (hn : 1 ≤ n) (he : 1 ≤ E) (hr : 1 ≤ r)
    (h : 3*log (width n E r) ≤ log r + (m:ℝ)*log E)
    {B Q k : ℕ} (br : 8*r ≤ (B:ℝ)^3) (lq : (Q:ℝ) ≤ width n E r) (ek : E ≤ k) :
    Q^3 ≤ B^3*k^m := by
  have ep : 0 < E := by linarith
  have rp : 0 < r := by linarith
  have wp : 0 < width n E r := lt_of_lt_of_le zero_lt_one (width_good hn he hr).1
  have w : width n E r ^ 3 ≤ r*E^m := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul rp.ne' (by positivity),log_pow,log_pow]
    push_cast
    exact h
  have z := (pow_le_pow_left₀ (by positivity) lq 3).trans (w.trans
    (mul_le_mul (show r ≤ (B:ℝ)^3 by linarith) (pow_le_pow_left₀ ep.le ek m)
      (by positivity) (by positivity)))
  exact_mod_cast z

theorem base_large (hn : 1 ≤ n) (he : 1 ≤ E) (upper : E ≤ n^(1/3:ℝ))
    (c : ℝ) (hc : c ≤ 9/7) : 1 ≤ n^(3/7:ℝ) / E^c := by
  have np : 0 < n := by linarith
  have ep : 0 < E := by linarith
  have l := (log_le_log_iff ep (by positivity)).mpr upper
  rw [log_rpow np] at l
  rw [one_le_div (by positivity)]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow ep,log_rpow np]
  linarith [mul_le_mul_of_nonneg_right hc (log_nonneg he)]

theorem ce_real (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ Tradeoff.{u} ε C (fun n E => n^(3/7:ℝ) / E^(13/14:ℝ)) := by
  apply tradeoff _ hε 5
  intro n E hn he upper
  let r := n^(3/7:ℝ) / E^(13/14:ℝ)
  have hr : 1 ≤ r := base_large hn he upper _ (by norm_num)
  obtain ⟨hq,bal⟩ := width_good hn he hr
  refine ⟨hr,width n E r,hq,bal,?_⟩
  intro B Q k hb br lq ek
  have m := width_limit (a := 1/2) (b := 1) hn he hr (by norm_num) (by norm_num)
    (by norm_num) (by unfold formula r; norm_num)
  apply batch_ce hb
  exact width_cube (m := 2) hn he hr (by push_cast; linarith) br lq ek

theorem mixed_real (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ Tradeoff.{u} ε C
      (fun n E => n^(3/7:ℝ)/E^(9/7:ℝ) + n^(2/3:ℝ)/E^(17/6:ℝ)) := by
  apply tradeoff _ hε 72
  intro n E hn he upper
  let r := n^(3/7:ℝ)/E^(9/7:ℝ) + n^(2/3:ℝ)/E^(17/6:ℝ)
  have ep : 0 < E := by linarith
  have np : 0 < n := by linarith
  have hr : 1 ≤ r := (base_large hn he upper (9/7) le_rfl).trans
    (le_add_of_nonneg_right (by positivity))
  obtain ⟨hq,bal⟩ := width_good hn he hr
  refine ⟨hr,width n E r,hq,bal,?_⟩
  intro B Q k hb br lq ek
  have m := width_limit (a := 2/3) (b := 2/3) hn he hr (by norm_num) (by norm_num)
    (by norm_num) (by unfold formula r; norm_num; positivity)
  have t := width_limit (a := 1) (b := 1/3) hn he hr (by norm_num) (by norm_num)
    (by norm_num) (by unfold formula r; norm_num; positivity)
  apply batch_mixed hb (width_cube (m := 3) hn he hr (by push_cast; linarith) br lq ek)
  have wp : 0 < width n E r := by linarith
  have w : width n E r ^ 2 ≤ E^3 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_pow]
    push_cast
    linarith
  have z := (pow_le_pow_left₀ (by positivity) lq 2).trans (w.trans (pow_le_pow_left₀ ep.le ek 3))
  exact_mod_cast z
end Better.Balls
