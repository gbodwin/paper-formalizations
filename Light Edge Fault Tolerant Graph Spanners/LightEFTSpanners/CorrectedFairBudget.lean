import LightEFTSpanners.CorrectedFairTape

/-! Every slot receives a fixed-width independent fair word. The global
bit budget includes unused tests and rejected words. Increasing the
confidence index by one pays for rejection without conditioning. -/
namespace LightEFTSpanners.Fair
open FiniteProbability CorrectedVoting

/-- On an empty tape the power can be far wider than the live registers.
Test the coefficient before evaluating the power. -/
def width (n f s d : ℕ) :=
  let c := d*f
  if c = 0 then 1 else (c*n^(s+1)).log2+1

theorem width_zero (n f s d : ℕ) (h : d*f = 0) :
    width n f s d = 1 := by simp [width,h]

theorem width_eq (n f s d : ℕ) :
    width n f s d = (d*f*n^(s+1)).log2+1 := by
  by_cases h : d*f = 0 <;> simp [width,h]

theorem width_large (n f s d : ℕ) :
    d*f*n^(s+1) < 2^width n f s d := by
  rw [width_eq]
  exact Nat.lt_log2_self

/-- This includes the initial values (i = 0) and every live product. -/
theorem width_intermediates (n f s d : ℕ) (hn : 0 < n) (hc : 0 < d*f)
    (i : ℕ) (hi : i ≤ s+1) :
    n^i < 2^width n f s d ∧ d*f*n^i < 2^width n f s d := by
  have hp := (Nat.mul_le_mul_left (d*f) (Nat.pow_le_pow_right hn hi)).trans_lt
    (width_large n f s d)
  exact ⟨(Nat.le_mul_of_pos_left _ hc).trans_lt hp,hp⟩

theorem width_bound (n f s d : ℕ) :
    width n f s d ≤ d + f + n*(s+1) + 1 := by
  rw [width_eq]
  by_cases hz : d*f*n^(s+1) = 0
  · simp [hz]
  · have h : d*f*n^(s+1) ≤ 2^(d+f+n*(s+1)) := by
      rw [pow_add (2:ℕ) (d+f),pow_add (2:ℕ) d f,pow_mul (2:ℕ) n]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=d)).le (Nat.lt_two_pow_self (n:=f)).le)
        (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)).le _)
    apply Nat.succ_le_succ
    by_contra! hlt
    have hm := (Nat.log2_lt hz).mpr (h.trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt))
    omega

theorem loss_power (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) (d : ℕ) :
    1-r^d ≤ d*(1-r) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr hu (n:=d))) (sub_nonneg.mpr hu)]

theorem rejection_bound (n f s d : ℕ) (hn : 2 ≤ n) (hf : 2 ≤ f) :
    1-rate f (width n f s d)^d ≤ ((n:ℝ)^(s+1))⁻¹ := by
  let b := width n f s d
  have hb : (d:ℝ) * f * n^(s+1) < (2:ℝ)^b := by
    exact_mod_cast width_large n f s d
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr := rate_bounds f b
  calc
    _ ≤ (d:ℝ)*(1-rate f b) := loss_power _ hr.1 hr.2 _
    _ ≤ (d:ℝ)*(f/(2^b:ℝ)) := mul_le_mul_of_nonneg_left (rate_loss f b hf) (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc,← one_div]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)

theorem combine (n s : ℕ) (hn : 2 ≤ n) :
    ((n:ℝ)^(s+1))⁻¹ + ((n:ℝ)^(s+1))⁻¹ ≤ ((n:ℝ)^s)⁻¹ := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [← one_div,← one_div (a:=(n:ℝ)^s),← add_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)^s by positivity)]

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

theorem transfer (n f s m : ℕ) (hn : 2 ≤ n) (hf : 2 ≤ f)
    (l : List (Sym2 V)) (P : Assignment V J m → Prop)
    (h : (executionLaw f hf m l).prob P ≤ ((n:ℝ)^(s+1))⁻¹) :
    let b := width n f s (cells V J m l.length)
    let dec := decode J f m b l
    (tapeLaw V J m b l.length).prob
      (fun x => dec.ok x ≠ true ∨ P (dec.value x)) ≤ ((n:ℝ)^s)⁻¹ := by
  let d := cells V J m l.length
  let b := width n f s d
  dsimp only
  rw [(tape_spec f m b hf l).failure P]
  apply le_trans _ (combine n s hn)
  refine add_le_add (rejection_bound n f s d hn hf) ?_
  exact (mul_le_of_le_one_left ((executionLaw f hf m l).prob_nonneg P)
    (pow_le_one₀ (rate_bounds f b).1 (rate_bounds f b).2)).trans h

end LightEFTSpanners.Fair
