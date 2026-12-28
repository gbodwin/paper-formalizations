import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Independent delays and congestion in a phase

For each process, an arbitrary set of delays makes it transmit on a given
port in a given phase. Counting in the full finite product of delay words
allows several relevant logical sends of one process. The expected load is
bounded by the total number of relevant sends divided by the delay range.
-/

namespace RestorableShortestPaths.Schedule

open scoped BigOperators

variable {m q : Nat}

abbrev Delays (m q : Nat) := Fin m → Fin q

def hit (A : Fin m → Finset (Fin q)) (a : Delays m q) : Finset (Fin m) :=
  Finset.univ.filter fun i => a i ∈ A i

def excess (A : Fin m → Finset (Fin q)) (k : Nat) : Finset (Delays m q) :=
  Finset.univ.filter fun a => k ≤ (hit A a).card

private theorem moment (A : Fin m → Finset (Fin q)) :
    ∑ a : Delays m q, (2 : ℝ) ^ (hit A a).card =
      ∏ i, ((q : ℝ) + (A i).card) := by
  classical
  let w (i : Fin m) (x : Fin q) : ℝ := 1 + if x ∈ A i then 1 else 0
  have ha (a : Delays m q) : (2 : ℝ) ^ (hit A a).card = ∏ i, w i (a i) := by
    have hw (i : Fin m) : w i (a i) = if a i ∈ A i then 2 else 1 := by
      by_cases h : a i ∈ A i <;> norm_num [w,h]
    simp only [hw, ← Finset.prod_filter, Finset.prod_const,hit]
  have hi (i : Fin m) : ∑ x, w i x = (q : ℝ) + (A i).card := by
    simp [w,Finset.sum_add_distrib]
  simp only [ha,← Fintype.prod_sum,hi]

/-- Finite counting tail. Mean at most k yields probability at most
2^(-k) of a physical port needing 3k slots in one phase. -/
theorem independent_delay_tail (A : Fin m → Finset (Fin q)) (hq : 0 < q)
    (k : Nat) (h : (∑ i, (A i).card) ≤ q*k) :
    (excess A (3*k)).card * 2^k ≤ q^m := by
  classical
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hav : ∑ i, ((A i).card : ℝ) / q ≤ (k : ℝ) := by
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    rw [div_le_iff₀ hq']
    exact_mod_cast (Nat.mul_comm q k ▸ h)
  have he : Real.exp 1 ≤ 4 := by
    have hh := Real.exp_le_two_add_div_two_sub (x := 1) (by norm_num) (by norm_num)
    norm_num at hh ⊢
    linarith
  have hb : Real.exp (k : ℝ) ≤ (2 : ℝ)^(2*k) := by
    rw [← mul_one (k : ℝ),Real.exp_nat_mul,pow_mul]
    apply pow_le_pow_left₀ (Real.exp_nonneg _) _ k
    norm_num
    exact he
  have hp : ∏ i, ((q : ℝ) + (A i).card) ≤ (q : ℝ)^m * (2 : ℝ)^(2*k) := by
    have hf (i : Fin m) : (q : ℝ) + (A i).card = (q : ℝ) * (1 + (A i).card/(q : ℝ)) := by
      field_simp
    simp only [hf,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)).trans
      ((Real.exp_le_exp.mpr hav).trans hb)
  have ht : ((excess A (3*k)).card : ℝ) * (2 : ℝ)^(3*k) ≤ (q : ℝ)^m * (2 : ℝ)^(2*k) := by
    apply le_trans _ hp
    rw [← moment]
    calc
      _ = ∑ _a ∈ excess A (3*k), (2 : ℝ)^(3*k) := by simp
      _ ≤ ∑ a ∈ excess A (3*k), (2 : ℝ)^(hit A a).card :=
        Finset.sum_le_sum fun a ha => pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp ha).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
  rw [show 3*k = k+2*k by omega,pow_add,← mul_assoc] at ht
  rw [show 3*k = k+2*k by omega]
  exact_mod_cast (le_of_mul_le_mul_right (a := (2 : ℝ)^(2*k)) ht (by positivity))

end RestorableShortestPaths.Schedule
