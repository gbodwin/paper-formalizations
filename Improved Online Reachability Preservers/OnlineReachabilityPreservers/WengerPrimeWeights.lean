import Mathlib.NumberTheory.Chebyshev

/-! Chebyshev's factorial quotient as a weighted sum of prime powers.
The coefficients are all zero or one and capture the last five sixths. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.WengerPrime

open Finset Real Chebyshev
open ArithmeticFunction hiding log id

private theorem log_factorial_sum {n N : ℕ} (h : n ≤ N) :
    log (n.factorial : ℝ) = ∑ d ∈ Ioc 0 N, ((n/d : ℕ) : ℝ) * Λ d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have divs : (n+1).divisors = (Ioc 0 N).filter (· ∣ n+1) := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans h⟩, hd⟩
      · exact fun a => ⟨a.2, by omega⟩
    have inc := vonMangoldt_sum (n := n+1)
    rw [divs, sum_filter] at inc
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), ← inc, ih (by omega), ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [Nat.succ_div]
    split <;> push_cast <;> ring

private theorem weight {k : ℕ} :
    k/2+k/3+k/5 ≤ k+k/30 ∧ k+k/30 ≤ k/2+k/3+k/5+1 := by
  have residues : ∀ j : Fin 30, j.val/2+j.val/3+j.val/5 ≤ j.val ∧
      j.val ≤ j.val/2+j.val/3+j.val/5+1 := by decide
  obtain ⟨a,b⟩ := residues ⟨k%30, Nat.mod_lt _ (by decide)⟩
  dsimp only at a b
  have step (d m : ℕ) (prod : d*m = 30) (pos : 0 < d) :
      k/d = m*(k/30) + (k%30)/d := by
    rw [← Nat.mul_add_div pos, ← Nat.mul_assoc, prod, Nat.div_add_mod]
  rw [step 2 15 rfl (by decide), step 3 10 rfl (by decide), step 5 6 rfl (by decide)]
  have := Nat.div_add_mod k 30
  omega

/-- The logarithm of Chebyshev's factorial quotient at the multiple 30m. -/
noncomputable def logQuotient (m : ℕ) : ℝ :=
  log ((30*m).factorial : ℝ) + log (m.factorial : ℝ) -
    (log ((15*m).factorial : ℝ) + log ((10*m).factorial : ℝ) + log ((6*m).factorial : ℝ))

private noncomputable def coeff (k : ℕ) : ℝ :=
  (k : ℝ) + ((k/30 : ℕ) : ℝ) -
    (((k/2 : ℕ) : ℝ) + ((k/3 : ℕ) : ℝ) + ((k/5 : ℕ) : ℝ))

private theorem logQuotient_sum (m : ℕ) :
    logQuotient m = ∑ d ∈ Ioc 0 (30*m), coeff (30*m/d) * Λ d := by
  unfold logQuotient
  simp only [log_factorial_sum (N := 30*m) (n := 30*m) le_rfl,
    log_factorial_sum (N := 30*m) (n := m) (by omega),
    log_factorial_sum (N := 30*m) (n := 15*m) (by omega),
    log_factorial_sum (N := 30*m) (n := 10*m) (by omega),
    log_factorial_sum (N := 30*m) (n := 6*m) (by omega),
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  have quot (a b : ℕ) (eq : 30 = a*b) : 30*m/d/a = b*m/d := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm d, ← Nat.div_div_eq_div_mul,
      eq, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at eq)]
  rw [coeff, quot 30 1 rfl, quot 2 15 rfl, quot 3 10 rfl, quot 5 6 rfl, one_mul]
  ring

/-- Only the prime powers at most 5m can be missed, and none is counted twice. -/
theorem logQuotient_bounds (m : ℕ) :
    ψ (↑(30*m : ℕ)) ≤ logQuotient m + ψ (↑(5*m : ℕ)) ∧
    logQuotient m ≤ ψ (↑(30*m : ℕ)) := by
  have small : Ioc 0 (5*m) = (Ioc 0 (30*m)).filter (· ≤ 5*m) := by
    ext d
    simp only [mem_filter, mem_Ioc]
    omega
  simp only [psi, Nat.floor_natCast, small, sum_filter, logQuotient_sum, ← sum_add_distrib]
  constructor
  · refine sum_le_sum fun d hd => ?_
    obtain ⟨dp, db⟩ := mem_Ioc.mp hd
    by_cases le : d ≤ 5*m
    · have h0 : 0 ≤ coeff (30*m/d) := by
        apply sub_nonneg.mpr
        exact_mod_cast (weight (k := 30*m/d)).1
      simp only [ite_true, le]
      exact le_add_of_nonneg_left (mul_nonneg h0 vonMangoldt_nonneg)
    · have hk : 1 ≤ 30*m/d := (Nat.le_div_iff_mul_le dp).mpr (by omega)
      have hl : 30*m/d < 6 := (Nat.div_lt_iff_lt_mul dp).mpr (by omega)
      have one : coeff (30*m/d) = 1 := by
        have eq : 30*m/d + 30*m/d/30 = 30*m/d/2 + 30*m/d/3 + 30*m/d/5 + 1 := by omega
        unfold coeff
        rw [sub_eq_iff_eq_add, add_comm (1 : ℝ)]
        exact_mod_cast eq
      simp [le, one]
  · refine sum_le_sum fun d _ => ?_
    have h1 : coeff (30*m/d) ≤ 1 := by
      rw [coeff, sub_le_iff_le_add, add_comm (1 : ℝ)]
      exact_mod_cast (weight (k := 30*m/d)).2
    exact mul_le_of_le_one_left vonMangoldt_nonneg h1

end OnlineReachabilityPreservers.WengerPrime
