import Tail
namespace BH.Source
open Real Finset

/-- At p=1 the fourth bullet and even just one nonempty path imply
n ≤ B ℓ. The first bullet gives ℓ √(log n) ≤ A n. -/
theorem sparse_obstruction {n ℓ : ℕ} {A B : ℝ} (hn : 0 < n) (hb : 0 ≤ B)
    (large : exp ((A*B)^2) < n)
    (layers : (ℓ:ℝ) * √(log n) ≤ A*n)
    {V J : Type} [DecidableEq V] (I : Finset J) (paths : J → Finset V)
    (used : ∃ j ∈ I, (paths j).Nonempty)
    (load : ∀ v, ((I.filter (fun j => v ∈ paths j)).card:ℝ) ≤ B*ℓ/n) : False := by
  obtain ⟨j,hj,v,hv⟩ := used
  have h : 1 ≤ (I.filter (fun j => v ∈ paths j)).card :=
    card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,hv⟩⟩
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have low := (le_div_iff₀ pos).mp ((show (1:ℝ) ≤ _ by exact_mod_cast h).trans (load v))
  have high : A*B < √(log n) := Real.lt_sqrt_of_sq_lt ((Real.lt_log_iff_exp_lt pos).mpr large)
  have a := mul_le_mul_of_nonneg_right low (sqrt_nonneg (log n))
  have b := mul_le_mul_of_nonneg_left layers hb
  linarith only [a,b,mul_lt_mul_of_pos_right high pos]

/-- With p=n² and ℓ≥1, the upper half of Θ alone fails. -/
theorem dense_obstruction {n ℓ : ℕ} {A : ℝ} (hn : 0 < n) (hl : 1 ≤ ℓ)
    (large : exp (A^2) < n)
    (layers : (ℓ:ℝ) * √((n:ℝ)^2) * √(log n) ≤ A*n) : False := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have high : A < √(log n) := Real.lt_sqrt_of_sq_lt ((Real.lt_log_iff_exp_lt pos).mpr large)
  rw [Real.sqrt_sq pos.le] at layers
  have h : (1:ℝ) ≤ ℓ := by exact_mod_cast hl
  have aux := mul_le_mul_of_nonneg_right h (mul_nonneg pos.le (sqrt_nonneg (log n)))
  linarith only [aux,layers,mul_lt_mul_of_pos_right high pos]

end BH.Source
#print axioms BH.Source.sparse_obstruction
#print axioms BH.Source.dense_obstruction
