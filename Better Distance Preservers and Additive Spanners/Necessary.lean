import Rectangle
namespace Better.Balls
open Real
universe u
variable {a b : ℝ} {K : ℕ}

theorem power_witness (A B : ℝ) {s t : ℝ} (h : s < t) :
    ∃ n : ℕ, A < (n:ℝ) ∧ ∀ x : ℝ, n ≤ x → 0 < x ∧ B*x^s < x^t := by
  have d : 0 < t-s := by linarith
  obtain ⟨n,k⟩ := exists_nat_gt (max A ((max 0 B)^((t-s)⁻¹)))
  obtain ⟨lo,hi⟩ := max_lt_iff.mp k
  refine ⟨n,lo,?_⟩
  intro x nx
  have pos := hi.trans_le nx
  have xp : 0 < x := (rpow_nonneg (le_max_left _ _) _).trans_lt pos
  have r := rpow_lt_rpow (rpow_nonneg (le_max_left _ _) _) pos d
  rw [← rpow_mul (le_max_left _ _),inv_mul_cancel₀ d.ne',rpow_one,rpow_sub xp] at r
  exact ⟨xp,(lt_div_iff₀ (by positivity)).mp ((le_max_right _ _).trans_lt r)⟩

/-- Complete bipartite demands force the dense scaling restriction. -/
theorem dense_necessary (pres : Single.{u} a b K) : 2 ≤ a+2*b := by
  by_contra! bad
  obtain ⟨n,big,all⟩ := power_witness (4*K) (2*K*(2:ℝ)^a) bad
  obtain ⟨pos,small⟩ := all n le_rfl
  have r := single_rectangle pres n n
  rw [← two_mul,mul_rpow (by norm_num : (0:ℝ) ≤ 2) pos.le,mul_rpow pos.le pos.le] at r
  rw [rpow_add pos, two_mul b,rpow_add pos,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num] at small
  norm_num [← Real.rpow_natCast_mul] at small
  nlinarith only [small,r,mul_lt_mul_of_pos_right big pos]

/-- Fixed width and unbounded height force a second scaling restriction. -/
theorem sparse_necessary (pres : Single.{u} a b K) (hb : 0 ≤ b) : 1 ≤ a+b := by
  by_contra! bad
  let q := 2*K+2
  obtain ⟨n,big,all⟩ := power_witness q (K*(q:ℝ)^b) bad
  obtain ⟨pos,small⟩ := all ((q:ℝ)+n) (by simp)
  rw [rpow_one,rpow_add pos] at small
  have r := single_rectangle pres q n
  have up := Real.rpow_le_rpow (by positivity) (show (q:ℝ)*n ≤ (q:ℝ)*(q+n) by nlinarith) hb
  rw [mul_rpow (by positivity) pos.le] at up
  have z := mul_le_mul_of_nonneg_left up (show 0 ≤ (K:ℝ)*((q:ℝ)+n)^a by positivity)
  have qeq : (q:ℝ) = 2*K+2 := by simp [q]
  nlinarith only [small,r,z,mul_lt_mul_of_pos_left big (show 0 < (K:ℝ)+1 by positivity),
    congrArg (fun x : ℝ => x*n) qeq]
end Better.Balls
