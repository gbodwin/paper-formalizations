import DirectedFlowCutGap.MeasuredSearchSourceBudget

/-! A fixed logarithmic bound on the reached corridor sizes suffices
for a fixed source-length polynomial for the search-charged sampler. -/
namespace DirectedFlowCutGap.MeasuredLogSearch

open BinaryArithmetic (Bits)
open MeasuredSearchSourceBudget (base perTree draw_polynomial exponent)

open Polynomial in
noncomputable def treeCap (k : ℕ) : Polynomial ℕ := 2 * (X+1)^k

theorem log_bound (length k : ℕ) :
    2^(k*(length+1).log2+1) ≤ (treeCap k).eval length := by
  have bound : 2^(length+1).log2 ≤ length+1 := Nat.log2_self_le (by omega)
  simp only [treeCap,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,
    Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X]
  rw [pow_succ,Nat.mul_comm _ 2,Nat.mul_comm k,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)

theorem draw_log (source tape : Bits) (k : ℕ)
    (few : exponent source ≤ k*(source.length+1).log2+1) :
    (MeasuredSearchDraw.draw source tape).2 ≤ (base+treeCap k*perTree).eval source.length :=
  draw_polynomial source tape (treeCap k)
    ((Nat.pow_le_pow_right (by decide) few).trans (log_bound ..))

end DirectedFlowCutGap.MeasuredLogSearch
