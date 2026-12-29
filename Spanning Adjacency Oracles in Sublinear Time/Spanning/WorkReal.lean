import Spanning.ScanDelay

namespace Spanning.Scan
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {d l s δ : K}

/-- Compare the two possible scan costs with the smaller of the
average/minimum-degree ratio and the square root of average degree. -/
theorem dense_side (lp : 0 < l) (δp : 0 < δ) (scale : δ ≤ 2*l)
    (sp : 0 ≤ s) (root : s^2 = d) (large : d ≤ l^2) :
    d ≤ l*(2*min (d/δ) s) := by
  have nn : 0 ≤ d := root ▸ sq_nonneg s
  have low : s ≤ l := by nlinarith
  rcases le_total (d/δ) s with q|q
  · rw [min_eq_left q,← mul_assoc,← mul_div_assoc,le_div_iff₀ δp]
    exact (mul_le_mul_of_nonneg_left scale nn).trans_eq (by ring)
  · rw [min_eq_right q]
    nlinarith

theorem sparse_side (lp : 0 < l) (δp : 0 < δ) (scale : δ ≤ 2*l)
    (sp : 0 ≤ s) (root : s^2 = d) (small : l^2 ≤ d) :
    l ≤ 2*min (d/δ) s := by
  rcases le_total (d/δ) s with q|q
  · rw [min_eq_left q,← mul_div_assoc,le_div_iff₀ δp]
    exact (mul_le_mul_of_nonneg_left scale lp.le).trans (by nlinarith)
  · rw [min_eq_right q]
    nlinarith

end Spanning.Scan
