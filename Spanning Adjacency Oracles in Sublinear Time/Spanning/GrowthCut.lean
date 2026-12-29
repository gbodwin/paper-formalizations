import Spanning.GrowthTime

namespace Spanning.Stage
open Multi Color Scan GeneralRead Scales
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {d s δ r b : K}

def realCut (I : Input n) (hn : 2 ≤ n) (b : K) : K := max b (minDegree I.graph hn:K)

theorem rounded_cut (I : Input n) (hn : 2 ≤ n) (m : Mode)
    (bp : 1 ≤ b) (be : b^degreePower m = n) :
    0 < realCut I hn b ∧ realCut I hn b ≤ cutoff I hn m := by
  refine ⟨(zero_lt_one.trans_le bp).trans_le (le_max_left ..),max_le ?_ ?_⟩
  · apply le_trans _ (Nat.cast_le.mpr (show base m n ≤ cutoff I hn m from le_max_left ..))
    by_contra! h
    have a := pow_lt_pow_left₀ h (Nat.cast_nonneg _) (show degreePower m ≠ 0 by
      cases m <;> decide)
    rw [be] at a
    exact (not_lt_of_ge (show (n:K) ≤ (base m n:K)^degreePower m by
      exact_mod_cast (base_spec m hn).2.2)) a
  · exact Nat.cast_le.mpr (le_max_right ..)

theorem actual_time (I : Input n) (hn : 2 ≤ n) (m : Mode)
    (dp : 0 ≤ d) (sp : 0 ≤ s) (rp : 1 ≤ r) (δp : 0 < δ) (δb : δ ≤ cutoff I hn m) :
    runtime n d (cutoff I hn m) s (2*r) ≤
      (n*min (d/δ) s+n*r)*(2*multiplier (Nat.clog 2 n):ℕ) := by
  apply (time_tradeoff hn dp sp (δp.trans_le δb) rp).trans
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (min_le_min (div_le_div_of_nonneg_left dp δp δb) le_rfl)
      (Nat.cast_nonneg _)) le_rfl) (Nat.cast_nonneg _)

end Spanning.Stage
