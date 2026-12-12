import DirectedFlowCutGap.TotalDiscountList

/-! Choose a single computed list by its exact worst marginal ratio.
For zero weights the input guarantees themselves force zero frequency.
The program therefore compares rational scores without an infinity value. -/
namespace DirectedFlowCutGap.MinimumListLoss

open scoped NNRat
open ShortListPrices (freq)
variable {E : Type} [DecidableEq E] [Fintype E]

def rate (L : List (Finset E)) (e : E) : ℚ≥0 :=
  (L.countP (fun X => decide (e ∈ X)) : ℚ≥0) / L.length

def score (w : E → ℚ≥0) (L : List (Finset E)) :=
  Finset.univ.sup fun e => rate L e / w e

def better (w : E → ℚ≥0) (L R : List (Finset E)) :=
  if score w L ≤ score w R then L else R

omit [Fintype E] in
theorem rate_eq (L : List (Finset E)) (e : E) : (rate L e : ℝ) = freq L e := by
  simp [rate,freq]

theorem score_le {w : E → ℚ≥0} {L : List (Finset E)} {a : ℝ}
    (nonneg : 0 ≤ a) (law : ∀ e, freq L e ≤ a*(w e : ℝ)) :
    (score w L : ℝ) ≤ a := by
  classical
  by_cases empty : IsEmpty E
  · simpa [score] using nonneg
  · have any : Nonempty E := not_isEmpty_iff.mp empty
    obtain ⟨e,_,top⟩ := Finset.exists_mem_eq_sup Finset.univ
      (Finset.univ_nonempty) (fun i => rate L i / w i)
    rw [score,top,NNRat.cast_div,rate_eq]
    by_cases pos : 0 < w e
    · exact (div_le_iff₀ (NNRat.cast_pos.mpr pos)).mpr (law e)
    · rw [le_antisymm (not_lt.mp pos) zero_le,NNRat.cast_zero,div_zero]
      exact nonneg

theorem covered {w : E → ℚ≥0} {L : List (Finset E)} {a : ℝ}
    (law : ∀ e, freq L e ≤ a*(w e : ℝ)) (e : E) :
    freq L e ≤ (score w L : ℝ)*(w e : ℝ) := by
  by_cases pos : 0 < w e
  · rw [← rate_eq,← NNRat.cast_mul,NNRat.cast_le,← div_le_iff₀ pos]
    exact Finset.le_sup (f:=fun i => rate L i / w i) (Finset.mem_univ e)
  · have z := le_antisymm (not_lt.mp pos) zero_le
    simpa [z] using law e

theorem better_spec {w : E → ℚ≥0} {L R : List (Finset E)} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (left : ∀ e, freq L e ≤ a*(w e : ℝ)) (right : ∀ e, freq R e ≤ b*(w e : ℝ)) :
    ∀ e, freq (better w L R) e ≤ min a b * (w e : ℝ) := by
  intro e
  rw [better]
  split
  · rename_i h
    have bound := le_min (score_le ha left) ((NNRat.cast_le.mpr h).trans (score_le hb right))
    exact (covered left e).trans (mul_le_mul_of_nonneg_right bound (NNRat.cast_nonneg _))
  · rename_i h
    have bound := le_min ((NNRat.cast_le.mpr (le_of_not_ge h)).trans (score_le ha left)) (score_le hb right)
    exact (covered right e).trans (mul_le_mul_of_nonneg_right bound (NNRat.cast_nonneg _))

end DirectedFlowCutGap.MinimumListLoss
