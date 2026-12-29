import WeightedAdditive.Uncapped
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

variable [Fintype V]
local notation "n" => Fintype.card V

/-- v5 Lemma 5. The fraction left uncovered is at most r, with r in [0,1). -/
theorem lemma5 {C r : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C)
    (hr : 0 ≤ r) (hr' : r < 1)
    (step : ∀ P : Finset (V × V), P.Nonempty → ∃ H ⊆ G.E,
      (#H:ℝ) ≤ C*(n:ℝ)^a*(#P:ℝ)^b ∧ (#(leftOver G P H c):ℝ) ≤ r*#P)
    (P : Finset (V × V)) :
    ∃ H, Spans G H P c ∧ (#H:ℝ) ≤ C*(n:ℝ)^a*(#P:ℝ)^b / (1-r^b) := by
  have den := sub_pos.mpr (Real.rpow_lt_one hr hr' hb)
  rcases P.eq_empty_or_nonempty with e|ne
  · subst P
    exact ⟨∅,by simp [Spans],by simp [Real.zero_rpow hb.ne']⟩
  obtain ⟨A,sub,sz,missed⟩ := step P ne
  let T := leftOver G P A c
  have lt : #T < #P := by
    have pos : 0 < (#P:ℝ) := by exact_mod_cast card_pos.mpr ne
    exact_mod_cast missed.trans_lt (mul_lt_of_lt_one_left pos hr')
  obtain ⟨B,sp,szB⟩ := lemma5 ha hb hC hr hr' step T
  refine ⟨A ∪ B,⟨union_subset sub sp.1,?_⟩,?_⟩
  · intro p hp reach
    by_cases h : OK G A c p
    · exact (h reach).mono subset_union_left
    exact (sp.2 p (mem_filter.mpr ⟨hp,h⟩) reach).mono subset_union_right
  have w : (#T:ℝ)^b ≤ r^b*(#P:ℝ)^b :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) missed hb.le).trans_eq
      (Real.mul_rpow hr (Nat.cast_nonneg _))
  have v := mul_le_mul_of_nonneg_left w (show 0 ≤ C*(n:ℝ)^a by positivity)
  have u : (#(A ∪ B):ℝ) ≤ #A + (#B:ℝ) := by exact_mod_cast card_union_le A B
  apply u.trans
  rw [le_div_iff₀ den] at szB ⊢
  linarith [mul_le_mul_of_nonneg_right sz den.le]
termination_by #P
end WA
