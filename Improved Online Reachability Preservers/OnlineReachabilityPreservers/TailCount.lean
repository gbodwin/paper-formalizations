import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Exact checks of formulas used in the arXiv v1 appendices. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset

/-- The corrected tail count, in the division-free form needed for Lemma 26. -/
theorem lemma25_tail_count {I : Type*} (s : Finset I) (x : I → ℝ) (m a t : ℝ)
    (bound : ∀ i ∈ s, x i ≤ m) (avg : a * s.card ≤ ∑ i ∈ s, x i) :
    (a - t) * s.card ≤ (m - t) * (s.filter (fun i => t ≤ x i)).card := by
  classical
  let f := s.filter (fun i => t ≤ x i)
  have hsub : f ⊆ s := filter_subset _ _
  have hcount : ((s \ f).card : ℝ) + f.card = s.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  have hd : Disjoint (s \ f) f :=
    disjoint_left.mpr (fun _ hi hf => (mem_sdiff.mp hi).2 hf)
  have h1 : (∑ i ∈ f, x i) ≤ f.card * m := by
    calc
      _ ≤ ∑ _i ∈ f, m := sum_le_sum (fun i hi => bound i (hsub hi))
      _ = _ := by simp
  have h2 : (∑ i ∈ s \ f, x i) ≤ (s \ f).card * t := by
    calc
      _ ≤ ∑ _i ∈ s \ f, t := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hs, hf⟩ := mem_sdiff.mp hi
        exact le_of_lt (lt_of_not_ge (fun h => hf (mem_filter.mpr ⟨hs, h⟩)))
      _ = _ := by simp
  have hsum := sum_union (f := x) hd
  rw [sdiff_union_of_subset hsub] at hsum
  change (a - t) * s.card ≤ (m - t) * f.card
  calc
    (a - t) * s.card = a * s.card - t * s.card := by ring
    _ ≤ ((s \ f).card : ℝ) * t + f.card * m - t * s.card := by linarith
    _ = (m - t) * f.card := by rw [← hcount]; ring

end OnlineReachabilityPreservers.SourceAudit
