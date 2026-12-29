import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card

/-! Why the implicit finiteness convention matters. Distinct source and
sink layers indexed by the reals, with middle vertices false and true.
All walks from a source to a sink in the layered host have two edges.
The inequalities below are also necessary in ANY larger witness, since
each required edge must be present. -/
noncomputable section
namespace UniqueShortestPaths.InfiniteScope
open Set
open scoped Classical

def gate (x y : ℝ) : Bool := decide (y < x)

def Fits (T : Set ℝ) :=
  ∃ (left : ℝ → Bool → Prop) (right : Bool → ℝ → Prop)
    (a : ℝ → Bool → ℝ) (b : Bool → ℝ → ℝ),
    ∀ x ∈ T, ∀ y ∈ T,
      left x (gate x y) ∧ right (gate x y) y ∧
      ∀ g, left x g → right g y → g ≠ gate x y →
        a x (gate x y) + b (gate x y) y < a x g + b g y

theorem finite (T : Finset ℝ) : Fits (T : Set ℝ) := by
  let rank (x : ℝ) : ℝ := (T.filter fun i => i ≤ x).card
  have up (x y : ℝ) (h : x ≤ y) : rank x ≤ rank y := by
    unfold rank
    exact_mod_cast Finset.card_le_card (show (T.filter fun i => i ≤ x) ⊆
      (T.filter fun i => i ≤ y) from Finset.monotone_filter_right _ (fun _ _ he => he.trans h))
  have gap (x y : ℝ) (hy : y ∈ T) (h : x < y) : rank x + 1 ≤ rank y := by
    have hsub : (T.filter fun i => i ≤ x) ⊂ (T.filter fun i => i ≤ y) := by
      constructor
      · intro i hi
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2.trans h.le⟩
      intro he
      exact h.not_ge (Finset.mem_filter.mp (he (Finset.mem_filter.mpr ⟨hy,le_rfl⟩))).2
    unfold rank
    exact_mod_cast Nat.succ_le_of_lt (Finset.card_lt_card hsub)
  refine ⟨fun _ _ => True,fun _ _ => True,fun x g => if g then 0 else rank x,
    fun g y => if g then rank y + 1/2 else 0,fun x hx y _ => ⟨trivial,trivial,?_⟩⟩
  intro g _ _ hg
  by_cases he : y < x
  · have h := gap y x hx he
    cases g <;> simp [gate,he] at hg ⊢
    linarith
  have h := up x y (not_lt.mp he)
  cases g <;> simp [gate,he] at hg ⊢
  linarith

theorem impossible : ¬ Fits univ := by
  rintro ⟨left,right,a,b,h⟩
  have H (x y : ℝ) := h x (mem_univ _) y (mem_univ _)
  have lf (x) : left x false := by simpa [gate] using (H x x).1
  have rf (x) : right false x := by simpa [gate] using (H x x).2.1
  have lt (x) : left x true := by
    simpa [gate,show x-1 < x by linarith] using (H x (x-1)).1
  have rt (x) : right true x := by
    simpa [gate,show x < x+1 by linarith] using (H (x+1) x).2.1
  let u := fun x => a x false - a x true
  let v := fun y => b true y - b false y
  have diag (x : ℝ) : u x < v x := by
    have k := (H x x).2.2 true (lt x) (rt x) (by simp [gate])
    simp [gate] at k
    unfold u v
    linarith
  have sep (x y : ℝ) (hxy : x < y) : v x < u y := by
    have k := (H y x).2.2 false (lf y) (rf x) (by simp [gate,hxy])
    simp [gate,hxy] at k
    unfold u v
    linarith
  choose f hf using fun x => exists_rat_btwn (diag x)
  have inj : Function.Injective f := by
    intro x y he
    rcases lt_trichotomy x y with l|e|l
    · exact False.elim ((lt_irrefl (f x : ℝ)) (by
        have a := ((hf x).2.trans (sep _ _ l)).trans (hf y).1
        rwa [← he] at a))
    · exact e
    exact False.elim ((lt_irrefl (f y : ℝ)) (by
      have a := ((hf y).2.trans (sep _ _ l)).trans (hf x).1
      rwa [he] at a))
  let _ : Countable ℝ := Function.Injective.countable inj
  exact Cardinal.not_countable_real (to_countable _)

end UniqueShortestPaths.InfiniteScope
end
