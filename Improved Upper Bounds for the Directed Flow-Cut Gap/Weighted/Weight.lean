import Weighted.Parallel
namespace Directed.Weighted
open Finset
variable {V K : Type} [Fintype V] [LinearOrder V]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {s : K} {n N A : ℕ} (G : V → V → Prop) [DecidableRel G] {c w : V → K}

def weight (c w : V → K) (C : ℕ) : Plan (Finset V) :=
  let u := fun x => min (w x) 1
  if ∑ x, u x < 1 then .pure ∅
  else if bill c u = 0 then .pure (univ.filter fun x => 0 < u x)
  else dup G c u C

omit [LinearOrder V] [FloorSemiring K] [DecidableRel G] in
theorem free (hc : ∀ x, 0 ≤ c x) (hw : ∀ x, 0 ≤ w x) (h : bill c w = 0) :
    Cuts G w (univ.filter fun x => 0 < w x) ∧ ∑ x ∈ univ.filter (fun x => 0 < w x), c x = 0 := by
  constructor
  · intro a b hf S hs
    by_contra! he
    have hz : ∑ x ∈ S, w x = 0 := by
      apply sum_eq_zero
      intro x hx
      exact le_antisymm (le_of_not_gt fun h' => he x hx (mem_filter.mpr ⟨mem_univ _, h'⟩)) (hw x)
    exact one_pos.not_ge (hz ▸ hf S hs)
  · have hz := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (hc x) (hw x)).mp h
    apply sum_eq_zero
    intro x hx
    exact (mul_eq_zero.mp (hz x (mem_univ _))).resolve_right (mem_filter.mp hx).2.ne'

theorem weight_spec (C : ℕ) (cap : Cap N A) (hn : 1 ≤ n) (low : n ≤ Fintype.card V)
    (up : budget (Fintype.card V) ≤ N) (hc : ∀ x, 0 ≤ c x) (hw : ∀ x, 0 ≤ w x)
    (hs : 0 ≤ s) (hi : ∑ x, w x ≤ s^2) :
    Good C n N (weight G c w C) (Cuts G w)
      (fun X => ∑ x ∈ X, c x ≤ bill c w * (24*A*s)) := by
  let u : V → K := fun x => min (w x) 1
  have hu : ∀ x, 0 ≤ u x := fun x => le_min (hw x) zero_le_one
  have hbu : 0 ≤ bill c u := sum_nonneg (fun x _ => mul_nonneg (hc x) (hu x))
  have hu' : ∑ x, u x ≤ ∑ x, w x := sum_le_sum (fun _ _ => min_le_left _ _)
  have hbu' : bill c u ≤ bill c w := sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) (hc x)
  have nn := hbu.trans hbu'
  unfold weight
  dsimp only
  split
  next h =>
    exact Good.pure ((small_total hu h G).of_far (fun _ _ => far_cap hw))
      (by rw [sum_empty]; positivity)
  next h =>
    have o : 1 ≤ ∑ x, u x := le_of_not_gt h
    split
    next e =>
      obtain ⟨y,r⟩ := free G hc hu e
      exact Good.pure (y.of_far (fun _ _ => far_cap hw)) (by rw [r]; positivity)
    next e =>
      have nd := o.trans (hu'.trans hi)
      have bound : ∑ x, u x ≤ (Fintype.card V:K) :=
        (sum_le_sum (s:=univ) (fun x _ => show u x ≤ 1 from min_le_right _ _)).trans (by simp)
      have y := dup_spec G C cap hn low up hc hu bound (lt_of_le_of_ne hbu (Ne.symm e))
        (by linarith) (by nlinarith : 1 ≤ 3*s) (by nlinarith)
      have q := y.map (f:=id) (s:=Cuts G w)
        (b:=fun X => ∑ x ∈ X, c x ≤ bill c w * (24*A*s))
        (fun _ z => z.of_far (fun _ _ => far_cap hw))
        (fun _ _ r => r.trans ((mul_le_mul_of_nonneg_right hbu' (by positivity)).trans_eq (by ring)))
      exact q
end Directed.Weighted
