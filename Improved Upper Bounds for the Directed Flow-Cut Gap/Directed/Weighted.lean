import Directed.Reach
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Directed
open Finset

variable {V : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every allowed support for a route has weight at least one. -/
def Far (G : V → V → Prop) (w : V → K) (a b : V) : Prop :=
  ∀ S : Finset V, Can G S a b → 1 ≤ ∑ x ∈ S, w x

def Cuts (G : V → V → Prop) (w : V → K) (X : Finset V) : Prop :=
  ∀ a b, Far G w a b → ∀ S : Finset V, Can G S a b → ∃ x ∈ S, x ∈ X

variable [Fintype V]

def bill (c w : V → K) : K := ∑ x, c x * w x

variable {G : V → V → Prop} {w c : V → K} {X : Finset V}

omit [IsStrictOrderedRing K] [Fintype V] in
theorem Cuts.of_far {w' : V → K} (h : Cuts G w' X)
    (h' : ∀ a b, Far G w a b → Far G w' a b) : Cuts G w X :=
  fun a b e => h a b (h' a b e)

theorem zero_bill (hc : ∀ x, 0 ≤ c x) (hw : ∀ x, 0 ≤ w x) (h : bill c w = 0) (G : V → V → Prop) :
    ∃ X : Finset V, Cuts G w X ∧ ∑ x ∈ X, c x = 0 := by
  refine ⟨univ.filter (fun x => 0 < w x), ?_, ?_⟩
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

theorem small_total (hw : ∀ x, 0 ≤ w x) (h : ∑ x, w x < 1) (G : V → V → Prop) :
    Cuts G w ∅ := by
  intro a b hf S hs
  exact (h.not_ge ((hf S hs).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun x _ _ => hw x)))).elim

omit [Fintype V] in
theorem far_cap (hw : ∀ x, 0 ≤ w x) {a b : V} (h : Far G w a b) :
    Far G (fun x => min (w x) 1) a b := by
  intro S hs
  by_cases e : ∃ x ∈ S, 1 ≤ w x
  · obtain ⟨x, hx, hx'⟩ := e
    exact (le_min hx' le_rfl).trans (single_le_sum
      (f := fun y => min (w y) 1) (fun y _ => le_min (hw y) zero_le_one) hx)
  · push Not at e
    simpa only [sum_congr rfl (fun x hx => min_eq_left (e x hx).le :
      ∀ x ∈ S, min (w x) 1 = w x)] using h S hs

section
variable [DecidableEq V]

def boosted (w : V → K) (L : Finset V) (x : V) : K := if x ∈ L then 0 else 2 * w x

omit [Fintype V] in
theorem far_close {a b : V} (h : Far G w a b) {L : Finset V}
    (hl : ∑ x ∈ L, w x ≤ 1 / 2) : Far (close G L) (boosted w L) a b := by
  intro S hs
  have e := h _ hs.expand
  rw [← sdiff_union_self_eq_union] at e
  rw [sum_union sdiff_disjoint] at e
  have k : ∑ x ∈ S, boosted w L x = 2 * ∑ x ∈ S \ L, w x := by
    rw [mul_sum, sdiff_eq_filter, sum_filter]
    exact sum_congr rfl fun x _ => by simp [boosted]
  rw [k]
  linarith

omit [Fintype V] in
theorem pull_close {L : Finset V} (hl : ∑ x ∈ L, w x ≤ 1 / 2)
    (h : Cuts (close G L) (boosted w L) X) : Cuts G w (X \ L) := by
  intro a b hf S hs
  obtain ⟨x, hx, hx'⟩ := h a b (far_close hf hl) _ (hs.compress L)
  exact ⟨x, (mem_sdiff.mp hx).1, mem_sdiff.mpr ⟨hx', (mem_sdiff.mp hx).2⟩⟩

end
end Directed
