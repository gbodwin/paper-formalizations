import Ram.Distance
namespace Directed.Ram
open Finset Program Witness
variable {V : Type} [LinearOrder V] [Fintype V] {G : V → V → Prop} [DecidableRel G]
  {K k : ℕ} {u : V → ℚ} {w : V → ℕ} {a b : V}

theorem metric_init (nn : ∀ i, 0 ≤ u i) :
    metric G u a b * K ≤ (initial G K b a:ℚ) := by
  unfold initial; split
  next h =>
    have z : Can G ∅ a b := by rcases h with rfl|m; exact .refl _; exact .edge m
    have t := metric_le nn z
    rw [sum_empty] at t
    rw [Nat.cast_zero]
    exact mul_nonpos_of_nonpos_of_nonneg t (by positivity)
  have e : metric G u a b ≤ 1 := by
    unfold metric; split; exact le_rfl; exact min_le_left ..
  exact mul_le_of_le_one_left (by positivity) e

theorem floor_bound (nn : ∀ i, 0 ≤ u i) (eq : ∀ i, (w i:ℚ) = u i*K) :
    metric G u a b * K ≤ (labels G K w b k a : ℚ) := by
  induction k generalizing a with
  | zero => exact metric_init nn
  | succ k ih =>
    rw [labels]
    generalize ids V = vs
    induction vs with
    | nil => exact metric_init nn
    | cons i t rec =>
      simp only [relax]
      split
      next e =>
        rw [Nat.cast_min,le_min_iff,Nat.cast_add,eq]
        have h := mul_le_mul_of_nonneg_right (over (b:=b) nn e) (by positivity : (0:ℚ) ≤ K)
        rw [add_mul] at h
        exact ⟨h.trans (add_le_add le_rfl ih),rec⟩
      exact rec

theorem label_exact (nn : ∀ i, 0 ≤ u i) (eq : ∀ i, (w i:ℚ) = u i*K) (a b : V) :
    (labels G K w b (Fintype.card V) a : ℚ) = metric G u a b * K := by
  apply le_antisymm _ (floor_bound nn eq)
  have x := Nat.cast_le (α:=ℚ) |>.mpr (label_top (K:=K) (G:=G) w b a (Fintype.card V))
  unfold metric
  split
  · simpa using x
  next l e =>
    have t := (dp_path (show dp G univ u b (Fintype.card V) a = some l from e)).1
    have m := Directed.Cost.span (show dp G univ u b (Fintype.card V) a = some l from e)
    by_cases h : 1 ≤ len u l
    · rw [min_eq_left h,one_mul]; exact x
    rw [min_eq_right (le_of_not_ge h)]
    exact on_path t m eq
end Directed.Ram
