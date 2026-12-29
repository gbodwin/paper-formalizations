import Source.Transfer
noncomputable section
namespace Directed.Source
open Finset
open scoped Classical

def peak (A : ℕ → ℝ) : ℕ → ℝ
| 0 => max 1 (A 0)
| n+1 => max (peak A n) (A (n+1))

theorem dominate (A : ℕ → ℝ) {n i : ℕ} (h : i ≤ n) :
    1 ≤ peak A n ∧ A i ≤ peak A n := by
  induction n generalizing i with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; exact ⟨le_max_left ..,le_max_right ..⟩
  | succ n ih =>
    rw [peak]
    refine ⟨(ih (le_refl n)).1.trans (le_max_left ..),?_⟩
    rcases h.eq_or_lt with rfl|l
    · exact le_max_right ..
    exact (ih (Nat.le_of_lt_succ l)).2.trans (le_max_left ..)

theorem peaks {A : ℕ → ℝ} (h : Mild A) : Mild (peak A) := by
  intro k
  obtain ⟨m,s⟩ := h k
  obtain ⟨u,p⟩ := exists_nat_gt (peak A m ^ k)
  refine ⟨max m u,fun n l => ⟨(dominate A (le_refl n)).1,?_⟩⟩
  suffices ∀ j, m ≤ j → j ≤ n → peak A j ^ k ≤ (n:ℝ) from this n (by omega) le_rfl
  intro j g
  induction j,g using Nat.le_induction with
  | base => exact fun _ => p.le.trans (by exact_mod_cast (by omega : u ≤ n))
  | succ j hj ih =>
    intro w
    rw [peak]
    rcases le_total (peak A j) (A (j+1)) with e|e
    · rw [max_eq_right e]
      exact (s (j+1) (by omega)).2.trans (by exact_mod_cast w)
    rw [max_eq_left e]
    exact ih (by omega)

theorem finite_order {V : Type} [Fintype V] (G : V → V → Prop)
    {p w : V → ℝ} (hp : ∀ x, 0 ≤ p x) (hw : ∀ x, 0 ≤ w x) :
    ∃ X : Finset V, Cuts G w X ∧ ∑ x ∈ X, p x ≤ bill p w * Fintype.card V := by
  let n : ℝ := Fintype.card V
  let X := univ.filter (fun x => 1 ≤ w x*n)
  refine ⟨X,?_,?_⟩
  · intro a b hf S hs
    have q := hf S hs
    have o : S.Nonempty := by
      by_contra bad
      simp [not_nonempty_iff_eq_empty.mp bad] at q
      linarith
    by_contra! e
    have u : ∑ x ∈ S, w x*n < ∑ _ ∈ S, (1:ℝ) := by
      refine sum_lt_sum_of_nonempty o (fun x hx => ?_)
      exact lt_of_not_ge fun t => e x hx (mem_filter.mpr ⟨mem_univ _,t⟩)
    rw [← sum_mul,sum_const,nsmul_eq_mul,mul_one] at u
    have c : (S.card:ℝ) ≤ n := by unfold n; exact_mod_cast card_le_univ S
    have r : 0 ≤ n := Nat.cast_nonneg _
    linarith [mul_le_mul_of_nonneg_right q r]
  unfold bill
  rw [sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ X) _)
  · apply sum_le_sum
    intro x hx
    rw [mul_assoc]
    exact le_mul_of_one_le_right (hp x) (mem_filter.mp hx).2
  intro x _ _
  exact mul_nonneg (mul_nonneg (hp x) (hw x)) (Nat.cast_nonneg _)
end Directed.Source
