import LocalError.Packing

noncomputable section
namespace LocalError.Network
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {N : Network V} {H K : Finset (Sym2 V)}
    {W U ε C : ℝ} {μ : V → ℝ} {L : ℕ}

def volume (N : Network V) (H : Finset (Sym2 V)) (μ : V → ℝ) (L : ℕ) (ε W : ℝ) : ℝ :=
  ∑ x : V, μ x * ∑ a : V, μ a * (N.levels H L ε W a x).card

theorem volume_mono (N : Network V) (inc : H ⊆ K) (hμ : ∀ x, 0 ≤ μ x) (L : ℕ)
    (he : 0 ≤ ε) (hw : W ≤ U) : N.volume H μ L ε W ≤ N.volume K μ L ε U := by
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hμ x)
  apply sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (levels_mono N inc L he hw a x))) (hμ a)

theorem volume_nn (N : Network V) (H : Finset (Sym2 V)) (hμ : ∀ x, 0 ≤ μ x) (L : ℕ)
    (ε W : ℝ) : 0 ≤ N.volume H μ L ε W :=
  sum_nonneg fun x _ => mul_nonneg (hμ x) (sum_nonneg fun a _ => mul_nonneg (hμ a) (by positivity))

theorem volume_bound (N : Network V) (H : Finset (Sym2 V)) (hμ : ∀ x, 0 ≤ μ x)
    (L : ℕ) (ε W : ℝ) :
    N.volume H μ L ε W ≤ (∑ x, μ x)^2 * ((L:ℝ)+1) := by
  rw [sq,mul_assoc,sum_mul]
  apply sum_le_sum
  intro x _
  rw [sum_mul]
  apply mul_le_mul_of_nonneg_left _ (hμ x)
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hμ a)
  have h : (N.levels H L ε W a x).card ≤ L+1 := (card_filter_le _ _).trans (by simp)
  exact_mod_cast h

private theorem increase (μ : V → ℝ) (hμ : ∀ x, 0 ≤ μ x) (A : Finset V) (f g : V → ℝ)
    (c : ℝ) (h : ∀ x, f x ≤ g x) (ha : ∀ x ∈ A, f x + c ≤ g x) :
    (∑ x, μ x*f x) + (∑ x ∈ A, μ x)*c ≤ ∑ x, μ x*g x := by
  classical
  rw [sum_mul]
  have eq : (∑ x ∈ A, μ x*c) = ∑ x : V, if x ∈ A then μ x*c else 0 := by
    rw [← sum_filter]; simp
  rw [eq,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  split
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ha x ‹_›) (hμ x)
  rw [add_zero]
  exact mul_le_mul_of_nonneg_left (h x) (hμ x)

theorem volume_gain (inc : H ⊆ K) (hμ : ∀ x, 0 ≤ μ x)
    (he : 0 ≤ ε) (hw : 0 ≤ W) (hl : 8 ≤ L*ε)
    (X : Finset V) (h : ∀ x ∈ X, ∃ A : Finset V, C ≤ ∑ a ∈ A, μ a ∧
      ∀ a ∈ A, N.Close K a x (4*W) ∧ N.Drop H K a x (ε*W/2)) :
    N.volume H μ L ε W + (∑ x ∈ X, μ x)*C ≤ N.volume K μ L ε W := by
  have lc (x a : V) : ((N.levels H L ε W a x).card : ℝ) ≤ (N.levels K L ε W a x).card :=
    Nat.cast_le.mpr (card_le_card (levels_mono N inc L he (le_refl W) a x))
  apply increase μ hμ X _ _ _ (fun x => sum_le_sum
    (fun a _ => mul_le_mul_of_nonneg_left (lc x a) (hμ a)))
  intro x hx
  obtain ⟨A,hA,ha⟩ := h x hx
  have h' := increase μ hμ A _ _ 1 (lc x) (fun a hmem => by
    exact_mod_cast gain inc he hw hl (ha a hmem).1 (ha a hmem).2)
  rw [mul_one] at h'
  exact (add_le_add le_rfl hA).trans h'

end LocalError.Network
