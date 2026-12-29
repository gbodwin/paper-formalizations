import Spanning.Moment
import Spanning.FromColor

namespace Spanning.Color
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def chosen (F : Finset ℕ) (w : V → ℕ) := univ.filter fun x => w x ∉ F

theorem label_mem {F : Finset ℕ} {G : Graph V} {w : V → ℕ}
    (all : ∀ v, assign G F w v ≠ none) (v : V) : label G F w v ∈ chosen F w := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have b := all v
  unfold label
  rw [assign] at b ⊢
  split
  · exact (by assumption : w v ∉ F)
  · rename_i h
    rw [ite_eq_right h] at b
    cases e : pick G F w v univ.toList with
    | none => exact (b e).elim
    | some a => exact (pick_some e).1

theorem one_moment (E F : Finset ℕ) :
    (∑ x ∈ E, if x ∉ F then 2 else 1) = E.card + (E \ F).card := by
  calc
    _ = ∑ x ∈ E, (1 + if x ∉ F then 1 else 0) := by
      apply sum_congr rfl
      intro i _
      split <;> rfl
    _ = _ := by
      rw [sum_add_distrib,← sum_filter]
      have eq : E.filter (fun x => x ∉ F) = E \ F := by ext; simp
      simp [eq]

theorem sum_moment (E F : Finset ℕ) :
    (∑ w ∈ words V E, 2^(chosen F w).card) =
      (E.card + (E \ F).card)^(Fintype.card V) := by
  calc
    _ = ∑ w ∈ words V E, ∏ i, (if w i ∉ F then 2 else 1 : ℕ) := by
      apply sum_congr rfl
      intro w _
      rw [← prod_filter]
      simp [chosen]
    _ = _ := by
      rw [words,sum_prod_piFinset E (fun _ : V => fun x => if x ∉ F then (2:ℕ) else 1)]
      simp only [one_moment,prod_const,card_univ]

def many (V : Type) [Fintype V] [DecidableEq V] (E F : Finset ℕ) (K : ℕ) :=
  (words V E).filter fun w => K ≤ (chosen F w).card

theorem count_markov (E F : Finset ℕ) (K : ℕ) :
    2^K * (many V E F K).card ≤ (E.card+(E \ F).card)^(Fintype.card V) := by
  rw [← sum_moment]
  calc
    _ = ∑ _ ∈ many V E F K, 2^K := by simp [Nat.mul_comm]
    _ ≤ ∑ w ∈ many V E F K, 2^(chosen F w).card := by
      apply sum_le_sum
      intro w h
      exact Nat.pow_le_pow_right (by decide) (mem_filter.mp h).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

end Spanning.Color
