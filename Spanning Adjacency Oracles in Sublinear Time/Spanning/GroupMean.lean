import Spanning.BitMean
import Spanning.Balance

namespace Spanning.Random
open Finset Sampling
variable {A : Type} [DecidableEq A]

theorem mean_fibers (E : Finset A) (g : ℕ → A) (f : A → ℚ)
    {m : ℕ} (inside : ∀ i < m, g i ∈ E) :
    mean m (fun i => f (g i)) =
      ∑ a ∈ E, (((range m).filter fun i => g i = a).card : ℚ) / m * f a := by
  unfold mean
  have h : ∀ i ∈ range m, g i ∈ E := fun i hi => inside i (mem_range.mp hi)
  rw [← sum_fiberwise_of_maps_to h,← sum_rat_div]
  apply sum_congr rfl
  intro a _
  rw [sum_congr (s₂ := (range m).filter fun i => g i = a) (g := fun _ => f a) rfl
    (fun i hi => congrArg f (mem_filter.mp hi).2),sum_const,nsmul_eq_mul]
  ring

theorem threshold_mean {m s : ℕ} (p : 0 < m) (x y : ℚ) :
    mean m (fun i => if i < s then x else y) =
      Lottery.mix x y ((threshold m s).card / (m:ℚ)) := by
  have mp : (0:ℚ) < m := by exact_mod_cast p
  unfold mean
  rw [sum_congr (s₂ := range m) (g := fun i => (if i < s then x-y else 0)+y)
    rfl (by intro i _; by_cases h : i < s <;> simp [h]),sum_add_distrib,← sum_filter,sum_const,
    sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range]
  unfold threshold Lottery.mix
  field_simp
  ring

theorem mean_congr {m : ℕ} {f g : ℕ → ℚ} (h : ∀ i < m, f i = g i) :
    mean m f = mean m g := by
  unfold mean
  rw [sum_congr rfl (fun i hi => h i (mem_range.mp hi))]

end Spanning.Random
