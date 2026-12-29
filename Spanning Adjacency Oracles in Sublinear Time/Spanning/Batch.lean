import Spanning.Tape

namespace Spanning.Sampling.Lottery
open Finset
variable {A : Type} (a : Lottery A)

def batch : (m : ℕ) → ((Fin m → A) → ℕ → ℚ) → ℕ → ℚ
| 0, next, t => next Fin.elim0 t
| m+1, next, t =>
  a.run (fun x => batch m (fun w => next (push x w))) t

theorem batch_bound {m d : ℕ} {f : (Fin m → A) → ℚ}
    {next : (Fin m → A) → ℕ → ℚ}
    (nn : ∀ w ∈ tapes a.edges m, 0 ≤ f w)
    (h : ∀ w ∈ tapes a.edges m, ∀ t, next w t ≤ f w + err d t) (t : ℕ) :
    a.batch m next t ≤ a.average m f + err (d+m) t := by
  induction m generalizing t with
  | zero =>
    rw [batch,a.empty_average]
    exact h _ (Fintype.mem_piFinset.mpr fun i => Fin.elim0 i) _
  | succ m ih =>
    rw [batch,a.split_average,← Nat.add_assoc]
    apply a.deadline
    · intro x hx
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact sum_nonneg fun w hw => nn _ (in_tape.mpr ⟨hx,hw⟩)
    · intro x hx u
      exact ih (fun w hw => nn _ (in_tape.mpr ⟨hx,hw⟩))
        (fun w hw => h _ (in_tape.mpr ⟨hx,hw⟩)) u

theorem err_mono {d D : ℕ} (h : d ≤ D) (t : ℕ) : err d t ≤ err D t :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (pow_nonneg (by norm_num) _)

theorem err_cap (d j : ℕ) : err d (8*(d+j)) * 2^j ≤ 1 := by
  unfold err
  rw [mul_right_comm,← pow_add,pow_mul,← mul_pow]
  exact pow_le_one₀ (by norm_num) (by norm_num)

end Spanning.Sampling.Lottery
