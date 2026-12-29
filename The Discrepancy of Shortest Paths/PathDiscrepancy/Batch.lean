import PathDiscrepancy.Partial

namespace PathDiscrepancy.Entropy
open Finset
variable {I X : Type*} [DecidableEq X] {P : Finset I} {row : I → Finset X}
variable {A : Finset X} {d e M : ℕ}

theorem raise (h : colorable P row A d) (le : d ≤ e) : colorable P row A e := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun i hi => (hc i hi).trans le⟩

/-- Reduce the upper bound on the number of live columns by a factor
of 256. Every nonterminal step colors at least M/10 columns. -/
theorem batch
    (last : ∀ Y : Finset X, Y.card ≤ M → colorable P row Y e)
    (step : ∀ Y : Finset X, M < Y.card → Y.card ≤ 256*M →
      ∃ D ⊆ Y, 10*(Y \ D).card ≤ 9*Y.card ∧ colorable P row D d)
    (lim : A.card ≤ 256*M) : colorable P row A (2550*d + e) := by
  have go (j : ℕ) (Y : Finset X) (cap : Y.card ≤ 256*M) (size : 10*Y.card ≤ (10+j)*M) :
      colorable P row Y (j*d+e) := by
    induction j generalizing Y with
    | zero =>
      simp only [add_zero,zero_mul,zero_add] at size ⊢
      exact last Y (by omega)
    | succ j ih =>
      by_cases small : Y.card ≤ M
      · exact raise (last Y small) (Nat.le_add_left _ _)
      obtain ⟨D,sub,thin,col⟩ := step Y (by omega) cap
      rw [show (10+(j+1))*M = (10+j)*M + M by ring] at size
      have tail := ih (Y \ D) (by omega) (by omega)
      exact raise (colorable.extend sub col tail) (by rw [Nat.succ_mul j d]; omega)
  exact go 2550 A lim (by omega)

end PathDiscrepancy.Entropy
