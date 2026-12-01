import DirectedFlowCutGap.BinaryBoundedSampler

/-! Interpreting the finite binary draw tree preserves the complete output
of the binary sampler, including its counter words and work fields. -/
namespace DirectedFlowCutGap.BinaryDrawExecutionRefinement

open BinaryArithmetic FiniteDrawTrees

variable {m : Type → Type} [Monad m] [LawfulMonad m]

private theorem execute_bind (sample : (n : ℕ) → 0 < n → m (Fin n))
    {A B : Type} (tree : FiniteDrawTrees.Tree A) (next : A → FiniteDrawTrees.Tree B) :
    execute sample (tree >>= next) = (execute sample tree >>= fun a => execute sample (next a)) :=
  MonadicBitSampler.execute_bind sample tree next

theorem execute_word (sample : (n : ℕ) → 0 < n → m (Fin n)) (bit : FiniteDrawTrees.Tree Bool) (width : Bits) :
    execute sample (BinaryRandomWord.word bit width) =
      BinaryRandomWord.word (execute sample bit) width := by
  generalize count : value width = n
  induction n using Nat.strong_induction_on generalizing width with
  | h n earlier =>
    conv_lhs => rw [BinaryRandomWord.word]
    conv_rhs => rw [BinaryRandomWord.word]
    dsimp only
    by_cases stop : (isZero width).1 = true
    · simp only [dite_eq_left stop]
      rfl
    · simp only [dite_eq_right stop]
      have positive : 0 < value width := Nat.pos_of_ne_zero fun vanished =>
        stop ((isZero_spec width).1.mpr vanished)
      let previous := (predecessor width).1
      have smaller : value previous < n := by
        rw [← count,show value previous = value width - 1 from (predecessor_spec width).1]
        omega
      rw [execute_bind]
      congr 1
      funext b
      rw [execute_bind,earlier (value previous) smaller previous rfl]
      rfl

theorem execute_draw (sample : (n : ℕ) → 0 < n → m (Fin n)) (bit : FiniteDrawTrees.Tree Bool)
    (bound : Bits) (positive : 0 < value bound) (fuel : Bits) :
    execute sample (BinaryBoundedSampler.draw bit bound positive fuel) =
      BinaryBoundedSampler.draw (execute sample bit) bound positive fuel := by
  generalize count : value fuel = n
  induction n using Nat.strong_induction_on generalizing fuel with
  | h n earlier =>
    conv_lhs => rw [BinaryBoundedSampler.draw]
    conv_rhs => rw [BinaryBoundedSampler.draw]
    dsimp only
    by_cases stop : (isZero fuel).1 = true
    · simp only [dite_eq_left stop]
      rfl
    · simp only [dite_eq_right stop]
      have available : 0 < value fuel := Nat.pos_of_ne_zero fun vanished =>
        stop ((isZero_spec fuel).1.mpr vanished)
      let previous := (predecessor fuel).1
      have smaller : value previous < n := by
        rw [← count,show value previous = value fuel - 1 from (predecessor_spec fuel).1]
        omega
      rw [execute_bind,execute_word]
      congr 1
      funext word
      split
      · rfl
      · rw [execute_bind,earlier (value previous) smaller previous rfl]
        rfl

end DirectedFlowCutGap.BinaryDrawExecutionRefinement
