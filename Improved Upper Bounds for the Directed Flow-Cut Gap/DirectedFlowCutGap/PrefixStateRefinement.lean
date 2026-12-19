import DirectedFlowCutGap.PrefixStateLoop

/-! Forgetting the storage bill recovers the entire original report
in every lawful monad, including the stateful and probability models. -/
namespace DirectedFlowCutGap.PrefixStateRefinement
open BinaryArithmetic (Bits value isZero predecessor isZero_spec predecessor_spec)
open CompactPrefixLoop (Probe loop)
open PrefixStateLoop (drive run Trace reload)
open PrefixStateStore (save)

variable {M : Type → Type} [Monad M] [LawfulMonad M]

theorem project (bit : M Bool) (probe : Probe) (fuel seen : Bits) (spent storage : ℕ) :
    Trace.report <$> drive bit probe (save fuel seen) spent storage =
      loop bit probe fuel seen spent := by
  induction d : value fuel using Nat.strong_induction_on generalizing fuel seen spent storage with
  | h n ih =>
    rw [drive,loop]
    simp only [reload]
    cases h : (probe seen).1 with
    | some frame => simp only [map_pure]
    | none =>
      by_cases zero : (isZero fuel).1 = true
      · simp only [dite_eq_ite,zero,ite_true,map_pure]
      · simp only [dite_eq_right zero,map_bind]
        apply congrArg (Bind.bind bit)
        funext b
        have pos := Nat.pos_of_ne_zero (fun eq => zero ((isZero_spec fuel).1.mpr eq))
        have lt : value (predecessor fuel).1 < n := by rw [(predecessor_spec fuel).1]; omega
        exact ih _ lt _ _ _ _ rfl

theorem run_eq (bit : M Bool) (probe : Probe) (s k : Bits) :
    Trace.report <$> run bit probe s k = CompactPrefixLoop.run bit probe s k :=
  project bit probe _ _ _ _

end DirectedFlowCutGap.PrefixStateRefinement
