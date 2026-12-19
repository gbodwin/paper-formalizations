import DirectedFlowCutGap.PhysicalPrefixRead
import DirectedFlowCutGap.PrefixStateLoop

/-! The counter and prefix at a probe boundary are the results of two
addressed queries. The next probe does not receive the original arguments. -/
namespace DirectedFlowCutGap.PhysicalPrefixLoop
open BinaryArithmetic (Bits value isZero predecessor isZero_spec predecessor_spec)
open CompactPrefixLoop (Probe extend loop)
open PrefixStateLoop (Trace)
open PhysicalPrefixRead (Transfer transfer reload)

variable {M : Type → Type} [Monad M]

def drive (bit : M Bool) (probe : Probe) (state : Transfer) (spent storage : ℕ) :
    M Trace :=
  let fuel := state.1.1
  let seen := state.1.2
  let bill := storage + state.2 + 8
  let z := probe seen
  match z.1 with
  | some frame => pure ⟨⟨seen,some frame,spent+z.2+4⟩,bill⟩
  | none =>
    let empty := isZero fuel
    if zero : empty.1 = true then
      pure ⟨⟨seen,none,spent+z.2+empty.2+8⟩,bill⟩
    else do
      let p := predecessor fuel
      let b ← bit
      let next := extend b seen
      drive bit probe (transfer p.1 next.1) (spent+z.2+empty.2+p.2+next.2+16) bill
termination_by value state.1.1
decreasing_by
  have pos := Nat.pos_of_ne_zero (fun eq => zero ((isZero_spec fuel).1.mpr eq))
  simp only [reload]
  change value (predecessor fuel).1 < value fuel
  rw [(predecessor_spec fuel).1]
  exact Nat.sub_lt pos (by decide : 0 < 1)

def run (bit : M Bool) (probe : Probe) (s k : Bits) : M Trace :=
  let a := CompactTapeRequest.request s k
  drive bit probe (transfer a.1 []) (a.2+4) 0

theorem project [LawfulMonad M] (bit : M Bool) (probe : Probe) (fuel seen : Bits) (spent storage : ℕ) :
    Trace.report <$> drive bit probe (transfer fuel seen) spent storage =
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

theorem run_eq [LawfulMonad M] (bit : M Bool) (probe : Probe) (s k : Bits) :
    Trace.report <$> run bit probe s k = CompactPrefixLoop.run bit probe s k :=
  project bit probe _ _ _ _

end DirectedFlowCutGap.PhysicalPrefixLoop
