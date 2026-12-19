import DirectedFlowCutGap.MachineSnapshots

/-! Capturing the unconsumed source at every instruction costs at most
one full source per state, including the initial state. -/
namespace DirectedFlowCutGap.StateSourcePort
open BinaryArithmetic (Bits)
open ImmutableReferenceSimulation
open MachineSnapshots (capture)
variable {C : ℕ}

theorem step {p : Program C} {s : BitState C} {r : Result Bits C}
    (ok : tick p s = some r) : r.state.source.length ≤ s.source.length := by
  unfold tick at ok
  split at ok
  all_goals try dsimp only at ok
  all_goals try split at ok
  all_goals first
    | contradiction
    | (cases ok; exact le_rfl)
    | (cases ok; change s.source.tail.length ≤ s.source.length; simp)

def width (s : BitState C) := s.source.length

theorem total (p : Program C) (n : ℕ) (s : BitState C) :
    ((capture p n s).map width).sum ≤ (n+1)*s.source.length := by
  induction n generalizing s with
  | zero => simp [capture,width]
  | succ n ih =>
    rw [capture,ImmutableReferenceTerminal.attempt_result]
    cases ht : tick p s with
    | none =>
      simp only [List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,width,Nat.add_mul,Nat.one_mul]
      omega
    | some r =>
      have tail := (ih r.state).trans (Nat.mul_le_mul_left _ (step ht))
      simp only [List.map_cons,List.sum_cons,width,Nat.add_mul,Nat.one_mul] at *
      omega

end DirectedFlowCutGap.StateSourcePort
