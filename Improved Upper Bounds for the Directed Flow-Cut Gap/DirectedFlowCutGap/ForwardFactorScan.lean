import DirectedFlowCutGap.ForwardFactorBudget

/-! The binary scan charges its exact initialization and only the
transitions through the first successful trial. -/
namespace DirectedFlowCutGap.ForwardFactorScan

open BinaryArithmetic (Bits)
open MeasuredPrunedScan (measure)
open MeasuredRescaleWire (unpackPaid unpackPaid_value unpack_fields)
open MeasuredAutomaticMultiplier (run)
open DeferredLiftTrial (trial)
open DeferredLiftScan (Output zero)
open MeasuredSearchScan (reached)
open RationalCheckedFactorScan (scan)
open ForwardFactorLoop (extra run_eq)
open ForwardFactorBudget (extra_le budget_mono polynomial)

def solve (source : Bits) : Option Output × ℕ :=
  let input := unpackPaid source
  match input.1 with
  | none => (none,input.2+2)
  | some ⟨n,(A,w)⟩ =>
    let params := run A w
    if 2 ≤ n ∧ params.1.1 = true then
      let span := measure source
      let found := ForwardFactorLoop.run (trial A w params.1.2 span.1) n
      (found.1.map (fun pair => ⟨n,pair⟩),input.2+found.2+9+params.2+span.2)
    else (some ⟨n,0,zero n,[∅]⟩,input.2+3+params.2+(n*n+2*n+2))

def added (source : Bits) : ℕ :=
  match (unpackPaid source).1 with
  | none => 0
  | some ⟨n,(A,w)⟩ =>
    let params := run A w
    if 2 ≤ n ∧ params.1.1 = true then
      let prev := scan (trial A w params.1.2 (measure source).1) n
      extra n (reached prev.1 n)
    else 0

theorem solve_eq (source : Bits) :
    let ref := DeferredLiftScan.solve source
    solve source = (ref.1,ref.2+added source) := by
  cases parsed : (unpackPaid source).1 with
  | none => simp [solve,DeferredLiftScan.solve,added,parsed]
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    simp only [solve,DeferredLiftScan.solve,added,parsed,run_eq]
    split
    · congr 1
      omega
    · simp only [Nat.add_zero]

theorem added_paid (source : Bits) : added source ≤ polynomial.eval source.length := by
  rw [ForwardFactorBudget.eval]
  cases parsed : (unpackPaid source).1 with
  | none => simp [added,parsed]
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    have dim := (unpack_fields ((unpackPaid_value source).symm.trans parsed)).1
    simp only [added,parsed]
    split
    · have size := (Nat.size_le.mpr n.lt_two_pow_self).trans dim
      exact (extra_le (MeasuredRoundScan.reached_le _ _)).trans (budget_mono size
        ((MeasuredRoundScan.reached_le _ _).trans dim))
    · exact Nat.zero_le _

end DirectedFlowCutGap.ForwardFactorScan
