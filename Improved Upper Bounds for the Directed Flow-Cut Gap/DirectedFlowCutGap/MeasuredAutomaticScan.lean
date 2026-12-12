import DirectedFlowCutGap.MeasuredAutomaticMultiplier
import DirectedFlowCutGap.AutomaticBinaryDraw

/-! Charge the graph-only mass guard and parameter choice before entering
the binary-price loop. A malformed frame never reaches this pass. -/
namespace DirectedFlowCutGap.MeasuredAutomaticScan

open BinaryArithmetic (Bits)
open MeasuredRescaleWire (unpackPaid unpackPaid_value unpack_fields)
open MeasuredCheckedFactorWire (Output)
open AutomaticBinaryScan (trial)
open RationalCheckedFactorScan (scan)
open MeasuredAutomaticMultiplier (run run_gate run_multiplier run_paid total budget span subBudget)
open MeasuredAutomaticMass (width)
open BinaryEdgeFamilyArithmetic (sumBudget)
open BinaryVertexReductionArithmetic (aggregateWidth)

def solve (source : Bits) : Option Output × ℕ :=
  let input := unpackPaid source
  match input.1 with
  | none => (none,input.2+2)
  | some ⟨n,(A,w)⟩ =>
    let params := run A w
    if 2 ≤ n ∧ params.1.1 = true then
      let found := scan (trial A w params.1.2) n
      (found.1.map (fun pair => ⟨n,pair⟩),input.2+found.2+9+params.2)
    else (some ⟨n,(0,[∅])⟩,input.2+3+params.2)

def parameterCharge (source : Bits) : ℕ :=
  match (unpackPaid source).1 with
  | none => 0
  | some ⟨_,(A,w)⟩ => (run A w).2

theorem solve_eq (source : Bits) :
    solve source = ((AutomaticBinaryScan.solve source).1,
      (AutomaticBinaryScan.solve source).2 + parameterCharge source) := by
  cases parsed : (unpackPaid source).1 with
  | none => simp only [solve,AutomaticBinaryScan.solve,parameterCharge,parsed,Nat.add_zero]
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    simp only [solve,AutomaticBinaryScan.solve,parameterCharge,parsed,run_multiplier,run_gate]
    split <;> rfl

theorem solve_value (source : Bits) :
    (solve source).1 = (AutomaticBinaryScan.solve source).1 := by rw [solve_eq]

open Polynomial in
noncomputable def parameterPolynomial : Polynomial ℕ := total X X

theorem parameter_eval (x : ℕ) : parameterPolynomial.eval x = total x x := by
  simp only [parameterPolynomial,total,MeasuredAutomaticMass.budget,budget,width,span,subBudget,
    sumBudget,aggregateWidth,BinaryRawRational.budget,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one]

theorem parameter_paid (source : Bits) :
    parameterCharge source ≤ parameterPolynomial.eval source.length := by
  rw [parameter_eval]
  cases parsed : (unpackPaid source).1 with
  | none => simp only [parameterCharge,parsed,Nat.zero_le]
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    obtain ⟨dim,fit⟩ := unpack_fields ((unpackPaid_value source).symm.trans parsed)
    simp only [parameterCharge,parsed]
    refine (run_paid A w fit).trans ?_
    unfold total MeasuredAutomaticMass.budget budget
    dsimp only
    unfold subBudget span width sumBudget aggregateWidth BinaryRawRational.budget
    gcongr

end DirectedFlowCutGap.MeasuredAutomaticScan
