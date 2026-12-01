import DirectedFlowCutGap.BinaryBudgetExpression
import DirectedFlowCutGap.BinaryInputBudgets
import DirectedFlowCutGap.PhysicalSourceDispatch

/-! Compute an instruction allowance from the actual serialized input.
The fixed polynomial is evaluated on literal binary words. -/
namespace DirectedFlowCutGap.CheckedFuelWords

open BinaryArithmetic BinaryBudgetExpression Polynomial

private def coefficients : List Nat :=
  [158836972, 83767673029, 792521540042, 20368860596477, 223956600367854, 1440824458922991,
   6713751249663725, 25005027356249296, 77510737470540064, 203535186330542460,
   457760948969255328, 886900344087723360, 1477276770615542016, 2094995548212130176,
   2493362359078493184, 2450106546439382016, 1953391708367241216, 1238612891696332800,
   608993368119705600, 224017368485068800, 58313966144716800, 9744371888947200,
   848701056614400, 18498768076800]

private def horner : List Nat → Expr
  | [] => .literal []
  | coefficient::rest =>
    .plus (.literal coefficient.bits) (.times (.input 0) (horner rest))

private def number (x : Nat) : List Nat → Nat
  | [] => 0
  | coefficient::rest => coefficient+x*number x rest

private theorem horner_value (x : Nat) (terms : List Nat) :
    denote (fun _ => x) (horner terms) = number x terms := by
  induction terms with
  | nil => rfl
  | cons coefficient rest ih =>
    simp only [horner, number, denote, value_bits, ih]

private def expression : Expr := horner coefficients

set_option maxHeartbeats 2500000 in
theorem expression_value (x : Nat) :
    denote (fun _ => x) expression = (PhysicalSourceDispatch.instructionPolynomial+1).eval x := by
  unfold expression
  rw [horner_value]
  simp only [number, coefficients,
      PhysicalSourceDispatch.instructionPolynomial,
      FinalDispatchEnvelope.instructionPolynomial,
      SourcePackingPolynomial.poly_RowVertices_instructionBound,
      FinalDispatchEnvelope.dispatchPolynomial,
      FinalDispatchEnvelope.emptyPolynomial,
      FinalDispatchEnvelope.avoidingPolynomial,
      SourcePackingPolynomial.poly_GraphRecoveryController_instructionBound,
      SourcePackingPolynomial.poly_GraphDiscoveryProgram_discoveryBudget,
      SourcePackingPolynomial.poly_GraphDiscoveryProgram_discoveryWidth,
      SourcePackingPolynomial.poly_GraphDiscoveryProgram_roundWidth,
      SourcePackingPolynomial.poly_GraphDiscoveryProgram_roundBudget,
      SourcePackingPolynomial.poly_GraphDiscoveryProgram_passBudget,
      SourcePackingPolynomial.poly_GraphRelaxationProgram_instructionBound,
      SourcePackingPolynomial.poly_GraphRelaxationProgram_perEntryBound,
      SourcePackingPolynomial.poly_GraphDiscoveryProgram_lookupBudget,
      SourcePackingPolynomial.poly_CostedSupportProgram_recoveryCap,
      SourcePackingPolynomial.poly_SupportRecoveryProgram_searchCap,
      SourcePackingPolynomial.poly_SupportRecoveryProgram_scanCap,
      SourcePackingPolynomial.poly_MaterializedPathSum_instructionBound,
      SourcePackingPolynomial.poly_CanonicalRationalSum_instructionBound,
      GridFamilyEnvelope.minimumPolynomial,
      GridFamilyEnvelope.instructionPolynomial,
      GridFamilyEnvelope.prefixPolynomial,
      GridFamilyEnvelope.guessPolynomial,
      GridFamilyEnvelope.wordPolynomial,
      SourcePackingPolynomial.poly_EnumeratedPacking_instructionBound,
      SourcePackingPolynomial.poly_PreparedPacking_instructionBound,
      SourcePackingPolynomial.poly_PackingComplete_instructionBound,
      SourcePackingPolynomial.poly_PackingParameters_instructionBound,
      SourcePackingPolynomial.poly_PackingComplete_parameterWidth,
      SourcePackingPolynomial.poly_PackingRun_instructionBound,
      SourcePackingPolynomial.poly_PackingStart_instructionBound,
      SourcePackingPolynomial.poly_ScalarQuotientRow_instructionBound,
      SourcePackingPolynomial.poly_PackingStart_initialWidth,
      SourcePackingPolynomial.poly_GraphOracleMachine_instructionBound,
      SourcePackingPolynomial.poly_DemandCollection_instructionBound,
      SourcePackingPolynomial.poly_OracleMask_instructionBound,
      SourcePackingPolynomial.poly_CapacityBottleneck_instructionBound,
      SourcePackingPolynomial.poly_NormalizedRow_instructionBound,
      SourcePackingPolynomial.poly_NormalizedRow_scalarWidth,
      SourcePackingPolynomial.poly_PackingStart_bestWidth,
      SourcePackingPolynomial.poly_ObjectiveRow_instructionBound,
      SourcePackingPolynomial.poly_ObjectiveProductList_instructionBound,
      SourcePackingPolynomial.poly_PackingRun_startWidth,
      SourcePackingPolynomial.poly_PackingGuard_objectiveWidth,
      SourcePackingPolynomial.poly_PackingIteration_instructionBound,
      SourcePackingPolynomial.poly_PackingIteration_commonWidth,
      SourcePackingPolynomial.poly_PackingIteration_smallWidth,
      SourcePackingPolynomial.poly_AdaptivePackingState_normalizedWidth,
      SourcePackingPolynomial.poly_AdaptivePackingState_instructionBound,
      SourcePackingPolynomial.poly_PackingGuard_instructionBound,
      SourcePackingPolynomial.poly_PackingUpdateRow_instructionBound,
      SourcePackingPolynomial.poly_PackingEntry_instructionBound,
      SourcePackingPolynomial.poly_PackingLoadRow_instructionBound,
      SourcePackingPolynomial.poly_PackingLoadRow_entryBound,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
  ring

def make (source : Bits) : Bits × Nat :=
  let length := BinaryInputBudgets.lengthWord source
  let evaluated := evaluate (fun _ => length.1) expression
  (evaluated.1,length.2+evaluated.2)

theorem make_value (source : Bits) :
    value (make source).1 = (PhysicalSourceDispatch.instructionPolynomial+1).eval source.length := by
  unfold make
  rw [evaluate_value]
  simp only [(BinaryInputBudgets.lengthWord_spec source).1]
  exact expression_value source.length

theorem make_enough {n : Nat} (D : BinaryFractionalGuesses.Input n) :
    PhysicalSourceDispatch.steps D+1 ≤ value (make (PhysicalSourceDispatch.input D)).1 := by
  rw [make_value, Polynomial.eval_add, Polynomial.eval_one]
  exact Nat.add_le_add_right (PhysicalSourceDispatch.steps_polynomial D) 1

def budget (L : Nat) : Nat := 12*(L+1)^2+costCoefficient expression*(L+1)^2

theorem make_work (source : Bits) : (make source).2 ≤ budget source.length := by
  have length := BinaryInputBudgets.lengthWord_spec source
  have evaluated := evaluate_bounds (fun _ => (BinaryInputBudgets.lengthWord source).1) expression
    source.length (fun _ => length.2.1)
  exact Nat.add_le_add length.2.2 evaluated.2

def widthFactor : Nat := widthCoefficient expression

def workFactor : Nat := costCoefficient expression

theorem make_width (source : Bits) : (make source).1.length ≤ widthFactor*(source.length+1) := by
  have bound := evaluate_bounds (fun _ => (BinaryInputBudgets.lengthWord source).1) expression
    source.length (fun _ => (BinaryInputBudgets.lengthWord_spec source).2.1)
  exact bound.1

theorem budget_factor (size : Nat) : budget size = (12+workFactor)*(size+1)^2 := by
  simp only [budget, workFactor, Nat.add_mul]

end DirectedFlowCutGap.CheckedFuelWords
