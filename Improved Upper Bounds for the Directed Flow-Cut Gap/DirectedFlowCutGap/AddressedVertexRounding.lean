import DirectedFlowCutGap.AddressedIntegerCutoff
import DirectedFlowCutGap.PaidVertexRoundingCost

/-! Run the uniform, weighted, and size reductions with the addressed
cutoff, preserving the returned mask and literal unread tape. -/
namespace DirectedFlowCutGap.AddressedVertexRounding

open BinaryArithmetic EncodedUnitCostReplication Polynomial
open PhysicalCoverAccess (Read)
open PhysicalIntegerRounding (Result)

open PaidVertexRounding (Cutoff)

abbrev Runner := ∀ {n : ℕ}, ChargedVertexModes.Mode → ℕ → Input n → Bits → Read (Result n)

def Runner.Sound (run : Runner) : Prop :=
  ∀ {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits),
    (run mode T D tape).1.map Result.observe=(PaidVertexRounding.runner mode T D tape).1.map Result.observe

def Runner.Accounted (run : Runner) : Prop :=
  ∀ {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits)
    {out : Result n}, (run mode T D tape).1=some out → out.paid ≤ (run mode T D tape).2

def Runner.PolynomialWork (run : Runner) : Prop :=
  ∃ q : Polynomial ℕ, ∀ {n b T y : ℕ},
    n ≤ y → T ≤ y → b ≤ y+1+PhysicalSourceDispatch.instructionPolynomial.eval y →
    ∀ (mode : ChargedVertexModes.Mode) (D : Input n), VertexReductionWidths.InputFits D b → ∀ tape,
      (run mode T D tape).2 ≤ q.eval y

def runWith (cutoff : Cutoff) {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  PaidVertexRounding.runnerUsingWithControl cutoff mode T D tape

def run {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  runWith AddressedIntegerCutoff.runBinary mode T D tape

theorem runWith_observe (cutoff : Cutoff) (sound : Cutoff.Same cutoff GuardedCutoffWork.runBinary) :
    Runner.Sound (runWith cutoff) := by
  intro n mode T D tape
  obtain ⟨fee,_,same⟩ := PaidVertexRounding.runner_control_charge cutoff mode T D tape
  change (PaidVertexRounding.runnerUsingWithControl cutoff mode T D tape).1.map Result.observe = _
  rw [same]
  exact PaidVertexRounding.runnerUsing_observe cutoff GuardedCutoffWork.runBinary sound mode T D tape

theorem resultWith_paid (cutoff : Cutoff) (accounted : Cutoff.Accounted cutoff) :
    Runner.Accounted (runWith cutoff) := by
  intro n mode T D tape out reached
  obtain ⟨fee,_,same⟩ := PaidVertexRounding.runner_control_charge cutoff mode T D tape
  change (PaidVertexRounding.runnerUsingWithControl cutoff mode T D tape).1=some out at reached
  change out.paid ≤ (PaidVertexRounding.runnerUsingWithControl cutoff mode T D tape).2
  rw [same] at reached ⊢
  exact (PaidVertexRounding.runnerUsing_result_paid cutoff accounted mode T D tape reached).trans
    (Nat.le_add_right _ _)

theorem runWith_polynomial (cutoff : Cutoff) (budget : ℕ → ℕ → ℕ → ℕ) (paid : Cutoff.Paid cutoff budget)
    (bounds : ∃ p : Polynomial ℕ, ∀ n L T, budget n L T ≤ p.eval (n+T)) :
    Runner.PolynomialWork (runWith cutoff) := by
  obtain ⟨p,base⟩ := PaidVertexRounding.polynomial_bound_using cutoff budget paid bounds
  refine ⟨p+BinaryUniformChainControl.budget (6*(4*X^2)),?_⟩
  intro n b T y hn ht hb mode D fits tape
  obtain ⟨fee,controlPaid,same⟩ := PaidVertexRounding.runner_control_charge cutoff mode T D tape
  change (PaidVertexRounding.runnerUsingWithControl cutoff mode T D tape).2 ≤ _
  rw [same,eval_add,BinaryUniformChainControl.budget_eval]
  simp only [eval_mul,eval_pow,eval_ofNat,eval_X]
  have size : 6*(4*n^2) ≤ 6*(4*y^2) := by gcongr
  exact Nat.add_le_add (base hn ht hb mode D fits tape)
    (controlPaid.trans (BinaryUniformChainControl.budget_mono size))

theorem run_observe {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    (run mode T D tape).1.map Result.observe = (PaidVertexRounding.runner mode T D tape).1.map Result.observe :=
  runWith_observe AddressedIntegerCutoff.runBinary AddressedIntegerCutoff.binary_value mode T D tape

theorem result_paid {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits)
    {out : Result n} (reached : (run mode T D tape).1=some out) : out.paid ≤ (run mode T D tape).2 :=
  resultWith_paid AddressedIntegerCutoff.runBinary
    (fun trials adj L bits _ found => AddressedIntegerCutoff.result_paid trials adj L bits found) mode T D tape reached

theorem polynomial_bound : ∃ q : Polynomial ℕ, ∀ {n b T y : ℕ},
    n ≤ y → T ≤ y → b ≤ y+1+PhysicalSourceDispatch.instructionPolynomial.eval y →
    ∀ (mode : ChargedVertexModes.Mode) (D : Input n), VertexReductionWidths.InputFits D b → ∀ tape,
      (run mode T D tape).2 ≤ q.eval y :=
  runWith_polynomial AddressedIntegerCutoff.runBinary AddressedIntegerCutoff.budget
    AddressedIntegerCutoff.binary_paid AddressedIntegerCutoff.budget_polynomial

end DirectedFlowCutGap.AddressedVertexRounding
