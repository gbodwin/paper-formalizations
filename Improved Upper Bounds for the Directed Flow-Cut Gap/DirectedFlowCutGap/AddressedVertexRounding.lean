import DirectedFlowCutGap.AddressedIntegerCutoff
import DirectedFlowCutGap.PaidVertexRoundingCost

/-! Run the uniform, weighted, and size reductions with the addressed
cutoff, preserving the returned mask and literal unread tape. -/
namespace DirectedFlowCutGap.AddressedVertexRounding

open BinaryArithmetic EncodedUnitCostReplication Polynomial
open PhysicalCoverAccess (Read)
open PhysicalIntegerRounding (Result)

open PaidVertexRounding (Cutoff UniformChainBuilder)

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

def runWithBuilder (makeChain : UniformChainBuilder) (cutoff : Cutoff) {n : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  PaidVertexRounding.runnerUsingWithBuilder makeChain cutoff mode T D tape

def runWith (cutoff : Cutoff) {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  runWithBuilder BinaryUniformChainControl.materialize cutoff mode T D tape

def run {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  runWith AddressedIntegerCutoff.runBinary mode T D tape

theorem runWithBuilder_observe (makeChain : UniformChainBuilder) (builderBudget : ℕ → ℕ)
    (builderSound : UniformChainBuilder.Sound makeChain) (builderPaid : UniformChainBuilder.Paid makeChain builderBudget)
    (monotone : Monotone builderBudget)
    (cutoff : Cutoff) (sound : Cutoff.Same cutoff GuardedCutoffWork.runBinary) :
    Runner.Sound (runWithBuilder makeChain cutoff) := by
  intro n mode T D tape
  obtain ⟨fee,_,same⟩ := PaidVertexRounding.runner_builder_charge makeChain builderBudget builderSound builderPaid monotone cutoff mode T D tape
  change (PaidVertexRounding.runnerUsingWithBuilder makeChain cutoff mode T D tape).1.map Result.observe = _
  rw [same]
  exact PaidVertexRounding.runnerUsing_observe cutoff GuardedCutoffWork.runBinary sound mode T D tape

theorem resultWithBuilder_paid (makeChain : UniformChainBuilder) (builderBudget : ℕ → ℕ)
    (builderSound : UniformChainBuilder.Sound makeChain) (builderPaid : UniformChainBuilder.Paid makeChain builderBudget)
    (monotone : Monotone builderBudget)
    (cutoff : Cutoff) (accounted : Cutoff.Accounted cutoff) :
    Runner.Accounted (runWithBuilder makeChain cutoff) := by
  intro n mode T D tape out reached
  obtain ⟨fee,_,same⟩ := PaidVertexRounding.runner_builder_charge makeChain builderBudget builderSound builderPaid monotone cutoff mode T D tape
  change (PaidVertexRounding.runnerUsingWithBuilder makeChain cutoff mode T D tape).1=some out at reached
  change out.paid ≤ (PaidVertexRounding.runnerUsingWithBuilder makeChain cutoff mode T D tape).2
  rw [same] at reached ⊢
  exact (PaidVertexRounding.runnerUsing_result_paid cutoff accounted mode T D tape reached).trans
    (Nat.le_add_right _ _)

theorem runWithBuilder_polynomial (makeChain : UniformChainBuilder) (builderBudget : ℕ → ℕ)
    (builderSound : UniformChainBuilder.Sound makeChain) (builderPaid : UniformChainBuilder.Paid makeChain builderBudget)
    (monotone : Monotone builderBudget)
    (builderPolynomial : Polynomial ℕ) (builderEval : ∀ x, builderPolynomial.eval x=builderBudget x)
    (cutoff : Cutoff) (budget : ℕ → ℕ → ℕ → ℕ) (paid : Cutoff.Paid cutoff budget)
    (bounds : ∃ p : Polynomial ℕ, ∀ n L T, budget n L T ≤ p.eval (n+T)) :
    Runner.PolynomialWork (runWithBuilder makeChain cutoff) := by
  obtain ⟨p,base⟩ := PaidVertexRounding.polynomial_bound_using cutoff budget paid bounds
  refine ⟨p+builderPolynomial.comp (6*(4*X^2)),?_⟩
  intro n b T y hn ht hb mode D fits tape
  obtain ⟨fee,controlPaid,same⟩ := PaidVertexRounding.runner_builder_charge makeChain builderBudget builderSound builderPaid monotone cutoff mode T D tape
  change (PaidVertexRounding.runnerUsingWithBuilder makeChain cutoff mode T D tape).2 ≤ _
  rw [same,eval_add,eval_comp,builderEval]
  simp only [eval_mul,eval_pow,eval_ofNat,eval_X]
  have size : 6*(4*n^2) ≤ 6*(4*y^2) := by gcongr
  exact Nat.add_le_add (base hn ht hb mode D fits tape)
    (controlPaid.trans (monotone size))

theorem runWith_observe (cutoff : Cutoff) (sound : Cutoff.Same cutoff GuardedCutoffWork.runBinary) :
    Runner.Sound (runWith cutoff) :=
  runWithBuilder_observe BinaryUniformChainControl.materialize BinaryUniformChainControl.budget
    BinaryUniformChainControl.materialize_value BinaryUniformChainControl.materialize_paid
    (fun _ _ le => BinaryUniformChainControl.budget_mono le) cutoff sound

theorem resultWith_paid (cutoff : Cutoff) (accounted : Cutoff.Accounted cutoff) :
    Runner.Accounted (runWith cutoff) :=
  resultWithBuilder_paid BinaryUniformChainControl.materialize BinaryUniformChainControl.budget
    BinaryUniformChainControl.materialize_value BinaryUniformChainControl.materialize_paid
    (fun _ _ le => BinaryUniformChainControl.budget_mono le) cutoff accounted

theorem runWith_polynomial (cutoff : Cutoff) (budget : ℕ → ℕ → ℕ → ℕ) (paid : Cutoff.Paid cutoff budget)
    (bounds : ∃ p : Polynomial ℕ, ∀ n L T, budget n L T ≤ p.eval (n+T)) :
    Runner.PolynomialWork (runWith cutoff) :=
  runWithBuilder_polynomial BinaryUniformChainControl.materialize BinaryUniformChainControl.budget
    BinaryUniformChainControl.materialize_value BinaryUniformChainControl.materialize_paid
    (fun _ _ le => BinaryUniformChainControl.budget_mono le) (BinaryUniformChainControl.budget X)
    (fun x => by rw [BinaryUniformChainControl.budget_eval,eval_X]) cutoff budget paid bounds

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
