import DirectedFlowCutGap.MeasuredDirectDemandClosure
import DirectedFlowCutGap.ChargedSourceAssembly

/-! Compose the charged original-source parser, measured direct-demand
selector and measured cut frame. The unread tape is reused as the suffix. -/
namespace DirectedFlowCutGap.MeasuredDirectDemandWire

open BinaryArithmetic (Bits)
open PhysicalCoverAccess (Read)
open RationalExactEdgeOracle (Edge)
open RetainedGridState (PairFlags)
open BinaryFractionalWalkOracle (Adjacency)
open MeasuredDirectDemandMask (forced forced_value forcedBudget forced_paid
  packed packed_value packedBudget packed_paid)
open MeasuredDirectDemandClosure (checks checks_value checksBudget checksBudget_eval checksBudget_mono
  checks_paid packedChecks packedChecks_value packedChecksBudget packedChecksBudget_eval
  packedChecksBudget_mono packedChecks_paid)
open Polynomial

private def selectFrom {n : Nat} (mask : PairFlags n × Nat)
    (probe : PairFlags n → Bool × Nat) : Read (PairFlags n) :=
  let check := probe mask.1
  (if check.1 then some mask.1 else none,mask.2+check.2+4)

def select {n : Nat} (A : Adjacency n) (D : List (Edge n)) : Read (PairFlags n) :=
  selectFrom (forced A D) (checks A D)

def packedSelect {n : Nat} (A : Adjacency n) (D : List (Edge n)) : Read (PairFlags n) :=
  selectFrom (packed A D) (packedChecks A D)

theorem packedSelect_value {n : Nat} (A : Adjacency n) (D : List (Edge n)) :
    (packedSelect A D).1 = (select A D).1 := by
  simp only [packedSelect,select,selectFrom,packed_value,packedChecks_value]

theorem select_value {n : Nat} (A : Adjacency n) (D : List (Edge n)) :
    (select A D).1 = (DirectDemandCut.select A D).map DirectDemandWire.mask := by
  unfold select selectFrom
  dsimp only
  rw [forced_value]
  let X := DirectDemandCut.forced A D
  change (if (checks A D (DirectDemandWire.mask X)).1 then some (DirectDemandWire.mask X) else none) = _
  by_cases accepted : (checks A D (DirectDemandWire.mask X)).1 = true
  · have selected := (DirectDemandCut.select_some_iff A D X).mpr
      ⟨rfl,(checks_value A D X).mp accepted⟩
    simp only [accepted,ite_true,selected,Option.map_some]
  · have declined : DirectDemandCut.select A D = none := by
      cases h : DirectDemandCut.select A D with
      | none => rfl
      | some cut =>
        obtain ⟨rfl,valid⟩ := (DirectDemandCut.select_some_iff A D cut).mp h
        exact False.elim (accepted ((checks_value A D X).mpr valid))
    simp only [ite_eq_right accepted,declined,Option.map_none]

private def runFrom
    (prepare : ∀ {n : Nat}, Adjacency n → List (Edge n) → Read (PairFlags n))
    (source tape : Bits) : Read Bits :=
  let parsed := ChargedSourceAssembly.edge source
  match parsed.1 with
  | none => (none,parsed.2+4)
  | some ⟨n,D⟩ =>
    let result := prepare D.adjacency D.demands
    match result.1 with
    | none => (none,parsed.2+result.2+8)
    | some mask =>
      let frame := MeasuredPairedOutputCodec.edge ⟨n,.cut mask,tape⟩
      (some frame.1,parsed.2+result.2+frame.2+8)

def run (source tape : Bits) : Read Bits :=
  runFrom select source tape

def packedRun (source tape : Bits) : Read Bits :=
  runFrom packedSelect source tape

theorem packedRun_matches (source tape : Bits) :
    (packedRun source tape).1 = (run source tape).1 := by
  unfold packedRun run runFrom
  dsimp only
  cases (ChargedSourceAssembly.edge source).1 with
  | none => rfl
  | some data =>
    obtain ⟨n,D⟩ := data
    dsimp only
    rw [packedSelect_value]
    cases (select D.adjacency D.demands).1 <;> rfl

theorem run_value (source tape : Bits) : (run source tape).1 = DirectDemandWire.run source tape := by
  unfold run runFrom DirectDemandWire.run
  dsimp only
  rw [ChargedSourceAssembly.edge_value]
  cases parsed : EncodedEdgeInput.parse source with
  | none => rfl
  | some data =>
    obtain ⟨n,D⟩ := data
    dsimp only
    rw [select_value]
    change _ = (DirectDemandCut.select D.adjacency D.demands).bind (fun X =>
      some (MeasuredPairedOutputCodec.edge ⟨n,.cut (DirectDemandWire.mask X),tape⟩).1)
    cases DirectDemandCut.select D.adjacency D.demands <;> rfl

theorem packedRun_value (source tape : Bits) :
    (packedRun source tape).1 = DirectDemandWire.run source tape :=
  (packedRun_matches source tape).trans (run_value source tape)

def budget {R : Type*} [Semiring R] (size : R) : R :=
  forcedBudget size size+checksBudget size size+MeasuredPairedOutputCodec.budget size+12

private theorem forcedBudget_mono {n d size : Nat} (vertices : n ≤ size) (demands : d ≤ size) :
    forcedBudget n d ≤ forcedBudget size size := by
  unfold forcedBudget MeasuredDirectDemandMask.tableBudget MeasuredDirectDemandMask.comparisonCap
    BinaryArrayBatch.childCeiling
  gcongr

def packedBudgetForInput {R : Type*} [Semiring R] (size : R) : R :=
  packedBudget size size+packedChecksBudget size size+MeasuredPairedOutputCodec.budget size+12

private theorem packedBudget_mono {n d size : Nat} (vertices : n ≤ size) (demands : d ≤ size) :
    packedBudget n d ≤ packedBudget size size := by
  have stored := AddressedClosedBooleanMatrix.packBudget_mono vertices
  have lookup := AddressedClosedBooleanMatrix.readBudget_mono vertices
  unfold packedBudget MeasuredDirectDemandMask.tableBudget MeasuredDirectDemandMask.comparisonCap
    BinaryArrayBatch.childCeiling
  gcongr

theorem budget_eval (size : Polynomial Nat) (x : Nat) : (budget size).eval x = budget (size.eval x) := by
  simp only [budget,forcedBudget,checksBudget_eval,MeasuredDirectDemandMask.tableBudget,
    MeasuredDirectDemandMask.comparisonCap,BinaryArrayBatch.childCeiling,
    MeasuredPairedOutputCodec.budget_eval,eval_add,eval_mul,eval_pow,eval_zero,eval_one,eval_ofNat]

theorem packedBudgetForInput_eval (size : Polynomial Nat) (x : Nat) :
    (packedBudgetForInput size).eval x = packedBudgetForInput (size.eval x) := by
  simp only [packedBudgetForInput,packedBudget,packedChecksBudget_eval,
    MeasuredDirectDemandMask.tableBudget,MeasuredDirectDemandMask.comparisonCap,
    AddressedClosedBooleanMatrix.packBudget_eval,AddressedClosedBooleanMatrix.readBudget_eval,
    BinaryArrayBatch.childCeiling,
    MeasuredPairedOutputCodec.budget_eval,eval_add,eval_mul,eval_pow,eval_zero,eval_one,eval_ofNat]

private theorem runFrom_paid
    (prepare : ∀ {n : Nat}, Adjacency n → List (Edge n) → Read (PairFlags n))
    (source tape : Bits) (cap : Nat)
    (preparePaid : ∀ {n : Nat} (A : Adjacency n) (D : List (Edge n)),
      n ≤ source.length → D.length ≤ source.length → (prepare A D).2 ≤ cap+4) :
    (runFrom prepare source tape).2 ≤
      ChargedSourceAssembly.parsePolynomial.eval source.length+
        cap+MeasuredPairedOutputCodec.budget source.length+12 := by
  have parser := ChargedSourceAssembly.edge_paid source
  rw [ChargedSourceAssembly.parsePolynomial_eval]
  unfold runFrom
  dsimp only
  generalize h : (ChargedSourceAssembly.edge source).1 = parsed
  cases parsed with
  | none => dsimp only; omega
  | some data =>
    obtain ⟨n,D⟩ := data
    obtain ⟨vertices,demands,_⟩ := ChargedSourceAssembly.edge_dimensions h
    have guard := preparePaid D.adjacency D.demands vertices demands
    dsimp only
    cases accepted : (prepare D.adjacency D.demands).1 with
    | none => dsimp only; omega
    | some selected =>
      have frame := (MeasuredPairedOutputCodec.edge_paid ⟨n,.cut selected,tape⟩).trans
        (MeasuredPairedOutputCodec.budget_mono vertices)
      dsimp only
      omega

theorem run_paid (source tape : Bits) :
    (run source tape).2 ≤ (ChargedSourceAssembly.parsePolynomial + budget X).eval source.length := by
  simp only [run,eval_add,budget_eval,eval_X]
  unfold budget
  have paid := runFrom_paid (@select) source tape
    (forcedBudget source.length source.length+checksBudget source.length source.length) (by
      intro n A D vertices demands
      unfold select selectFrom
      dsimp only
      have mask := (forced_paid A D).trans (forcedBudget_mono vertices demands)
      have guard := (checks_paid A D (forced A D).1).trans (checksBudget_mono vertices demands)
      omega)
  omega

theorem packedRun_paid (source tape : Bits) :
    (packedRun source tape).2 ≤
      (ChargedSourceAssembly.parsePolynomial + packedBudgetForInput X).eval source.length := by
  simp only [packedRun,eval_add,packedBudgetForInput_eval,eval_X]
  unfold packedBudgetForInput
  have paid := runFrom_paid (@packedSelect) source tape
    (packedBudget source.length source.length+packedChecksBudget source.length source.length) (by
      intro n A D vertices demands
      unfold packedSelect selectFrom
      dsimp only
      have mask := (packed_paid A D).trans (packedBudget_mono vertices demands)
      have guard := (packedChecks_paid A D (packed A D).1).trans
        (packedChecksBudget_mono vertices demands)
      omega)
  omega

end DirectedFlowCutGap.MeasuredDirectDemandWire
