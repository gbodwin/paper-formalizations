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
open MeasuredDirectDemandMask (forced forced_value forcedBudget forced_paid)
open MeasuredDirectDemandClosure (checks checks_value checksBudget checks_paid)
open Polynomial

def select {n : Nat} (A : Adjacency n) (D : List (Edge n)) : Read (PairFlags n) :=
  let mask := forced A D
  let check := checks A D mask.1
  (if check.1 then some mask.1 else none,mask.2+check.2+4)

theorem select_value {n : Nat} (A : Adjacency n) (D : List (Edge n)) :
    (select A D).1 = (DirectDemandCut.select A D).map DirectDemandWire.mask := by
  unfold select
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

def run (source tape : Bits) : Read Bits :=
  let parsed := ChargedSourceAssembly.edge source
  match parsed.1 with
  | none => (none,parsed.2+4)
  | some ⟨n,D⟩ =>
    let result := select D.adjacency D.demands
    match result.1 with
    | none => (none,parsed.2+result.2+8)
    | some mask =>
      let frame := MeasuredPairedOutputCodec.edge ⟨n,.cut mask,tape⟩
      (some frame.1,parsed.2+result.2+frame.2+8)

theorem run_value (source tape : Bits) : (run source tape).1 = DirectDemandWire.run source tape := by
  unfold run DirectDemandWire.run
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

def budget {R : Type*} [Semiring R] (size : R) : R :=
  forcedBudget size size+checksBudget size size+MeasuredPairedOutputCodec.budget size+12

private theorem forcedBudget_mono {n d size : Nat} (vertices : n ≤ size) (demands : d ≤ size) :
    forcedBudget n d ≤ forcedBudget size size := by
  unfold forcedBudget MeasuredDirectDemandMask.tableBudget MeasuredDirectDemandMask.comparisonCap
    BinaryArrayBatch.childCeiling
  gcongr

private theorem checksBudget_mono {n d size : Nat} (vertices : n ≤ size) (demands : d ≤ size) :
    checksBudget n d ≤ checksBudget size size := by
  have close := ClosedShortcutMatrix.budget_mono vertices
  unfold checksBudget MeasuredDirectDemandMask.tableBudget MeasuredDirectDemandMask.comparisonCap
    ClosedBooleanMatrix.encodeBudget ClosedBooleanMatrix.readBudget BinaryArrayBatch.childCeiling
  gcongr

theorem budget_eval (size : Polynomial Nat) (x : Nat) : (budget size).eval x = budget (size.eval x) := by
  simp only [budget,forcedBudget,checksBudget,MeasuredDirectDemandMask.tableBudget,
    MeasuredDirectDemandMask.comparisonCap,BinaryArrayBatch.childCeiling,
    ClosedShortcutMatrix.budget_eval,ClosedBooleanMatrix.encodeBudget,
    ClosedBooleanMatrix.readBudget,MeasuredPairedOutputCodec.budget_eval,
    eval_add,eval_mul,eval_pow,eval_zero,eval_one,eval_ofNat]

theorem run_paid (source tape : Bits) :
    (run source tape).2 ≤ (ChargedSourceAssembly.parsePolynomial + budget X).eval source.length := by
  simp only [eval_add,budget_eval,eval_X,ChargedSourceAssembly.parsePolynomial_eval]
  have parser := ChargedSourceAssembly.edge_paid source
  unfold run
  dsimp only
  generalize h : (ChargedSourceAssembly.edge source).1 = parsed
  cases parsed with
  | none =>
    dsimp only
    unfold budget
    omega
  | some data =>
    obtain ⟨n,D⟩ := data
    obtain ⟨vertices,demands,_⟩ := ChargedSourceAssembly.edge_dimensions h
    have mask := (forced_paid D.adjacency D.demands).trans (forcedBudget_mono vertices demands)
    have guard := (checks_paid D.adjacency D.demands (forced D.adjacency D.demands).1).trans
      (checksBudget_mono vertices demands)
    dsimp only
    cases accepted : (select D.adjacency D.demands).1 with
    | none =>
      dsimp only
      unfold budget select
      dsimp only
      omega
    | some selected =>
      have frame := (MeasuredPairedOutputCodec.edge_paid ⟨n,.cut selected,tape⟩).trans
        (MeasuredPairedOutputCodec.budget_mono vertices)
      dsimp only
      unfold budget select
      dsimp only
      omega

end DirectedFlowCutGap.MeasuredDirectDemandWire
