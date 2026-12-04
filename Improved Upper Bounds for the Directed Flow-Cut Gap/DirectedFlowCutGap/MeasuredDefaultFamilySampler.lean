import DirectedFlowCutGap.DefaultFamilySampler
import DirectedFlowCutGap.MeasuredFamilySampler

/-! Charge the reached rejection work while retaining the default outcome. -/
namespace DirectedFlowCutGap.MeasuredDefaultFamilySampler

open BinaryArithmetic FiniteDrawTrees
open BitSamplerCoupling (DefaultOutput)

private def choiceBit : FiniteDrawTrees.Tree Bool := .draw 2 (by decide) (fun i => .pure (i.val == 1))

private def literalChoice (n : ℕ) (_ : 0 < n) : StateT EncodedSolverBits.Tape Option (Fin n) :=
  fun (tape,used) => match tape with
  | [] => none
  | bit::rest =>
    if binary : n = 2 then
      some (binary.symm ▸ (if bit then (1 : Fin 2) else 0),(rest,used + 1))
    else none

private theorem choiceBit_executes : execute literalChoice choiceBit = BinaryRandomWordAttempt.literalBit := by
  funext state
  obtain ⟨tape,used⟩ := state
  cases tape with
  | nil => rfl
  | cons bit rest => cases bit <;> rfl

private theorem recordedDraw (bound : Bits) (positive : 0 < value bound) (fuel tape : Bits) :
    EncodedSolverBits.run (BinaryBoundedSampler.draw choiceBit bound positive fuel) tape =
      let actual := BinaryRejectionAttempt.run bound positive fuel tape
      actual.sample.map fun result => (result,(actual.rest,actual.used)) := by
  change (execute literalChoice (BinaryBoundedSampler.draw choiceBit bound positive fuel)).run (tape,0) = _
  rw [BinaryDrawExecutionRefinement.execute_draw,choiceBit_executes,BinaryRejectionAttempt.run_refines]
  simp only [Nat.zero_add]

def draw {A : Type} (xs : List A) (positive : 0 < xs.length) (tape : Bits) :
    Option ((A × Bool) × EncodedSolverBits.Tape) × ℕ :=
  let table := xs.toArray
  let bound := BinaryNaturalView.encode table.size
  let trials := FairBitWords.width xs.length
  let fuel := BinaryNaturalView.encode trials
  let nonempty : 0 < value bound.1 := (BinaryNaturalView.encode_value table.size).symm ▸ positive
  let reached := BinaryRejectionAttempt.run bound.1 nonempty fuel.1 tape
  let picked := reached.sample.map fun sample =>
    let observed := BinaryBoundedSampler.observe sample
    let index := Fin.cast (BinaryNaturalView.encode_value table.size) observed.value
    ((table[index.val]'index.isLt, observed.failed), (reached.rest,reached.used))
  (picked, bound.2+fuel.2+reached.steps+8+BinaryFamilySampler.listCharge table.size+3)

private theorem rejection_cast {A : Type} {m n : ℕ} (same : m = n) (positive : 0 < m)
    (get : Fin n → A) (trials : ℕ) :
    FiniteDrawTrees.map (fun r => (get (Fin.cast same r.value), r.failed)) (LazyFairBitTrees.rejection m positive trials) =
      FiniteDrawTrees.map (fun r => (get r.value, r.failed)) (LazyFairBitTrees.rejection n (same ▸ positive) trials) := by
  subst n
  rfl

theorem draw_eq {A : Type} (xs : List A) (positive : 0 < xs.length) (tape : Bits) :
    (draw xs positive tape).1 = DefaultFamilySampler.draw xs positive tape := by
  let table := xs.toArray
  let bound := (BinaryNaturalView.encode table.size).1
  let trials := FairBitWords.width xs.length
  let fuel := (BinaryNaturalView.encode trials).1
  have size : value bound = xs.length := (BinaryNaturalView.encode_value table.size).trans List.size_toArray
  let nonempty : 0 < value bound := size.symm ▸ positive
  let quotient (r : DefaultOutput (value bound)) := (xs.get (Fin.cast size r.value), r.failed)
  let tree := BinaryBoundedSampler.draw choiceBit bound nonempty fuel
  have reached := recordedDraw bound nonempty fuel tape
  have observed := BinaryDrawTreeExecution.draw_observe bound fuel nonempty
  change FiniteDrawTrees.map BinaryBoundedSampler.observe tree = _ at observed
  have projected := congrArg (FiniteDrawTrees.map quotient) observed
  rw [show value fuel = trials from BinaryNaturalView.encode_value trials] at projected
  have exactTree := (rejection_cast size nonempty xs.get trials)
  calc
    (draw xs positive tape).1 = (EncodedSolverBits.run tree tape).map
        (fun (r, rest) => (quotient (BinaryBoundedSampler.observe r), rest)) := by
      rw [show EncodedSolverBits.run tree tape = _ from reached]
      simp only [draw, Option.map_map, Function.comp_def, quotient, table, bound, fuel, trials]
      rfl
    _ = EncodedSolverBits.run (FiniteDrawTrees.map quotient (FiniteDrawTrees.map BinaryBoundedSampler.observe tree)) tape := by
      simp only [EncodedSolverBits.run_map, Option.map_map, Function.comp_def]
    _ = DefaultFamilySampler.draw xs positive tape := by
      rw [show FiniteDrawTrees.map quotient (FiniteDrawTrees.map BinaryBoundedSampler.observe tree) = _ from projected,
        show FiniteDrawTrees.map quotient (LazyFairBitTrees.rejection (value bound) nonempty trials) = _ from exactTree]
      rfl

theorem draw_paid {A : Type} (xs : List A) (positive : 0 < xs.length) (tape : Bits) :
    (draw xs positive tape).2 ≤ BinaryFamilySampler.budget xs.length (FairBitWords.width xs.length) +
      BinaryFamilySampler.listCharge xs.length + 3 := by
  have paid := MeasuredFamilySampler.draw_paid xs (FairBitWords.width xs.length) tape
  have same : (draw xs positive tape).2 =
      (MeasuredFamilySampler.draw xs (FairBitWords.width xs.length) tape).2 + 3 := by
    unfold draw MeasuredFamilySampler.draw
    dsimp only
    rw [dite_eq_left (show 0 < xs.toArray.size from positive)]
  rw [same]
  exact Nat.add_le_add_right paid 3

end DirectedFlowCutGap.MeasuredDefaultFamilySampler
