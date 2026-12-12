import DirectedFlowCutGap.FusedFamilyTrace

/-! Compare the observable payload and tape to the original finite draw.
The raw run may pad a request on empty input. The guarded projection rejects
exactly when the original draw would run out of tape. -/
namespace DirectedFlowCutGap.FusedFamilySemantics
open BinaryArithmetic
open FusedFamilyRejection (result)
open PhysicalBoundedDrawProgram (outcome)
open DefaultDrawProjection (Result)
open EncodedSolverBits (run)

def project (r : Result Bits) : Bits × Bits := (r.1.1,r.2.1)

def expected (xs : List Bits) (tape : Bits) : Option (Bits × Bits) :=
  let got := result xs.length tape
  if got.requests.length ≤ tape.length then
    xs[value got.index]?.map (fun x => (x,got.suffix))
  else none

theorem checked {n : ℕ} (pos : 0 < n) (b tape : Bits) (eq : value b = n)
    (width : b.length = n.size) :
    (run (LazyFairBitTrees.rejection n pos n.size) tape).map (fun r => (r.1.value.val,r.2.1)) =
      let got := outcome b n.size tape
      if got.requests.length ≤ tape.length then some (value got.index,got.suffix) else none := by
  subst n
  rw [PhysicalBoundedDrawExecution.run_rejection b _ _ (width.trans (BinaryBoundedSampler.size_eq_width pos))]
  simp only [PhysicalBoundedDrawExecution.checkedFrom,PhysicalBoundedDrawExecution.observe]
  split <;> rfl

def atIndex (xs : List Bits) (r : ℕ × Bits) := xs[r.1]?.map (fun x => (x,r.2))

theorem draw_eq (xs : List Bits) (positive : 0 < xs.length) (tape : Bits) :
    (MeasuredDefaultFamilySampler.draw xs positive tape).1.map project = expected xs tape := by
  rw [MeasuredDefaultFamilySampler.draw_eq,DefaultFamilySampler.draw,DefaultFamilySampler.choose,
    EncodedSolverBits.run_map,← BinaryBoundedSampler.size_eq_width positive]
  let runDraw := run (LazyFairBitTrees.rejection xs.length positive xs.length.size) tape
  have old :
      (runDraw.map (fun r => ((xs.get r.1.value,r.1.failed),r.2))).map project =
      (runDraw.map (fun r => (r.1.value.val,r.2.1))).bind (atIndex xs) := by
    cases runDraw with
    | none => rfl
    | some r => simp only [Option.map_some,Option.bind_some,atIndex,List.getElem?_eq_getElem r.1.value.isLt]; rfl
  rw [old]
  unfold runDraw
  rw [checked positive xs.length.bits tape (value_bits _) (Nat.size_eq_bits_len _)]
  unfold expected result
  dsimp only
  split <;> rfl

end DirectedFlowCutGap.FusedFamilySemantics
