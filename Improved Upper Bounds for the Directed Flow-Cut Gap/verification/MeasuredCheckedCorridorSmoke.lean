import DirectedFlowCutGap.MeasuredCheckedCorridor

open scoped NNRat
open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalQuadraticCorridorGuard (corridorAdjacency)
open RationalTunableEdgeFamily (processed)
open MeasuredCorridorProposal (checkOn prepare)
open MeasuredCheckedCorridor (Proposal run budget)

private def chain (n : ℕ) : Adjacency n :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def halves : Weights 3 :=
  Vector.replicate 3 (Vector.replicate 3 ⟨[true],[false,true],by decide⟩)

private def unit : Weights 2 := Vector.replicate 2 (Vector.replicate 2 BinaryRational.one)

private def good : Proposal 2 := fun _ => (⟨[],by decide⟩,3)
private def bad : Proposal 2 := fun _ => (⟨[(0,1)],by decide⟩,7)

def main : IO Unit := do
  let pairs := prepare (chain 3) halves
  let c : Edge 3 → ℚ≥0 := fun _ => 1
  let trial := checkOn (chain 3) halves pairs.1 1 c
  let accepted := trial [(0,1)]
  let expensive := trial [(0,1),(1,2)]
  let missing := trial []
  let extraneous := trial [(0,1),(2,0)]
  unless accepted.1 && !expensive.1 && !missing.1 && !extraneous.1 do
    throw (IO.userError "the packed check must separate validity, incidence and exact price")
  unless decide (0 < expensive.2 ∧ expensive.2 ≤ MeasuredCorridorProposal.budget 3 2) do
    throw (IO.userError "the price rejection must carry its measured work")
  IO.println "PASS the measured price check accepts equality and rejects overpayment, missed demands and nonarcs"
  let success := run (chain 2) unit 1 1 good
  let some L := success.1 | throw (IO.userError "a paid unit arc leaves an empty residual cut")
  unless decide (L = RationalQuadraticCorridorFamily.cuts (chain 2) unit 1 1 ∧
      3*L.length < success.2 ∧ success.2 ≤ budget (chain 2) unit 1 1 1 3) do
    throw (IO.userError "accepted measured result or budget mismatch")
  let refused := run (chain 2) unit 1 1 bad
  let B := corridorAdjacency (chain 2) unit 1
  let q := processed 1 unit
  let D := prepare B q
  let price := RationalWeakFamily.penalizedCosts (RationalEdgeDecomposition.originalWeight B q) 5 (fun _ => 1)
  let first := checkOn B q D.1 5 price [(0,1)]
  unless decide (refused.1 = none ∧ refused.2 = D.2+(7+first.2+3)+3 ∧
      refused.2 ≤ budget (chain 2) unit 1 1 1 7) do
    throw (IO.userError "a refused proposal must pay preparation, its fee and exactly one check")
  IO.println "PASS the measured run preserves the family and charges demand preparation and the first refused check"
