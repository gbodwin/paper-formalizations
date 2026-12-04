import DirectedFlowCutGap.RationalCorridorEdgeFamily

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge arcSet)
open RationalCorridorEdgeFamily (restricted family draw)
open scoped NNRat

private def split : Adjacency 9 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && v == 1) || (u.val ≥ 2 && v.val ≥ 2 && u != v)

private def splitWeights : Weights 9 := Vector.ofFn fun u => Vector.ofFn fun v =>
  if u == 0 && v == 1 then BinaryRational.one
  else if split[u.val][v.val] then ⟨(1 : Nat).bits,(2 : Nat).bits,by decide⟩
  else BinaryRational.zero

private def loops : Adjacency 3 := Vector.ofFn fun u => Vector.ofFn fun v => u == v
private def loopWeights : Weights 3 := Vector.replicate 3 (Vector.replicate 3 BinaryRational.one)

def main : IO Unit := do
  let H := restricted split splitWeights
  let result := (family split splitWeights).cuts
  let edge : Edge 9 := (0,1)
  let original := RationalEdgeDecomposition.originalTotal split splitWeights
  let kept := RationalEdgeDecomposition.originalTotal H splitWeights
  unless decide ((arcSet split).card = 43 ∧ arcSet H = {edge} ∧ original = 22 ∧ kept = 1 ∧
      RationalPositiveArcEdgeFamily.count H splitWeights = 1 ∧
      RationalDerivedEdgeFamily.factor H splitWeights = 1 ∧ result.length = 17 ∧
      result.all (fun X => decide (X = {edge})) = true) do
    throw (IO.userError "expected the exact restricted factor and 17 original cuts")
  IO.println "PASS from 43 actual arcs at original weight 22, the one-arc corridor produced 17 valid original cuts"
  let tape := List.replicate (FairBitWords.width result.length) false ++ [true,false,true]
  let some ((some cut,_),rest,used) := draw split splitWeights 1 tape |
    throw (IO.userError "expected a successful bounded draw from the original-cut family")
  unless decide (cut = {edge} ∧ used = 5 ∧ rest = tape.drop used ∧ rest = [true,false,true]) do
    throw (IO.userError "the original-cut draw changed the result or the unread tape")
  IO.println "PASS the corridor draw returned the original arc using five bits and preserving the three unread bits"
  let suffix := [true,false,true]
  let loopResult := (family loops loopWeights).cuts
  let some ((some cut,_),rest,used) := draw loops loopWeights 1 (false :: suffix) |
    throw (IO.userError "expected the singleton empty family when there are no realized demands")
  unless decide (loopResult = [∅] ∧ cut = ∅ ∧ used = 1 ∧ rest = suffix) do
    throw (IO.userError "the zero restricted factor changed the singleton cut or tape")
  let some ((none,_),refusalRest,refusalUsed) := draw loops loopWeights 1 (true :: suffix) |
    throw (IO.userError "a one-bit rejected singleton draw should return its exact failure frame")
  unless decide (refusalUsed = 1 ∧ refusalRest = suffix) do
    throw (IO.userError "the singleton rejection changed the unread tape")
  IO.println "PASS the zero-factor corridor gives the empty cut, preserving both singleton acceptance and rejection suffixes"
