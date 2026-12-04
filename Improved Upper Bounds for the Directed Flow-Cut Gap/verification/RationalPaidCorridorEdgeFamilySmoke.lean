import DirectedFlowCutGap.RationalPaidCorridorEdgeFamily

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge arcSet)
open RationalPaidCorridorEdgeFamily (residual cuts draw)

private def split : Adjacency 9 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && v == 1) || (u.val ≥ 2 && v.val ≥ 2 && u != v)

private def splitWeights : Weights 9 := Vector.ofFn fun u => Vector.ofFn fun v =>
  if u == 0 && v == 1 then BinaryRational.one
  else if split[u.val][v.val] then ⟨(1 : Nat).bits,(2 : Nat).bits,by decide⟩
  else BinaryRational.zero

private def chain : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]

private def chainWeights : Weights 3 :=
  let zero := BinaryRational.zero
  let heavy : BinaryRational.Fraction := ⟨(15 : Nat).bits,(16 : Nat).bits,by decide⟩
  let light : BinaryRational.Fraction := ⟨(1 : Nat).bits,(16 : Nat).bits,by decide⟩
  #v[#v[zero,heavy,zero],#v[zero,zero,light],#v[zero,zero,zero]]

def main : IO Unit := do
  let bridge : Edge 9 := (0,1)
  unless decide ((arcSet split).card = 43 ∧ arcSet (residual split splitWeights) = ∅ ∧
      cuts split splitWeights = [{bridge}]) do
    throw (IO.userError "the paid corridor should retain only the original demanded arc")
  IO.println "PASS the paid corridor reduced the 43-arc fixture to one cut containing only the original demanded arc"
  let heavy : Edge 3 := (0,1)
  let light : Edge 3 := (1,2)
  unless decide (arcSet (residual chain chainWeights) = {light} ∧ cuts chain chainWeights = [{heavy}]) do
    throw (IO.userError "the residual corridor should drop the path left below the threshold")
  IO.println "PASS paying the heavy part of a two-edge demand leaves the light arc outside the residual family"
  let suffix := [true,true,false]
  let some ((some cut,_),rest,used) := draw split splitWeights 1 (false :: suffix) |
    throw (IO.userError "expected successful singleton draw")
  let some ((none,_),restReject,usedReject) := draw split splitWeights 1 (true :: suffix) |
    throw (IO.userError "expected exact singleton rejection")
  unless decide (cut = {bridge} ∧ rest = suffix ∧ used = 1 ∧ restReject = suffix ∧ usedReject = 1) do
    throw (IO.userError "the paid-corridor sampler changed a literal suffix")
  IO.println "PASS the paid singleton preserves both the one-bit accepted and rejected draw suffixes"
