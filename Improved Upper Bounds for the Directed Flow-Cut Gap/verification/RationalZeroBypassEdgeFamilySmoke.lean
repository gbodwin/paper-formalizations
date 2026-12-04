import DirectedFlowCutGap.RationalZeroBypassEdgeFamily

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (Edge arcSet)
open RationalZeroClasses (pruneBypass)
open RationalZeroBypassEdgeFamily (cuts draw exactFactor)

private def dense : Adjacency 8 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u.val < v.val && v.val < 7) || (u == 6 && v == 7)

private def half : BinaryRational.Fraction := ⟨(1 : Nat).bits,(2 : Nat).bits,by decide⟩

private def denseWeights : Weights 8 := Vector.ofFn fun u => Vector.ofFn fun v =>
  if u == 6 && v == 7 then BinaryRational.one
  else if dense[u.val][v.val] && u.val+1 < v.val then half
  else BinaryRational.zero

private def oriented : Adjacency 3 := #v[#v[false,true,true],#v[false,false,true],#v[true,false,false]]
private def orientedWeights : Weights 3 :=
  let z := BinaryRational.zero
  #v[#v[z,z,half],#v[z,z,z],#v[BinaryRational.one,z,z]]

def main : IO Unit := do
  let kept := pruneBypass dense denseWeights
  let bridge : Edge 8 := (6,7)
  unless decide ((arcSet dense).card = 22 ∧
      RationalDemandPathCorridor.thresholdCorridor dense denseWeights = arcSet dense ∧
      arcSet kept = {(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),bridge} ∧
      demands kept denseWeights = demands dense denseWeights ∧ cuts dense denseWeights = [{bridge}]) do
    throw (IO.userError "directed zero bypasses changed the demand list or surviving bridge")
  IO.println "PASS a 22-arc full demand corridor retains seven arcs and the original one-edge cut"
  let slim := pruneBypass oriented orientedWeights
  unless decide (arcSet slim = {(0,1),(1,2),(2,0)} ∧ demands slim orientedWeights = demands oriented orientedWeights) do
    throw (IO.userError "a directed zero route must not trim the reverse arc")
  IO.println "PASS a forward positive shortcut disappears while the reverse arc and all demands are retained"
  unless decide (exactFactor dense denseWeights = 1 ∧
      exactFactor oriented orientedWeights = RationalInstanceEdgeFactor.least oriented orientedWeights) do
    throw (IO.userError "zero-bypass pruning changed the exact integer instance factor")
  IO.println "PASS the reduced dense corridor has factor one and the small oriented factor matches the original enumeration"
  let suffix := [true,false,true]
  let some ((some chosen,_),rest,used) := draw dense denseWeights 1 (false :: suffix) |
    throw (IO.userError "expected a successful singleton draw after zero-bypass pruning")
  let some ((none,_),restReject,usedReject) := draw dense denseWeights 1 (true :: suffix) |
    throw (IO.userError "expected the bounded singleton rejection")
  unless decide (chosen = {bridge} ∧ rest = suffix ∧ used = 1 ∧ restReject = suffix ∧ usedReject = 1) do
    throw (IO.userError "zero-bypass pruning changed a literal suffix")
  IO.println "PASS the original one-edge cut and both one-bit suffixes survive the bounded draw"
