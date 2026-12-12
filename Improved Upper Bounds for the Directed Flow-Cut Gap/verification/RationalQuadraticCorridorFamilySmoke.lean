import DirectedFlowCutGap.RationalQuadraticCorridorWire

open scoped NNRat
open DirectedFlowCutGap
open RationalQuadraticCorridorGuard
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open BinaryRational (Fraction zero)

private def path : Adjacency 3 :=
  #v[#v[false,true,false], #v[false,false,true], #v[false,false,false]]

private def cheap : Fraction := ⟨[true],[false,false,false,false,true,false,true],by decide⟩

private def expensive : Fraction := ⟨[true,true,true,true,false,false,true],
  [false,false,false,false,true,false,true],by decide⟩

private def weights : Weights 3 :=
  #v[#v[zero,cheap,zero], #v[zero,zero,expensive], #v[zero,zero,zero]]

def main : IO Unit := do
  let light := lightAdjacency path weights 1
  unless decide (RationalEdgeDecomposition.originalTotal path weights = 1) &&
      (RationalEdgeThresholds.demands path weights).contains (0,2) &&
      light[0][1] && !light[1][2] do
    throw (IO.userError "the originally reachable threshold pair must cross a paid arc")
  let kept := keptArcs path weights 1
  unless kept.card == 0 && guard path weights 1 1 do
    throw (IO.userError "the paid arc should disconnect the original threshold demand")
  let some cuts := RationalQuadraticCorridorFamily.run path weights 1 1
    | throw (IO.userError "the accepted corridor did not return a cut list")
  unless !cuts.isEmpty && cuts.all (fun X => decide (X = {(1,2)})) do
    throw (IO.userError "each returned cut should consist of the paid arc")
  unless (RationalQuadraticCorridorFamily.run path weights 1 0).isNone do
    throw (IO.userError "zero horizon multiplier should decline")
  let input := MeasuredRescaleWire.encode path weights
  let some ⟨n,(factor,rows)⟩ := RationalQuadraticCorridorWire.run input 1
    | throw (IO.userError "the literal graph frame did not return a family")
  unless factor == 1 do
    throw (IO.userError "the original unit budget should have exact factor one")
  if same : n = 3 then
    let decodedRows : List (Finset (Fin 3 × Fin 3)) := same ▸ rows
    unless decide (decodedRows = cuts) do
      throw (IO.userError "the literal graph frame changed the finite cut list")
  else
    throw (IO.userError "the literal graph frame changed vertex count")
  unless (RationalQuadraticCorridorWire.run [] 1).isNone &&
      (RationalQuadraticCorridorWire.run input 0).isNone do
    throw (IO.userError "the literal graph wire should decline malformed input and zero multiplier")
  let width := FairBitWords.width cuts.length
  let suffix := [true,false,true]
  let tape := List.replicate width false ++ suffix
  let some ⟨drawN,(drawFactor,((some cut,_),(rest,used)))⟩ :=
      RationalQuadraticCorridorWire.draw input 1 1 tape
    | throw (IO.userError "the all-zero trial should pick the first valid cut")
  unless drawFactor == 1 && rest == suffix && used == width do
    throw (IO.userError "the literal draw changed the original factor or unread tape")
  if same : drawN = 3 then
    let decodedCut : Finset (Fin 3 × Fin 3) := same ▸ cut
    unless decide (decodedCut = {(1,2)}) do
      throw (IO.userError "the literal draw did not return the paid arc")
  else
    throw (IO.userError "the literal draw changed the vertex count")
  IO.println "PASS literal quadratic route returns the exact factor, paid-arc list and unread tape"
