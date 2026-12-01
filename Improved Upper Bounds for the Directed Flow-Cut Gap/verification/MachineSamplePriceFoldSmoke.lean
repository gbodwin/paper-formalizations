import DirectedFlowCutGap.MachineSamplePriceFold

open DirectedFlowCutGap BinaryArithmetic BinaryRational
open BinaryFractionalRows (Row)
open EncodedVertexSolver (Output)

private def mask {n : ℕ} : Output n → List Bool
  | .cut bits => bits.toList
  | _ => []

def main : IO Unit := do
  let two : Fraction := ⟨[false,true],[true],by decide⟩
  let costs : Row 3 := #v[one,one,two]
  let a : Output 3 := .cut #v[true,false,false]
  let b : Output 3 := .cut #v[false,true,false]
  let costly : Output 3 := .cut #v[false,false,true]
  let selected := AddressedMachineCutPrices.read costs 3 (.cut #v[true,false,true])
  let some price := selected.1 | throw (IO.userError "the addressed price read returned no price")
  unless value price.num == 3*value price.den && 0 < selected.2 &&
      selected.2 ≤ AddressedMachineCutPrices.budget 3 3 do
    throw (IO.userError "the addressed flags and price-row sum changed the cut price")
  IO.println "PASS the reached addressed flags feed the exact combined cut price"
  let tie := MachineSamplePriceFold.minimum costs 3 1 (Fin.cons a (fun _ => b))
  let cheaper := MachineSamplePriceFold.minimum costs 3 1 (Fin.cons costly (fun _ => b))
  unless mask tie.1.value == [true,false,false] && mask cheaper.1.value == [false,true,false] &&
      0 < tie.2 && tie.2 ≤ MachineSamplePriceFold.budget 3 3 1 &&
      0 < cheaper.2 && cheaper.2 ≤ MachineSamplePriceFold.budget 3 3 1 do
    throw (IO.userError "the repeated machine price acquisition changed the tie, winner or paid bound")
  IO.println "PASS the repeated score fold retains the first tie and the cheaper later sample"
