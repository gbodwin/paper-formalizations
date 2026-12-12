import DirectedFlowCutGap.MeasuredWeightedCertificateCut

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open BinaryArithmetic (Bits)

def main : IO Unit := do
  let path : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
  let half : Fraction := ⟨[true],[false,true],by decide⟩
  let lengths : Weights 3 := #v[#v[zero,half,zero],#v[zero,zero,half],#v[zero,zero,zero]]
  let cuts (i : Fin 2) : Finset (Fin 3 × Fin 3) := if i.val = 0 then {(0,1)} else {(1,2)}
  let mass (_ : Fin 2) : ℚ := 1/2
  let labels (j : ℕ) : Finset (Fin 3 × Fin 3) := if j = 1 then cuts 0 else cuts 1
  let stored : List (Bits × Fraction) := [([true,false],half),([false,true],half)]
  let draw := MeasuredWeightedCertificateCut.drawChecked path lengths
  let outputs := (List.range 8).map fun j =>
    draw 1 cuts mass stored labels [true] [j.testBit 0,j.testBit 1,j.testBit 2]
  unless outputs.count (some (cuts 0)) == 2 && outputs.count (some (cuts 1)) == 2 &&
      outputs.count none == 4 do
    throw (IO.userError "binary tape cut law differs from the certified fixture")
  IO.println "PASS guarded binary tapes yield two first cuts, two second cuts and four rejections"
  let goodTape := [false,false,false]
  unless (draw 0 cuts mass stored labels [true] goodTape).isNone &&
      (draw 1 cuts mass stored (fun _ => cuts 0) [true] goodTape).isNone &&
      (draw 1 cuts mass [([true,false],half)] labels [true] goodTape).isNone do
    throw (IO.userError "the guarded draw accepted a mismatched certificate or table")
  IO.println "PASS guarded binary draw rejects a wrong factor, label map and mass table"
