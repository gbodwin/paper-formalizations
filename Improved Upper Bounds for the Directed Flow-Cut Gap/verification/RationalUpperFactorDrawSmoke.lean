import DirectedFlowCutGap.RationalUpperFactorDraw

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let path : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
  let half : Fraction := ⟨[true],(2 : Nat).bits,by decide⟩
  let lengths : Weights 3 := #v[#v[zero,half,zero],#v[zero,zero,half],#v[zero,zero,zero]]
  let cuts (i : Fin 2) : Finset (Fin 3 × Fin 3) := if i.val = 0 then {(0,1)} else {(1,2)}
  let mass (_ : Fin 2) : ℚ := 1/2
  let count := BoundedWeightedCutDraw.tickets (RationalUpperFactorDraw.data cuts mass)
  let tape (j : ℕ) : BoundedBitRejection.Tape count 1 :=
    ((FairBitWords.decode (FairBitWords.width count)).symm (Fin.ofNat (FairBitWords.bucket count) j),())
  let outputs := (List.range (FairBitWords.bucket count)).map fun j =>
    RationalUpperFactorDraw.draw path lengths 1 1 cuts mass (tape j)
  let first := outputs.count (some (cuts 0))
  let second := outputs.count (some (cuts 1))
  let failed := outputs.count none
  unless count == 4 && first == 2 && second == 2 && failed == 4 do
    throw (IO.userError "the eight one-trial tapes did not match the certified cut law and rejection mass")
  IO.println s!"PASS the eight one-trial tapes yield {first} first cuts, {second} second cuts, and {failed} failures"
  unless (RationalUpperFactorDraw.draw path lengths 0 1 cuts mass (tape 0)).isNone do
    throw (IO.userError "the bounded sampler accepted an invalid factor certificate")
  IO.println "PASS the bounded fair-bit draw refuses an invalid factor certificate"
