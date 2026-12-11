import DirectedFlowCutGap.MachineRationalCrossCompare

open DirectedFlowCutGap
open BinaryArithmetic (Bits)

private def padded (n zeros : ℕ) : Bits := n.bits ++ List.replicate zeros false

def main : IO Unit := do
  let a := padded 1 3
  let b := padded 2 2
  let c := padded 2 1
  let d := padded 4 4
  let same := MachineRationalCrossCompare.runWords a b c d
  unless same.1 == (true,true) && same.2 ≤ MachineRationalCrossCompare.budget (a.length+b.length+c.length+d.length) do
    throw (IO.userError "the physical products or comparisons lost a padded fraction equality")
  IO.println s!"PASS addressed cross products compare padded 1/2 and 2/4 as equal, charge {same.2}"

  let small := MachineRationalCrossCompare.runWords (1 : ℕ).bits (3 : ℕ).bits (1 : ℕ).bits (2 : ℕ).bits
  let large := MachineRationalCrossCompare.runWords (1 : ℕ).bits (2 : ℕ).bits (1 : ℕ).bits (3 : ℕ).bits
  unless small.1 == (true,false) && large.1 == (false,true) do
    throw (IO.userError "the opposed physical comparison directions did not agree")
  IO.println "PASS the two addressed comparison directions distinguish 1/3 from 1/2"
