import DirectedFlowCutGap.MachinePrefixDivision

open DirectedFlowCutGap
open BinaryArithmetic (Bits value)

def main : IO Unit := do
  let weights : List Bits := [[true,false],[false,true,false],[false,false,true],[true,true,false]]
  let denominator : Bits := [true,false,true,false]
  let reached := MachinePrefixDivision.scan [] denominator weights
  let words := reached.1.map (fun part => (value part.quotient,value part.remainder))
  unless words == [(0,0),(0,1),(0,3),(1,2),(2,0)] && reached.2 > 0 do
    throw (IO.userError s!"the padded prefix quotient/remainder sequence changed: {words}")
  IO.println s!"PASS addressed prefix quotients and residues agree across the aligned cycle seam, recorded {reached.2}"

  let zero := MachinePrefixDivision.scan [true,false] [] [[true,true],[]]
  let zeroWords := zero.1.map (fun part => (value part.quotient,value part.remainder))
  unless zeroWords == [(0,1),(0,4),(0,4)] && zero.2 > 0 do
    throw (IO.userError "the zero-denominator prefix convention changed")
  IO.println s!"PASS zero denominator returns zero quotients and the exact prefixes, recorded {zero.2}"
