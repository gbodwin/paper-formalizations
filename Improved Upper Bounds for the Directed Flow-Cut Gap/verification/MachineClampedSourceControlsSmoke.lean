import DirectedFlowCutGap.MachineClampedSourceControls
import DirectedFlowCutGap.PhysicalSourceDispatch

open DirectedFlowCutGap BinaryArithmetic BinaryRational

private def within (source : Bits) (κ paid : ℕ) : Bool :=
  let full := source.length+κ
  decide (paid ≤ ChargedSourceAssembly.parseBudget full+MachineSolverClampedControls.budget full)

def main : IO Unit := do
  let κ := 2
  let v : BinaryFractionalGuesses.Input 3 :=
    ⟨#v[#v[false,true,false],#v[false,false,true],#v[false,false,false]],[(0,2)],#v[one,one,one]⟩
  let e : EncodedEdgeInput.Input 2 := ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[one,one,one,one]⟩
  let vertexBits := PhysicalSourceDispatch.input v
  let edgeBits := EncodedEdgeInput.encode e
  let readVertex := MachineClampedSourceControls.vertex κ vertexBits
  let readEdge := MachineClampedSourceControls.edge κ edgeBits
  let some ⟨nv,(gotV,controlV)⟩ := readVertex.1 | throw (IO.userError "vertex input refused")
  let some ⟨ne,(gotE,controlE)⟩ := readEdge.1 | throw (IO.userError "edge input refused")
  unless nv == 3 && ne == 2 && gotV.demands.length == 1 && gotE.demands.length == 1 &&
      readVertex.2 == (ChargedSourceAssembly.vertex vertexBits).2+controlV.paid &&
      readEdge.2 == (ChargedSourceAssembly.edge edgeBits).2+controlE.paid &&
      within vertexBits κ readVertex.2 && within edgeBits κ readEdge.2 do
    throw (IO.userError "source setup lost the graph or its combined recorded budget")
  let rejectedV := MachineClampedSourceControls.vertex κ []
  let rejectedE := MachineClampedSourceControls.edge κ []
  unless rejectedV.1.isNone && rejectedE.1.isNone &&
      rejectedV.2 == (ChargedSourceAssembly.vertex []).2 && rejectedE.2 == (ChargedSourceAssembly.edge []).2 do
    throw (IO.userError "malformed input reached the setup controls")
  IO.println "PASS original literal vertex and edge frames preserve parsed dimensions and recorded setup bounds"
  IO.println "PASS both malformed source paths retain only the parser charge"
