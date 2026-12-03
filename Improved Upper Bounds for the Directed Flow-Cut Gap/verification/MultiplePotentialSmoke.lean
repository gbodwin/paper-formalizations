import DirectedFlowCutGap.MultiplePotentialCertificate
import DirectedFlowCutGap.RationalComputedPotential

open DirectedFlowCutGap MultiplePotentialBands BinaryArithmetic

private def dense : Vector (Vector Bool 4) 4 :=
  Vector.ofFn fun u => Vector.ofFn fun v => u != v

private def potentials (j : Fin 2) (v : Fin 4) : Nat :=
  (#v[#v[0,1,3,4], #v[3,4,0,1]] : Vector (Vector Nat 4) 2)[j.val][v.val]

private def increments (u v : Fin 4) : Nat :=
  (potentials 0 v-potentials 0 u)+(potentials 1 v-potentials 1 u)

private def weights : RationalEdgeThresholds.Weights 4 :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    ⟨(increments u v).bits,(3 : Nat).bits,by rw [value_bits]; decide⟩

def main : IO Unit := do
  let requested := RationalEdgeThresholds.demands dense weights
  unless requested == ([(0,2),(0,3),(1,3),(2,0),(2,1),(3,1)] : List (Fin 4 × Fin 4)) do
    throw (IO.userError "original threshold demands differ")
  let some cuts := checkedFamily dense weights potentials 3 2 |
    throw (IO.userError "two-potential certificate was rejected")
  unless !RationalComputedPotential.recognizes dense weights &&
      0 < cuts.length && cuts.length ≤ 18 do
    throw (IO.userError "unsupported recognition or horizon")
  for X in cuts do
    unless (MeasuredDirectDemandClosure.packedChecks dense requested (DirectDemandWire.mask X)).1 do
      throw (IO.userError "an original threshold pair survives")
  for u in List.finRange 4 do
    for v in List.finRange 4 do
      let count := cuts.countP (fun X => decide ((u,v) ∈ X))
      unless 3*count ≤ 2*cuts.length*increments u v do
        throw (IO.userError "an arc exceeds the certified cap")
  IO.println s!"PASS two potentials on a dense nonconservative graph, {requested.length} threshold pairs, {cuts.length} valid cuts and every factor-two cap"
  unless (checkedFamily dense weights potentials 3 1).isNone &&
      (checkedFamily dense weights (fun (_ : Fin 1) => potentials 0) 3 2).isNone do
    throw (IO.userError "deficient cost or missing potential was accepted")
  IO.println "PASS declined an insufficient loss and a missing separating potential"
  let noArcs : Vector (Vector Bool 4) 4 := Vector.ofFn fun _ => Vector.ofFn fun _ => false
  unless checkedExactFactor dense weights potentials 3 == some 1 &&
      checkedExactFactor noArcs weights potentials 3 == some 0 &&
      (checkedExactFactor dense weights (fun (_ : Fin 1) => potentials 0) 3).isNone do
    throw (IO.userError "certified exact integer factors did not distinguish zero, one and decline")
  IO.println "PASS computed exact instance factor one on the nonconservative graph and zero for the empty arc set"
