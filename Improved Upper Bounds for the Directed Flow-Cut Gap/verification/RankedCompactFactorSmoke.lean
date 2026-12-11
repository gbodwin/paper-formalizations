import DirectedFlowCutGap.RankedCompactFactor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction one zero)
open RationalEdgeThresholds (Weights)

private def wide : Adjacency 6 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val < 3 && 3 ≤ t.val)

private def unit : Weights 6 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if wide[s.val][t.val] then one else zero

private def mixed : Adjacency 9 :=
  Vector.ofFn fun s => Vector.ofFn fun t =>
    decide ((s.val < 3 && 3 ≤ t.val && t.val < 6) ||
      (6 ≤ s.val && t.val == 6 + (s.val - 6 + 1) % 3))

private def mixedWeights : Weights 9 :=
  let half : Fraction := ⟨(1 : Nat).bits,(2 : Nat).bits,by decide⟩
  Vector.ofFn fun s => Vector.ofFn fun t =>
    if mixed[s.val][t.val] then
      if s.val < 6 then one else half
    else zero

def main : IO Unit := do
  let noDemands : Weights 6 := Vector.replicate 6 (Vector.replicate 6 zero)
  unless RationalInstanceEdgeFactor.endpointCap wide unit == 3 &&
      RankedInstanceEdgeFactor.evaluate wide unit == (1,false) &&
      RankedInstanceEdgeFactor.evaluate wide noDemands == (0,false) do
    throw (IO.userError "the wide rank certificate did not bypass the general exact solver")
  IO.println "PASS the rank certificate returns zero or one without the general local routine on the wide bipartite component"
  unless !RationalRankedEdgeOracle.recognizes mixed mixedWeights &&
      RankedCompactFactor.evaluate mixed mixedWeights == 2 &&
      RankedCompactFactor.evaluate (#v[] : Adjacency 0) (#v[] : Weights 0) == 0 do
    throw (IO.userError "the compact ranked factor changed the mixed or empty graph value")
  IO.println "PASS the compact ranked evaluator returns two for a ranked block beside an unranked odd cycle"
