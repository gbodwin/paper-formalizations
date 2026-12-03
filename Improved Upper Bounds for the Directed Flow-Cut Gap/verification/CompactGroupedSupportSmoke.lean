import DirectedFlowCutGap.CompactGroupedSupport

open DirectedFlowCutGap
open BinaryRational (Fraction zero)

private def edge (u v : Fin 3) : Bool := (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 0)
private def triangle : BinaryFractionalWalkOracle.Adjacency 3 :=
  Vector.ofFn fun u => Vector.ofFn fun v => edge u v
private def half : Fraction := ⟨[true],[false,true],by decide⟩
private def lengths : RationalEdgeThresholds.Weights 3 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if edge u v then half else zero

def main : IO Unit := do
  let prior := TwoSidedGroupedDistanceCover.family triangle lengths
  let compressed := CompactGroupedSupport.family triangle lengths
  let allArcs : Finset (Fin 3 × Fin 3) := {(0,1),(1,2),(2,0)}
  unless prior == List.replicate 4 allArcs && compressed == List.replicate 2 allArcs do
    throw (IO.userError "the repeated directed triangle cut did not compress exactly")
  IO.println "PASS one distinct cut on the half-length triangle compresses four uniform slots to two"
  let profile : List Nat := List.replicate 8 1 ++ List.replicate 3 2 ++ [3]
  let short := CompactUniformSupport.compact profile
  unless short.length == 5 && short.count 1 == 4 && short.count 2 == 1 && short.count 3 == 0 do
    throw (IO.userError "the rounded distinct support does not match the exact floor quotas")
  IO.println "PASS uneven counts produce the verified floor quotas and a five-slot family"
