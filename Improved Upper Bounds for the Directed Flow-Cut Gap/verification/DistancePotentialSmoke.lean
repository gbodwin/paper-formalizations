import DirectedFlowCutGap.DistancePotentialCover

open DirectedFlowCutGap BinaryArithmetic
open BinaryRational (zero one)

private def dense : Vector (Vector Bool 4) 4 :=
  Vector.ofFn fun u => Vector.ofFn fun v => u != v

private def weights : RationalEdgeThresholds.Weights 4 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if u == 0 && v != 0 then one else zero

private def checkSingleSource : IO Unit := do
  let demands := RationalEdgeThresholds.demands dense weights
  unless demands == ([(0,1),(0,2),(0,3)] : List (Fin 4 × Fin 4)) &&
      !RationalComputedPotential.recognizes dense weights &&
      DistancePotentialCover.sourceCount dense weights == 1 &&
      DistancePotentialCover.exactSingleFactor dense weights == some 1 do
    throw (IO.userError "the dense one-source graph did not have the expected exact factor")
  let cuts := DistancePotentialCover.family dense weights
  let expected : Finset (Fin 4 × Fin 4) := {(0,1),(0,2),(0,3)}
  unless 0 < cuts.length && cuts.length ≤ 10 && cuts.all (· == expected) do
    throw (IO.userError "the computed short family changed its arcs or exceeded its horizon")
  for cut in cuts do
    unless (MeasuredDirectDemandClosure.packedChecks dense demands (DirectDemandWire.mask cut)).1 do
      throw (IO.userError "an original threshold pair survived")
  IO.println s!"PASS automatic distance potential on the dense nonconservative graph, one reachable threshold source, exact factor one, {cuts.length} valid uniform entries"

private def checkDisconnected : IO Unit := do
  let noArcs : Vector (Vector Bool 4) 4 := Vector.ofFn fun _ => Vector.ofFn fun _ => false
  let cuts := DistancePotentialCover.family noArcs weights
  let demanded := (RationalEdgeThresholds.demands noArcs weights).length
  let roots := DistancePotentialCover.sourceCount noArcs weights
  let factor := DistancePotentialCover.exactSingleFactor noArcs weights
  unless demanded == 12 && roots == 0 && factor == some 0 &&
      0 < cuts.length && cuts.length ≤ 2 && cuts.all (· == ∅) do
    throw (IO.userError s!"unexpected disconnected result: {demanded} demands, {roots} sources, factor {factor}, {cuts.length} cuts")
  IO.println s!"PASS twelve unreachable demands required no source potential, exact factor zero and {cuts.length} empty entries"

private def checkMoreSources : IO Unit := do
  let lengths : RationalEdgeThresholds.Weights 4 :=
    Vector.ofFn fun u => Vector.ofFn fun v => if u != v then one else zero
  let demands := RationalEdgeThresholds.demands dense lengths
  let cuts := DistancePotentialCover.family dense lengths
  unless demands.length == 12 && DistancePotentialCover.sourceCount dense lengths == 4 &&
      (DistancePotentialCover.exactSingleFactor dense lengths).isNone &&
      0 < cuts.length && cuts.length ≤ 34 do
    throw (IO.userError "several reachable sources fell into the single-source factor shortcut")
  for cut in cuts do
    unless (MeasuredDirectDemandClosure.packedChecks dense demands (DirectDemandWire.mask cut)).1 do
      throw (IO.userError "an original threshold pair survived the four-source family")
  IO.println "PASS four reachable threshold sources produced valid cuts and declined the exact single-source shortcut"

def main : IO Unit := do
  checkSingleSource
  checkDisconnected
  checkMoreSources
