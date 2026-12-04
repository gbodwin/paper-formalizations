import DirectedFlowCutGap.DistancePotentialCover

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction one zero)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (checkDemandCut)
open scoped NNRat

private def chain : Adjacency 4 :=
  Vector.ofFn fun u => Vector.ofFn fun v => decide (u.val + 1 = v.val)

private def potentials : Fin 2 → Fin 4 → Nat :=
  fun i => (![#v[0,6,9,16], #v[0,3,10,16]] i).get

private def bipartite : Adjacency 6 :=
  Vector.ofFn fun u => Vector.ofFn fun v => decide (u.val < 3 ∧ 3 ≤ v.val)

private def weights : Weights 6 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if (bipartite.get u).get v then one else zero

private def star : Adjacency 18 :=
  Vector.ofFn fun u => Vector.ofFn fun v => decide (u.val < 17 ∧ v.val = 17)

private def starWeights : Weights 18 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if (star.get u).get v then one else zero

private def corridor : Adjacency 19 :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    decide ((u.val < 17 ∧ v.val = 17) ∨ (u.val = 17 ∧ v.val = 18))

private def corridorWeights : Weights 19 :=
  let half : Fraction := (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (1/2))).1
  Vector.ofFn fun u => Vector.ofFn fun v => if (corridor.get u).get v then half else zero

def main : IO Unit := do
  let rows := AlignedPotentialBandFamily.family chain potentials (period := 16) (by decide)
  unless rows.length == 5 && rows.all (checkDemandCut chain [(0,3)]) do
    throw (IO.userError "the five aligned shifts did not all separate the chain")
  let counts := ([(0,1),(1,2),(2,3)] : List (Fin 4 × Fin 4)).map fun e =>
    rows.countP (fun X => decide (e ∈ X))
  IO.println s!"PASS two distinct breakpoint sets share five valid shifts, chain arc counts {counts}"
  let demands := RationalEdgeThresholds.demands bipartite weights
  let some cuts := DistancePotentialCover.guardedAlignedFamily bipartite weights |
    throw (IO.userError "the lower-factor guard refused the unit bipartite input")
  let expected := ((List.finRange 6).flatMap fun u =>
    ((List.finRange 6).filter fun v => (bipartite.get u).get v).map fun v => (u,v)).toFinset
  unless DistancePotentialCover.sourceCount bipartite weights == 3 &&
      cuts.length == 7 && cuts.all (fun cut => cut == expected && checkDemandCut bipartite demands cut) do
    throw (IO.userError "the three-source bipartite family has the wrong size or an invalid cut")
  IO.println s!"PASS three reachable threshold sources, seven guarded uniform cuts and all {expected.card} actual arcs"
  let starDemands := RationalEdgeThresholds.demands star starWeights
  let some starCuts := DistancePotentialCover.edgeCheckedAlignedFamily star starWeights |
    throw (IO.userError "the per-arc budget check refused the inward unit star")
  unless DistancePotentialCover.sourceCount star starWeights == 17 &&
      (DistancePotentialCover.guardedAlignedFamily star starWeights).isNone &&
      starCuts.length == 19 && starCuts.all (fun cut => cut.card == 17 && checkDemandCut star starDemands cut) do
    throw (IO.userError "the per-arc guard did not improve on the total source count")
  IO.println "PASS 17 reachable threshold sources decline the count guard, per-arc guard returns 19 valid cuts"
  let corridorDemands := RationalEdgeThresholds.demands corridor corridorWeights
  let some grouped := DistancePotentialCover.Grouped.edgeCheckedAlignedFamily corridor corridorWeights |
    throw (IO.userError "the grouped check refused the shared half-weight corridor")
  unless DistancePotentialCover.sourceCount corridor corridorWeights == 17 &&
      DistancePotentialCover.Grouped.groupCount corridor corridorWeights == 1 &&
      (DistancePotentialCover.edgeCheckedAlignedFamily corridor corridorWeights).isNone &&
      grouped.length == 20 && grouped.all (checkDemandCut corridor corridorDemands) do
    throw (IO.userError "the grouped construction failed to lower the shared arc load")
  IO.println "PASS common half-weight arc defeats the ungrouped guard, one target group gives 20 valid cuts"
