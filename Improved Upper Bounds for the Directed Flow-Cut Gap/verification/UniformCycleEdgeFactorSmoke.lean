import DirectedFlowCutGap.CertifiedCompactFactorSearch
import DirectedFlowCutGap.UniformCycleWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

private def fraction (a b : ℕ) (positive : 0 < b) : Fraction :=
  ⟨a.bits,b.bits,by rwa [BinaryArithmetic.value_bits]⟩

private def cycle (k : ℕ) : Adjacency (k+1) :=
  Vector.ofFn fun s => Vector.ofFn fun t => t == s+1

private def lengths (k : ℕ) (w : Fraction) : Weights (k+1) :=
  Vector.ofFn fun s => Vector.ofFn fun t => if (cycle k)[s.val][t.val] then w else zero

def main : IO Unit := do
  let triangle := cycle 2
  let halves := lengths 2 (fraction 1 2 (by decide))
  let small := CertifiedCompactFactorSearch.localFactorWithUniformCycle triangle halves
  let baseline := CertifiedCompactFactorSearch.localFactor triangle halves
  unless small.factor == 2 && small.route == .cycle && small.calls == 0 &&
      baseline.factor == small.factor && baseline.route == .general && baseline.calls == 2 do
    throw (IO.userError "the triangle certificate changed the reference factor or used general trials")
  IO.println "PASS the cycle certificate returns two with zero trials on the triangle, matching its exhaustive reference"

  let graph := cycle 17
  let weighted := lengths 17 (fraction 2 34 (by decide))
  let exact := CertifiedCompactFactorSearch.localFactorWithUniformCycle graph weighted
  unless exact.factor == 2 && exact.route == .cycle && exact.calls == 0 &&
      CertifiedCompactFactorSearch.evaluateWithUniformCycles graph weighted == 2 do
    throw (IO.userError "the long uniformly weighted cycle did not use its certificate")
  let some rotations := UniformCycleEdgeFactor.build 18 graph weighted |
    throw (IO.userError "the cycle certificate did not provide its family")
  let family := List.ofFn rotations
  let demands := RationalEdgeThresholds.demands graph weighted
  let every := family.all (RationalExactEdgeOracle.checkDemandCut graph demands)
  let eachArc := (List.finRange 18).all fun u =>
    family.countP (fun cut => decide (UniformCycleEdgeFactor.arc u ∈ cut)) == 2
  unless family.length == 18 && every && eachArc do
    throw (IO.userError "a rotated cut misses a threshold demand or has the wrong marginal count")
  IO.println "PASS the 18-cycle accepts the equivalent fraction 2/34 and all 18 rotated cuts, with two copies per arc"

  let chord := graph.set 0 (graph[0].set 2 true)
  let unequal := weighted.set 0 (weighted[0].set 1 (fraction 1 16 (by decide)))
  unless !UniformCycleEdgeFactor.recognizesTable 18 chord weighted &&
      !UniformCycleEdgeFactor.recognizesTable 18 graph unequal &&
      !UniformCycleEdgeFactor.recognizesTable 0 (#v[] : Adjacency 0) (#v[] : Weights 0) do
    throw (IO.userError "the certificate accepted a chord, unequal weight or empty graph")
  IO.println "PASS a chord, an unequal arc weight, and the empty graph each refuse the cycle certificate"

  let permuted : Adjacency 18 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+5
  let permutedWeights : Weights 18 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if permuted[s.val][t.val] then fraction 1 17 (by decide) else zero
  let recovered := CertifiedCompactFactorSearch.localFactorWithUniformCycle permuted permutedWeights
  unless !UniformCycleEdgeFactor.recognizesTable 18 permuted permutedWeights &&
      UniformCycleOrbitFactor.recognizes 18 permuted permutedWeights &&
      recovered.factor == 2 && recovered.route == .cycle && recovered.calls == 0 do
    throw (IO.userError "the recovered cyclic orbit missed the permuted graph")
  IO.println "PASS cyclic orbit recovery certifies the relabeled 18-cycle with zero general trials"

  let source := MeasuredRescaleWire.encode graph weighted
  let width := FairBitWords.width 18
  let tail := [false,true,true,false]
  let accepted := true :: List.replicate (width-1) false ++ tail
  let exhausted := List.replicate (DefaultFamilySampler.tapeBudget 18) true ++ tail
  for (tape, index) in [(accepted,(1 : Fin 18)),(exhausted,0)] do
    let selected := UniformCycleWire.draw source tape
    unless ComputedPotentialWire.selectedEdges 18 selected == some (rotations index) do
      throw (IO.userError "the cycle wire selected the wrong rotation")
    let some ⟨18,.cut _,suffix⟩ := selected.bind MeasuredPairedOutputCodec.readEdge |
      throw (IO.userError "the cycle wire did not return its standard frame")
    unless suffix == tail do
      throw (IO.userError "the cycle wire did not preserve the exact suffix")
  unless (UniformCycleWire.draw [] exhausted).isNone &&
      (UniformCycleWire.draw (MeasuredRescaleWire.encode chord weighted) accepted).isNone do
    throw (IO.userError "the cycle wire accepted invalid or unsupported input")
  IO.println "PASS the framed cycle draw preserves the unread suffix after both acceptance and bounded default"
