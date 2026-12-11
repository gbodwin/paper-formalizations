import DirectedFlowCutGap.WeakComponentExactFactor
import DirectedFlowCutGap.BinaryRawRational

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open RationalInstanceEdgeFactor (endpointCap leastSupportedWithCalls)
open WeakComponentExactFactor (measuredSmallComponents sharedSmallComponents)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def independentArcs : Adjacency 6 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide ((s.val,t.val) ∈ [(0,1),(2,3),(4,5)])

private def unitWeights : Weights 6 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if independentArcs[s.val][t.val] then word 1 else zero

private def triangle : Adjacency 3 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide ((s.val,t.val) ∈ [(0,1),(1,2),(2,0)])

private def triangleWeights : Weights 3 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if triangle[s.val][t.val] then word (1/2) else zero

private def bridge : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val+1=t.val)

private def bridgeWeights : Weights 4 :=
  #v[#v[zero,word (3/5),zero,zero],#v[zero,zero,zero,zero],
    #v[zero,zero,zero,word (2/5)],#v[zero,zero,zero,zero]]

def main : IO Unit := do
  let original := measuredSmallComponents independentArcs unitWeights
  let fast := sharedSmallComponents independentArcs unitWeights
  unless fast.1 == original.1 && fast.2 < original.2 do
    throw (IO.userError "the shared check should preserve the option and save repeated demand work")
  let reference := leastSupportedWithCalls independentArcs unitWeights
  unless fast.1 == some 1 && reference.1 == 1 && 0 < reference.2 &&
      endpointCap independentArcs unitWeights == 3 do
    throw (IO.userError "the component guard should solve three disjoint unit arcs without the global trial")
  IO.println s!"PASS three disjoint unit arcs give factor one with zero local trials, {reference.2} reference trials and {original.2} to {fast.2} recorded units"
  let middle := sharedSmallComponents bridge bridgeWeights
  unless middle.1 == (measuredSmallComponents bridge bridgeWeights).1 do
    throw (IO.userError "the measured branch should preserve the connected option")
  unless middle.1 == some 1 do
    throw (IO.userError "the zero-weight bridge should preserve the factor one")
  IO.println s!"PASS the zero-weight bridge joins its positive arcs and gives factor one in {middle.2} recorded units"
  let refused := sharedSmallComponents triangle triangleWeights
  unless refused.1 == (measuredSmallComponents triangle triangleWeights).1 do
    throw (IO.userError "the measured branch should preserve refusal")
  unless refused.1 == none && (leastSupportedWithCalls triangle triangleWeights).1 == 2 do
    throw (IO.userError "the guard should refuse the factor-two component")
  IO.println s!"PASS the connected factor-two triangle refuses the small-endpoint guard in {refused.2} recorded units"
  unless (sharedSmallComponents (#v[] : Adjacency 0) (#v[] : Weights 0)).1 == some 0 do
    throw (IO.userError "empty graph should give exact factor zero")
  IO.println "PASS the empty graph gives exact factor zero"
