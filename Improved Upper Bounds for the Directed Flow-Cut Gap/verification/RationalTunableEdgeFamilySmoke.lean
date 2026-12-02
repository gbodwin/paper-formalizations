import DirectedFlowCutGap.RationalTunableEdgeFamily

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational
open scoped NNRat

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false, true], #v[false, false]]
  let w : RationalEdgeThresholds.Weights 2 := #v[#v[zero, one], #v[zero, zero]]
  let low := (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (3/4))).1
  let wz : RationalEdgeThresholds.Weights 2 := #v[#v[zero, low], #v[zero, zero]]
  let table : Vector (Option RationalStrictBudget.Threshold) 1 := #v[some ⟨1, true⟩]
  let cut : Finset (Fin 2 × Fin 2) := {(0, 1)}
  match RationalTunableEdgeFamily.guardedFamily table 3 A w with
  | some history =>
    unless history.cuts.length == RationalWeakFamily.edgeRounds 6 1 &&
        history.cuts.all (fun X => decide (X = cut)) do
      throw (IO.userError "the scaled one-arc family changed the horizon or a cut")
  | none => throw (IO.userError "the closed unit endpoint failed its factor guard")
  match RationalTunableEdgeFamily.guardedFamily table 3 A wz with
  | some history =>
    unless decide (history.cuts = [∅]) do
      throw (IO.userError "the below-unit branch did not return one empty cut")
  | none => throw (IO.userError "the below-unit guard refused an input whose scaled budget reached one")
  unless (RationalTunableEdgeFamily.guardedFamily table 0 A w).isNone do
    throw (IO.userError "the guard accepted zero precision")
  IO.println "PASS scaled one-arc family, below-unit empty cut across the unit cutoff and zero-precision refusal"
