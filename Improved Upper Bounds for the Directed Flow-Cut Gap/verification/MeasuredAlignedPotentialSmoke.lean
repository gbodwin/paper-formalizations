import DirectedFlowCutGap.MeasuredAlignedPotentialBands

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (checkDemandCut)

private def chain : Adjacency 4 :=
  Vector.ofFn fun u => Vector.ofFn fun v => decide (u.val + 1 = v.val)

private def potentials : Fin 2 → Fin 4 → Nat :=
  fun i => (![#v[0,6,9,16], #v[0,3,10,16]] i).get

private def period : BinaryArithmetic.Bits := (BinaryNaturalView.encode 16).1

def main : IO Unit := do
  let positive : 0 < BinaryArithmetic.value period := by decide
  let clipped : ∀ j v, potentials j v ≤ BinaryArithmetic.value period := by decide
  let first := MeasuredBandSchedule.fixed period 16 (by decide) (potentials 0) positive (clipped 0)
  let second := MeasuredBandSchedule.fixed period 16 (by decide) (potentials 1) positive (clipped 1)
  unless first.1 == [0,0,0,0,7] && second.1 == [0,0,0,6,6] do
    throw (IO.userError "the two measured schedules changed their aligned shifts")
  let measured := MeasuredAlignedPotentialBands.family chain potentials period positive clipped
  let expected := AlignedPotentialBandFamily.family chain potentials positive
  unless measured.1 == expected && measured.1.length == 5 &&
      measured.1.all (checkDemandCut chain [(0,3)]) &&
      decide (measured.2 ≤ MeasuredAlignedPotentialBands.budget 4 2 period.length) do
    throw (IO.userError "the measured aligned masks disagree or exceed the recorded bound")
  IO.println s!"PASS two retained binary schedules yield five exact aligned cuts, recorded schedules {first.2}/{second.2}, total {measured.2}"
