import DirectedFlowCutGap.RationalZeroConnectorWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

private def graph (shortcut : Bool) : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t =>
    decide (s.val + 1 = t.val) || (shortcut && decide (s.val = 0 ∧ t.val = 3))

private def weights : Weights 4 :=
  let half : BinaryRational.Fraction := ⟨(1 : Nat).bits,(2 : Nat).bits,by decide⟩
  Vector.ofFn fun s => Vector.ofFn fun t =>
    if (s.val = 0 ∧ t.val = 1) ∨ (s.val = 2 ∧ t.val = 3) then half else BinaryRational.zero

def main : IO Unit := do
  let source := MeasuredRescaleWire.encode (graph false) weights
  let shortcut := MeasuredRescaleWire.encode (graph true) weights
  let suffix := [true,false,true]
  let output := RationalZeroConnectorWire.draw source (false :: suffix)
  let some observed := output | throw (IO.userError "valid encoded path refused")
  let some cut := RationalZeroConnectorWire.cutOutput 4 output | throw (IO.userError "wrong dimension")
  let halfArcs : Finset (Fin 4 × Fin 4) := {(0,1),(2,3)}
  unless observed.2.2 == suffix && cut.card == 1 && decide (cut ⊆ halfArcs) do
    throw (IO.userError "one literal bit must select an original half arc and preserve the suffix")
  unless (RationalZeroConnectorWire.draw shortcut (false :: suffix)).isNone &&
      (RationalZeroConnectorWire.draw [] (false :: suffix)).isNone &&
      (RationalZeroConnectorWire.draw source []).isNone do
    throw (IO.userError "shortcut, malformed frame and empty tape must refuse")
  IO.println "PASS the literal zero-connector path selects one original half arc and preserves all three unread bits"
  IO.println "PASS literal zero shortcut, malformed source and empty tape each refuse"
