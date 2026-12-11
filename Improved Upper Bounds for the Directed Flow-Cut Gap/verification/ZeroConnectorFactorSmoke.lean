import DirectedFlowCutGap.RationalZeroConnectorFactor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalZeroConnectorFactor (draw evaluate prepare)

private def half : BinaryRational.Fraction := ⟨(1 : Nat).bits, (2 : Nat).bits, by decide⟩

private def path (shortcut : Bool) : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t =>
    decide (s.val + 1 = t.val) || (shortcut && decide (s.val = 0 ∧ t.val = 3))

private def pathWeights (lastPositive : Bool) : Weights 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t =>
    if (s.val = 0 ∧ t.val = 1) ∨ (lastPositive = true ∧ s.val = 2 ∧ t.val = 3)
    then half else BinaryRational.zero

private def cycle : Adjacency 6 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide ((s.val + 1) % 6 = t.val)

private def cycleWeights : Weights 6 :=
  Vector.ofFn fun s => Vector.ofFn fun t =>
    if (s.val + 1) % 6 = t.val ∧ s.val % 2 = 0 then half else BinaryRational.zero

private def unitWeights : Weights 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t =>
    if s.val = 0 ∧ t.val = 1 then BinaryRational.one else BinaryRational.zero

def main : IO Unit := do
  unless evaluate (path false) (pathWeights false) = some 0 do
    throw (IO.userError "one positive traversal should have factor zero")
  let one := RationalInstanceEdgeFactor.leastSupported (path false) (pathWeights true)
  unless evaluate (path false) (pathWeights true) == some 1 && one == 1 do
    throw (IO.userError "zero-joined half pair should have exact factor one")
  let two := RationalInstanceEdgeFactor.leastSupported cycle cycleWeights
  unless evaluate cycle cycleWeights == some 2 && two == 2 do
    throw (IO.userError "three zero-joined pairs form an odd cycle and require factor two")
  unless evaluate (path true) (pathWeights true) == none && evaluate (path false) unitWeights == none do
    throw (IO.userError "a shortcut and a unit weight must be refused")
  IO.println "PASS a zero-joined path with only one half arc returns factor zero"
  IO.println "PASS the half-zero-half path returns factor one in both exact procedures"
  IO.println "PASS the alternating six-cycle returns factor two in both exact procedures"
  IO.println "PASS the zero shortcut and unit-weight arc each cause refusal"

  let S : List Bool := [true,false,true]
  let input := path false
  let w := pathWeights true
  let some family := prepare input w | throw (IO.userError "the guarded path must return a family")
  let some (left,L) := draw family (false :: S) | throw (IO.userError "the false bit should draw")
  let some (right,R) := draw family (true :: S) | throw (IO.userError "the true bit should draw")
  let eligible : Finset (Fin 4 × Fin 4) := {(0,1),(2,3)}
  unless family.factor == 1 && left.card == 1 && right.card == 1 &&
      left ∪ right == eligible && L == S && R == S && (draw family []).isNone do
    throw (IO.userError "the two one-bit cuts must partition the half arcs and preserve the tape")
  let some empty := prepare input (pathWeights false) | throw (IO.userError "the factor-zero path refused")
  let some all := prepare cycle cycleWeights | throw (IO.userError "the factor-two cycle refused")
  unless empty.factor == 0 && (empty.cut 0).card == 0 && (empty.cut 1).card == 0 &&
      all.factor == 2 && (all.cut 0).card == 3 && all.cut 0 == all.cut 1 do
    throw (IO.userError "the factors zero and two must use deterministic cuts")
  IO.println "PASS the two one-bit choices partition the half arcs, preserve the unread suffix and refuse an empty tape"
  IO.println "PASS factor zero draws the empty cut and factor two draws all three half arcs"
