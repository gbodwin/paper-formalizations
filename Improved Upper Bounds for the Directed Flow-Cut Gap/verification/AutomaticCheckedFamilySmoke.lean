import DirectedFlowCutGap.AutomaticCheckedFamily

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open AutomaticCheckedFamily (solve)
open TotalMassClipping (multiplier)
open MeasuredRescaleWire (encode)

private def unit (n : ℕ) : Weights n := Vector.replicate n (Vector.replicate n BinaryRational.one)
private def path (n : ℕ) : Adjacency n :=
  Vector.ofFn fun i => Vector.ofFn fun j => decide (i.val+1 = j.val)

private def checkZero {n : ℕ} (A : Adjacency n) : Bool :=
  match (solve (encode A (unit n))).1 with
  | some ⟨k,(a,L)⟩ => k == n && a == 0 && L.length == 1 && L.all (fun X => X.card == 0)
  | none => false

def main : IO Unit := do
  unless (solve []).1.isNone && checkZero (path 0) && checkZero (n := 1) #v[#v[true]] &&
      checkZero (n := 2) (Vector.replicate 2 (Vector.replicate 2 false)) do
    throw (IO.userError "malformed, zero dimension, singleton loop, or subunit case failed")
  IO.println "PASS automatic family rejects malformed data and handles zero dimension, a singleton loop and subunit mass"
  unless multiplier (path 2) (unit 2) == 2 && multiplier (path 3) (unit 3) == 1 do
    throw (IO.userError "expected exact adaptive multipliers two and one")
  let result := solve (encode (path 2) (unit 2))
  let some ⟨n,(a,L)⟩ := result.1 | throw (IO.userError "expected a family")
  unless n == 2 && a == 1 && L.length == 11 && L.all (fun X =>
      X.card == 1 && (X.filter (fun e => e.1.val = 0 ∧ e.2.val = 1)).card == 1) && result.2 > 0 do
    throw (IO.userError "the unit arc must be selected in all eleven slots")
  IO.println "PASS automatic multipliers two and one and eleven valid cuts on the two-vertex unit path"
