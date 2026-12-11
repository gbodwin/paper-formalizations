import DirectedFlowCutGap.MeasuredRawFactorTrial

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open BinaryArithmetic (Bits value)

private def cycle : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]

private def w : Weights 3 :=
  let half : BinaryRational.Fraction := ⟨[true],[false,true],by decide⟩
  Vector.ofFn fun s => Vector.ofFn fun t => if cycle[s.val][t.val] then half else BinaryRational.zero

private def sameRows {m : Nat} (raw typed : List (RationalFourierMotzkin.Row m)) : Bool :=
  raw.length == typed.length && (raw.zip typed).all (fun (a,b) =>
    a.constant == b.constant && (List.finRange m).all (fun i => a.coeff i == b.coeff i))

def main : IO Unit := do
  let support := MeasuredFallbackSupport.build cycle w
  let masks := (MeasuredFallbackCutEnumeration.buildPreparedMasks cycle (demands cycle w) support.zero).1
  let coords := Vector.ofFn (RationalInstanceEdgeFactor.supportCoordinates cycle w)
  let test (word : Bits) (accepted : Bool) : IO Unit := do
    let raw := MeasuredFallbackCoordinateReads.buildWord cycle w coords masks word
    let typed := MeasuredFallbackCoordinateReads.build cycle w coords masks (value word)
    let solved := MeasuredRawFactorTrial.trial cycle w coords masks word
    unless sameRows (raw.rows.map MeasuredRationalRows.Row.decode) (typed.rows.map MeasuredRationalRows.Row.decode) &&
        raw.coordinateWork == typed.coordinateWork && solved.1 == accepted && solved.2 > 0 do
      throw (IO.userError "a literal factor word changed the rows, coordinate addresses or trial result")
  test [] false
  test [true,false,false] false
  test [false,true,false,false] true
  IO.println "PASS raw zero and padded factor words preserve the exact odd-cycle trial rows and decisions"
