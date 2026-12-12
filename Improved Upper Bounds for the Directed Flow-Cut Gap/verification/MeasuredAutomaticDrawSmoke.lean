import DirectedFlowCutGap.MeasuredAutomaticDraw

open DirectedFlowCutGap
open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredRescaleWire (encode)
open MeasuredAutomaticDraw (draw bitsNeeded)
open MeasuredAutomaticMultiplier (run)

private def half : BinaryRational.Fraction := ⟨[true,false],[false,true,false],by decide⟩
private def unit := BinaryRational.one
private def zero := BinaryRational.zero

private def params {n : ℕ} (A : Adjacency n) (w : Weights n) (mass : ℚ≥0)
    (support : ℕ) (gate : Bool) (m : ℕ) (B : ℕ) : Bool :=
  let q := MeasuredAutomaticMass.compute A w
  let r := run A w
  q.1.1.value == mass && q.1.2.value == support && r.1 == (gate,m) &&
    r.1.2 == TotalMassClipping.multiplier A w && 0 < q.2 && q.2 < r.2 &&
    r.2 ≤ MeasuredAutomaticMultiplier.total n B

private def check (source tape suffix : Bits) (A : Adjacency 2) : Bool :=
  let current := draw source tape
  let reference := AutomaticBinaryDraw.draw source tape
  match current.1.bind MeasuredPairedOutputCodec.readEdge with
  | some ⟨2,.cut mask,rest⟩ => mask == A && rest == suffix &&
      current.1 == reference.1 && reference.2 < current.2 &&
      current.2 == reference.2 + MeasuredAutomaticScan.parameterCharge source
  | _ => false

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let Z : Adjacency 2 := #v[#v[false,false],#v[false,false]]
  let all : Adjacency 2 := #v[#v[true,true],#v[true,true]]
  let w : Weights 2 := #v[#v[unit,half],#v[half,zero]]
  let v : Weights 2 := #v[#v[zero,half],#v[half,zero]]
  unless params (n := 0) #v[] #v[] 0 1 false 1 0 &&
      params (n := 1) #v[#v[true]] #v[#v[unit]] 1 1 true 2 1 &&
      params Z w 0 1 false 1 3 && params A w (1/2) 1 false 1 3 &&
      params all v 1 2 true 4 3 && params all w 2 3 true 2 3 &&
      params all (Vector.replicate 2 (Vector.replicate 2 unit)) 4 4 true 1 1 do
    throw (IO.userError "mass, clamped support, unit guard, multiplier or charge failed")
  IO.println "PASS padded halves, absent arcs, zeros, zero dimension and a loop give the exact guard and multipliers one, two and four"
  let source := encode A (Vector.replicate 2 (Vector.replicate 2 unit))
  let suffix := [false,true,false]
  let first := List.replicate 16 false ++ suffix
  let last := List.replicate 16 true ++ suffix
  unless bitsNeeded source == 16 && check source first (first.drop 4) A && check source last suffix A do
    throw (IO.userError "the exact mask, suffix or added fee changed")
  IO.println "PASS unit-path draws keep every output bit and add exactly one parameter charge on success and default"
  unless check (encode A w) (true::suffix) suffix Z && (draw source []).1.isNone &&
      (draw [] first).1.isNone && (draw [] first).2 == (AutomaticBinaryDraw.draw [] first).2 do
    throw (IO.userError "subunit, short tape or malformed case failed")
  IO.println "PASS subunit input pays for the guard and returns an empty mask while malformed data incurs no parameter fee"
