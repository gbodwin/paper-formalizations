import DirectedFlowCutGap.AddressedPairedVertex
import DirectedFlowCutGap.AddressedPairedEdge

open DirectedFlowCutGap BinaryArithmetic
open PhysicalCoverAccess (Read)

private def read (expected output : Bool) : Bits → Read (Bool × Bits)
  | bit::rest => if bit==expected then (some (output,rest),7) else (none,5)
  | [] => (none,4)

private def price (cut : Bool) : BinaryRational.Fraction × ℕ :=
  if cut then (BinaryRational.one,2) else (⟨[false,true],[true],by decide⟩,3)

private def checkSelection : IO Unit := do
  let rest : Bits := [true,false]
  let result := MeasuredPairedCutSearch.run price (read true false) (read false true) (true::false::rest)
  let rejected := MeasuredPairedCutSearch.run price (read true false) (read false true) (true::true::rest)
  unless result.1 == some (true,rest) && result.2 > 14 && rejected.1.isNone && rejected.2 == 20 do
    throw (IO.userError "the paired search changed the original price, random suffix, or rejection charge")
  IO.println "PASS measured selection takes the cheaper second cut and keeps both attempts' work on rejection"

private def checkWires : IO Unit := do
  let tape := [true,false,true]
  let vertex : BinaryFractionalGuesses.Input 0 := ⟨#v[],[],#v[]⟩
  let edge : EncodedEdgeInput.Input 0 := ⟨#v[],[],#v[]⟩
  let v := AddressedPairedVertex.run 0 (PhysicalSourceDispatch.input vertex) tape
  let e := AddressedPairedEdge.run 0 (EncodedEdgeInput.encode edge) tape
  let some ⟨n,.cut mask,suffix⟩ := v.1 | throw (IO.userError "paired vertex input returned no cut")
  let some ⟨m,.cut edges,tail⟩ := e.1 | throw (IO.userError "paired edge input returned no cut")
  unless n == 0 && m == 0 && mask.toList.isEmpty && edges.toList.isEmpty &&
      suffix == tape && tail == tape && v.2 > 0 && e.2 > 0 do
    throw (IO.userError "paired original sources changed the empty cuts or unread tape")
  IO.println "PASS both paired compact original inputs return the exact empty cuts and unread tape"
  let v := AddressedPairedVertex.run 0 [true] tape
  let e := AddressedPairedEdge.run 0 [true] tape
  unless v.1.isNone && e.1.isNone && v.2 > 0 && e.2 > 0 do
    throw (IO.userError "paired original source truncation lost its charge")
  IO.println "PASS both paired compact original inputs keep their framing charge on literal truncation"

def main : IO Unit := do
  checkSelection
  checkWires
