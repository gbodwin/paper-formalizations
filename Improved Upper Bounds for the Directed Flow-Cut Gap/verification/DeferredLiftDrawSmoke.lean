import DirectedFlowCutGap.DeferredLiftDraw

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredRescaleWire (encode)
open SelectedResidualDraw (Cut lift drawCuts)
open DeferredLiftDraw (draw)
open DirectDemandWire (mask)

private def path (n : ℕ) : Adjacency n :=
  Vector.ofFn fun u => Vector.ofFn fun v => decide (u.val+1=v.val)

def main : IO Unit := do
  let paid := mask ({(0,1)} : Cut 3)
  let cuts : List (Cut 3) := [∅,{(1,2)},{(0,1),(2,0)}]
  for i in List.range 16 do
    let bits := (List.range 4).map (fun k => i.testBit k)
    for k in List.range 6 do
      let tape := if k == 5 then bits ++ [false,true] else bits.take k
      let late := drawCuts paid cuts tape
      let old := AddressedRationalCycleWire.drawCuts (cuts.map (lift paid)) tape
      unless late.1 == old.1 && late.2 ≤ old.2 + SelectedResidualMask.budget 3 do
        throw (IO.userError "a prefix changed output or exceeded the fee envelope")
  IO.println "PASS all 16 four-bit words agree with eager lifting at each prefix and with a two-bit suffix"
  let defaultTape := [true,true,true,true,false]
  let some ((X,flag),rest,used) := (MeasuredDefaultFamilySampler.draw cuts (by decide) defaultTape).1 |
    throw (IO.userError "missing default")
  let some ⟨3,.cut fallback,suffix⟩ := (drawCuts paid cuts defaultTape).1.bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError "missing default mask")
  let some ⟨3,.cut accepted,tail⟩ := (drawCuts paid cuts [true,false,true]).1.bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError "missing ordinary mask")
  unless flag && X == ∅ && used == 4 && rest == [false] && suffix == rest &&
      fallback == paid && accepted == path 3 && tail == [true] do
    throw (IO.userError "default flag, selected residual or offset changed")
  IO.println "PASS two rejections keep the paid mask at offset four and a direct hit adds the selected residual at offset two"
  let w : Weights 3 := Vector.ofFn fun u => Vector.ofFn fun _ =>
    if u.val == 0 then ⟨[true],(40 : ℕ).bits,by decide⟩ else ⟨[true],(41 : ℕ).bits,by decide⟩
  let plan := SelectedRowPlan.build (path 3) w 1
  unless plan.1.2 == paid && plan.2 > 0 do
    throw (IO.userError "paid light boundary changed")
  IO.println "PASS the prepared mask pays the actual arc at one fortieth and excludes one forty-first and nonarcs"
  let A := path 2
  let source := encode A (Vector.replicate 2 (Vector.replicate 2 BinaryRational.one))
  let cheap := encode A (Vector.replicate 2 (Vector.replicate 2 BinaryRational.zero))
  let tape := List.replicate 16 true ++ [false,true]
  unless (draw source tape).1.isSome && (draw source tape).1 == (MeasuredRoundDraw.draw source tape).1 &&
      (draw cheap tape).1.isSome && (draw cheap tape).1 == (MeasuredRoundDraw.draw cheap tape).1 &&
      (draw [] tape).1.isNone && (draw source []).1.isNone do
    throw (IO.userError "literal frame dispatch changed")
  IO.println "PASS deferred literal drawing preserves active and inactive encodings and rejects malformed input and missing tape"
