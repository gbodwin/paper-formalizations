import DirectedFlowCutGap.ShortFamilyOriginalFactor

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (checkDemandCut)
open AutomaticDistanceDiscount (choose demands)
open ShortFamilySearch (run)

private def chain : Adjacency 3 :=
  Vector.ofFn fun i => Vector.ofFn fun j => i.val+1 == j.val

private def w : Weights 3 :=
  Vector.replicate 3 (Vector.replicate 3 ⟨[true],(2 : ℕ).bits,by decide⟩)

def main : IO Unit := do
  let A := chain
  let D := demands A w
  let z := run A w 3
  let L := z.value
  let a := L.countP fun X => decide ((0,1) ∈ X)
  let b := L.countP fun X => decide ((1,2) ∈ X)
  unless (choose A w).isNone && z.level == 1 && z.calls == 2 && L.length == 37 &&
      min a b == 18 && max a b == 19 &&
      L.all (fun X => X.card == 1 && checkDemandCut A D X) do
    throw (IO.userError "bare chain search or cut counts changed")
  IO.println "PASS two probes recover 37 cuts split 18 and 19 on the bare chain declined by every distance discount"
  unless (ShortListTrial.run A w (fun _ => 1/4) 3).isNone do
    throw (IO.userError "a forbidden-only path unexpectedly passed")
  IO.println "PASS refusal for target one quarter at length three excludes a short witness"
  let empty : Adjacency 3 := Vector.replicate 3 (Vector.replicate 3 false)
  let zero := run empty w 3
  unless zero.level == 0 && zero.calls == 2 && zero.value.length == 37 &&
      zero.value.all (fun X => X == ∅) do
    throw (IO.userError "empty instance did not reach zero")
  IO.println "PASS the empty graph reaches level zero with 37 empty cuts"
  let tiny : Adjacency 0 := Vector.ofFn fun _ => Vector.ofFn fun _ => false
  let tinyW : Weights 0 := Vector.ofFn fun _ => Vector.ofFn fun _ => BinaryRational.zero
  let base := run tiny tinyW 1
  unless base.level == 0 && base.calls == 0 && base.value == [∅] do
    throw (IO.userError "zero-vertex fallback changed")
  IO.println "PASS zero vertices return the initial singleton without pricing"
