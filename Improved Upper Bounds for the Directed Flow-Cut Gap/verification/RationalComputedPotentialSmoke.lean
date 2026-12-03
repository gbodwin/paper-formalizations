import DirectedFlowCutGap.RationalComputedPotential

open DirectedFlowCutGap BinaryArithmetic RationalComputedPotential
open BinaryRational (Fraction zero one)

private def fraction (a b : Nat) (positive : 0 < b) : Fraction :=
  ⟨a.bits,b.bits,by rwa [value_bits]⟩

private def reverseTriangle : Vector (Vector Bool 3) 3 :=
  #v[#v[false,false,false],#v[true,false,false],#v[true,true,false]]

private def mixed : RationalEdgeThresholds.Weights 3 :=
  #v[#v[zero,zero,zero],#v[fraction 2 3 (by decide),zero,zero],#v[one,fraction 1 3 (by decide),zero]]

private def triangleCheck : IO Unit := do
  let H := period mixed
  unless H == 9 && exactFactor reverseTriangle mixed == some 1 do
    throw (IO.userError "reverse triangle factor or denominator is wrong")
  let p := potential reverseTriangle mixed
  unless p 0-p 1 == 6 && p 1-p 2 == 3 && p 0-p 2 == 9 do
    throw (IO.userError "potential did not preserve mixed rational lengths")
  let some cuts := family reverseTriangle mixed |
    throw (IO.userError "computed triangle certificate was rejected")
  unless 0 < cuts.length && cuts.length ≤ 8 do
    throw (IO.userError "invalid triangle horizon")
  for X in cuts do
    unless (2,0) ∈ X && ((2,1) ∈ X || (1,0) ∈ X) do
      throw (IO.userError "one of the two 2-to-0 paths survives")
  let tail := [true,false]
  let width := FairBitWords.width H
  let tape := List.replicate width false ++ tail
  let some ((X,fallback),rest,used) := draw reverseTriangle mixed tape |
    throw (IO.userError "computed certificate did not draw")
  unless !fallback && rest == tail && used == width &&
      (2,0) ∈ X && ((2,1) ∈ X || (1,0) ∈ X) do
    throw (IO.userError "wrong reverse-triangle tape or cut")
  let inconsistent : RationalEdgeThresholds.Weights 3 := mixed.set 2 (mixed[2].set 0 (fraction 2 3 (by decide)))
  unless !recognizes reverseTriangle inconsistent && exactFactor reverseTriangle inconsistent == none &&
      (draw reverseTriangle inconsistent tape).isNone do
    throw (IO.userError "inconsistent triangle certificate was accepted")
  IO.println s!"PASS discovered reversed mixed-denominator potential at period {H}, exact factor one, both paths hit and exact tape, inconsistent input declined"

private def dense : Vector (Vector Bool 4) 4 :=
  #v[#v[false,true,true,true],#v[false,false,true,true],
    #v[false,false,false,true],#v[false,false,false,false]]

private def denseCheck : IO Unit := do
  let p := fun i : Fin 4 => (#v[0,1,999999999,1000000001] : Vector Nat 4)[i.val]
  let w : RationalEdgeThresholds.Weights 4 := Vector.ofFn fun u => Vector.ofFn fun v =>
    if dense[u.val][v.val] then fraction (p v-p u) 1000000000 (by decide) else zero
  unless recognizes dense w && exactFactor dense w == some 1 do
    throw (IO.userError "dense potential discovery failed")
  let some cuts := family dense w |
    throw (IO.userError "computed dense certificate was rejected")
  unless 0 < cuts.length && cuts.length ≤ 10 do
    throw (IO.userError "invalid dense horizon")
  for X in cuts do
    unless (0,3) ∈ X && ((0,1) ∈ X || (1,3) ∈ X) &&
        ((0,2) ∈ X || (2,3) ∈ X) && ((0,1) ∈ X || (1,2) ∈ X || (2,3) ∈ X) &&
        (1,3) ∈ X && ((1,2) ∈ X || (2,3) ∈ X) do
      throw (IO.userError "a threshold path survives")
  let H := period w
  let potential := RationalComputedPotential.potential dense w
  for u in List.finRange 4 do
    for v in List.finRange 4 do
      let count := cuts.countP (fun X => decide ((u,v) ∈ X))
      unless H*count ≤ 2*cuts.length*(potential v-potential u) do
        throw (IO.userError "an arc exceeds the factor-two marginal")
  IO.println s!"PASS discovered dense potential at a {H.size}-bit period, exact factor one and {cuts.length} cuts, all six paths and every arc cap checked"

def main : IO Unit := do
  triangleCheck
  denseCheck
  let loop : Vector (Vector Bool 1) 1 := #v[#v[true]]
  unless exactFactor loop #v[#v[zero]] == some 0 && exactFactor loop #v[#v[one]] == none do
    throw (IO.userError "loop certificate edge cases are wrong")
  IO.println "PASS zero loop factor zero, positive loop certificate declined"
