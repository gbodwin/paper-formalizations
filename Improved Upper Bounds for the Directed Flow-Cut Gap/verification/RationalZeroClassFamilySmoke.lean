import DirectedFlowCutGap.RationalZeroClassFamily

open DirectedFlowCutGap BinaryRational BinaryArithmetic

private def two : Fraction := ⟨[false,true],[true],by decide⟩
private def three : Fraction := ⟨[true,true],[true],by decide⟩
private def threeHalves : Fraction := ⟨[true,true],[false,true],by decide⟩

def main : IO Unit := do
  let A : BinaryFractionalWalkOracle.Adjacency 4 :=
    #v[#v[false,true,true,true],#v[true,false,true,true],#v[false,false,false,true],#v[false,false,true,false]]
  let w : RationalEdgeThresholds.Weights 4 :=
    #v[#v[one,zero,threeHalves,two],#v[zero,one,three,one],#v[one,one,one,zero],#v[one,one,zero,one]]
  let Q := RationalZeroContraction.run A w
  let kept := Q.weights[0][2]
  unless Q.representatives.toList.map Fin.val == [0,0,2,2] &&
    Q.adjacency.toList.map Vector.toList ==
      [[false,false,true,false],[false,false,false,false],[false,false,false,false],[false,false,false,false]] &&
    kept.num == one.num && kept.den == one.den do
    throw (IO.userError "the quotient changed a class, arc or minimum binary length")
  IO.println "PASS four original arcs form one bundle with minimum binary length one"
  let tape : Bits := List.replicate 64 false ++ [true,false,true]
  let some ((some cut,paid),(rest,used)) := RationalZeroClassFamily.draw A w 1 tape |
    throw (IO.userError "the contracted family had no selected cut")
  let expected : Finset (Fin 4 × Fin 4) := {(0,2),(0,3),(1,2),(1,3)}
  unless cut==expected && rest==tape.drop used && paid>0 do
    throw (IO.userError "the lifted draw failed to return the four original arcs and exact unread tape")
  IO.println "PASS the literal draw lifts the one bundled cut to all four original arcs and preserves the unread tape"
