import DirectedFlowCutGap.MeasuredUniformCycleFactor

open DirectedFlowCutGap
open BinaryArithmetic (Bits)

private def padded (number zeros : ℕ) : Bits := number.bits ++ List.replicate zeros false

def main : IO Unit := do
  for (num,den,expected) in [(1,3,1),(1,4,2),(2,7,1),(1,18,0)] do
    let n := padded 18 23
    let a := padded num 31
    let b := padded den 27
    let width := max n.length (max a.length b.length)
    let reached := MeasuredUniformCycleFactor.evaluate n a b
    let canonical := MeasuredUniformCycleFactor.evaluate (18 : ℕ).bits num.bits den.bits
    unless reached.1 == expected && canonical.1 == reached.1 &&
        UniformRationalCycleFactor.exactFactor 18 num den == reached.1 &&
        reached.2 ≤ 4000*(width+2)^2 && reached.2 > 0 do
      throw (IO.userError "the binary factor result or charge disagreed with its certificate")
    IO.println s!"PASS padded binary cycle factor at {num}/{den} is {reached.1}, charge {reached.2} versus {canonical.2} canonical"
