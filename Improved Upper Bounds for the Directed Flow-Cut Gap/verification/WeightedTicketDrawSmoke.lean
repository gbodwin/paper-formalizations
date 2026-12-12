import DirectedFlowCutGap.MeasuredWeightedTicketDraw

open DirectedFlowCutGap
open BinaryArithmetic

private def half : BinaryRational.Fraction := ⟨[true],[false,true],by decide⟩
private def masses : List (Bits × BinaryRational.Fraction) :=
  [([true,false],half),([false,true],half)]

private def inspect (fuel word : Bits) : IO (Option Bits × Bits × Nat) := do
  let result := MeasuredWeightedTicketDraw.draw masses fuel word
  unless result.steps > 0 do throw (IO.userError "missing recorded work")
  pure (result.label,result.rest,result.used)

def main : IO Unit := do
  let tail := [true,false]
  let first ← inspect [true] ([false,false,false] ++ tail)
  let last ← inspect [true] ([true,true,false] ++ tail)
  let rejected ← inspect [true] ([false,false,true] ++ tail)
  let retried ← inspect [false,true] ([false,false,true,false,false,false] ++ tail)
  let short ← inspect [true] [true]
  let zero ← inspect [] tail
  unless first == (some [true,false],tail,3) do throw (IO.userError "first weighted label")
  unless last == (some [false,true],tail,3) do throw (IO.userError "last weighted label")
  unless rejected == (none,tail,3) do throw (IO.userError "finite rejection")
  unless retried == (some [true,false],tail,6) do throw (IO.userError "second trial")
  unless short == (none,[],1) do throw (IO.userError "exhausted literal input")
  unless zero == (none,tail,0) do throw (IO.userError "zero trials")
  IO.println "PASS weighted first and last literal labels, rejection, retry, short tape and zero trials"
