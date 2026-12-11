import DirectedFlowCutGap.AddressedBisectionService

open DirectedFlowCutGap
open BinaryArithmetic ImmutableReferenceSimulation
open AddressedBisectionService

private def emitted (events : List Event) : Bits :=
  events.filterMap fun event => match event with
    | .emit bit => some bit
    | .request _ => none

private def extendsHeap (old new : BitState 187) : Bool :=
  decide (old.heap = new.heap.take old.heap.length)

private def guarded (old new : BitState 187) (source : Bits) (pc : Nat) : Bool :=
  extendsHeap old new && new.source == source && new.pc.val == pc && new.stack.isEmpty

def main : IO Unit := do
  let upper := (14 : Nat).bits
  let lower := (5 : Nat).bits
  let suffix := [true,false,true]
  let input := FramedBinaryOperands.input upper lower
  let some ready := prepare (input++suffix) (prepareFuel 4) |
    throw (IO.userError "the initial word reader did not stop at the ready label")
  unless ready.state.pc.val == 140 && ready.state.source == suffix &&
      ready.events == input.map Event.request do
    throw (IO.userError "the caller's original literal suffix was consumed")
  let some q1 := query ready.state (queryFuel 4) |
    throw (IO.userError "the first midpoint did not pause")
  unless guarded ready.state q1.state suffix 144 && emitted q1.events == false::(9 : Nat).bits do
    throw (IO.userError "the first midpoint, guard or caller heap was changed")
  let some a1 := resume q1.state true (resumeFuel 4) |
    throw (IO.userError "the accepted midpoint did not lower the upper endpoint")
  unless guarded q1.state a1.state suffix 140 && a1.events == [.request true] do
    throw (IO.userError "the accepted transition consumed more than its supplied bit")
  let some q2 := query a1.state (queryFuel 4) |
    throw (IO.userError "the second midpoint did not pause")
  unless guarded a1.state q2.state suffix 144 && emitted q2.events == false::(7 : Nat).bits do
    throw (IO.userError "the accepted midpoint did not update the next interval")
  let some a2 := resume q2.state false (resumeFuel 4) |
    throw (IO.userError "the rejected midpoint did not advance the lower endpoint")
  unless guarded q2.state a2.state suffix 140 && a2.events == [.request false] do
    throw (IO.userError "the rejected transition consumed more than its supplied bit")
  let some q3 := query a2.state (queryFuel 4) |
    throw (IO.userError "the third midpoint did not pause")
  unless guarded a2.state q3.state suffix 144 && emitted q3.events == false::(8 : Nat).bits do
    throw (IO.userError "the reached successor did not update the next interval")
  let some a3 := resume q3.state false (resumeFuel 4) |
    throw (IO.userError "the final rejection did not advance the endpoint")
  let some final := query a3.state (queryFuel 4) |
    throw (IO.userError "the final interval did not close")
  unless guarded q3.state a3.state suffix 140 && a3.events == [.request false] &&
      guarded a3.state final.state suffix 146 && emitted final.events == [true] do
    throw (IO.userError "closing the final interval consumed a bit or lost a retained state")
  IO.println "PASS three addressed midpoint queries and three answers reuse the heap and preserve the original unread tape"
