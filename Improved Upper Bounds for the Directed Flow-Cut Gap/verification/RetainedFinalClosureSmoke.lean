import DirectedFlowCutGap.MeasuredDirectDemandClosure

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open MeasuredDirectDemandClosure (packedChecks packedChecksFromFlags)

private def chain : Adjacency 4 :=
  #v[#v[false,true,false,false], #v[false,false,true,false],
     #v[false,false,false,true], #v[false,false,false,false]]

private def removed : Adjacency 4 :=
  #v[#v[false,false,false,false], #v[false,false,true,false],
     #v[false,false,false,false], #v[false,false,false,false]]

private def empty : Adjacency 4 :=
  #v[#v[false,false,false,false], #v[false,false,false,false],
     #v[false,false,false,false], #v[false,false,false,false]]

private def read (A : Adjacency 4) (e : Fin 4 × Fin 4) : Bool × Nat :=
  (A[e.1.val][e.2.val], 5)

private def observations : List (Bool × Nat) :=
  [packedChecks chain [(0,3),(0,3)] removed,
   packedChecks chain [(0,3),(1,1),(0,3)] removed,
   packedChecks chain [(0,3)] empty,
   packedChecksFromFlags [(0,3),(0,3)] (read chain) (read removed),
   packedChecksFromFlags [(0,3),(1,1),(0,3)] (read chain) (read removed),
   packedChecksFromFlags [(0,3)] (read chain) (read empty)]

def main : IO Unit := do
  unless observations == [(true, 82586173), (false, 82679651), (false, 83054147), (true, 67231031), (false, 67324509), (false, 67699005)] do
    throw (IO.userError "retained final closure changed a decision or recorded fee")
  IO.println "PASS retained final closure preserves ordered decisions and exact fees"
