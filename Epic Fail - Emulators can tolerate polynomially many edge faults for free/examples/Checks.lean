import EpicFail.Ram
import EpicFail.Complexity

/-! Optional executable checks. The mathematical proofs do not depend on these examples. -/
namespace EpicExamples
open EpicFail EpicFail.Search

def nodes : List Nat := [0,1,2,3]
def complete : List (Sym2 Nat) := [s(0,1),s(0,2),s(0,3),s(1,2),s(1,3),s(2,3)]
def triangle : Edges Nat := {s(0,1),s(0,2),s(1,2)}
def direct : Edges Nat := {s(0,1)}

#eval test direct nodes 0 1 3 2 [s(0,1)]
#eval test triangle nodes 0 1 3 2 [s(0,1),s(0,2)]
#eval (approx triangle nodes 0 1 3 2).card
#eval (build nodes 3 0 complete).card
#eval (build nodes 3 1 complete).card
#eval ((buildC nodes 3 1 complete).1.card,(buildC nodes 3 1 complete).2)
#eval complete.length * loopCost nodes.length complete.length

def cmp (a b : Sym2 Nat) := decide ((ends b).1 + (ends b).2 ≤ (ends a).1 + (ends a).2)
#eval (Work.order cmp complete).1.map fun e => (ends e).1 + (ends e).2
#eval (Work.construct (fun _ _ => true) nodes 3 0 complete).1.length
#eval (Work.construct (fun _ _ => true) nodes 3 1 complete).1.length
#eval (Work.construct cmp nodes 3 1 complete).2
#eval Work.total 4 6
#eval (Work.check [s(0,1)] nodes 0 1 3 2 [s(0,1)]).1
#eval (Work.cut complete nodes 0 1 3 2).1.length

end EpicExamples
