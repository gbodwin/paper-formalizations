import EpicFail.FourCost

/- A finite regression test, separate from the universal proofs.
An edge can be absent, present and surviving, or present and failed. -/
namespace FourCheck
open EpicFail EpicFail.Search EpicFail.Search.Segments
abbrev U := Fin 4
def vertices : List U := [0,1,2,3]
def universeEdges : List (Sym2 U) := [s(0,1),s(0,2),s(0,3),s(1,2),s(1,3),s(2,3)]
def configs := universeEdges.sublists.flatMap fun g => g.sublists.map fun f => (g,f)
def cutoffs : List (ℕ × ℕ) := [(1,0),(2,1),(3,1),(3,2),(4,3)]
def paths : List (List U) := [[3],[1,3],[2,3],[1,2,3],[2,1,3]]

def bad (g f : List (Sym2 U)) (t k : ℕ) (l : List U) (d : ℕ) : Bool :=
  let es := Odd.edges 0 l
  es.all (fun e => g.contains e) &&
  ((d == 1 && l.length ≤ t) || (d == 2 && 2 ≤ l.length && l.length ≤ k)) &&
  (es.filter (fun e => f.contains e)).length < d

def check (g f : List (Sym2 U)) (t k : ℕ) : Bool :=
  let r := measured g.toFinset vertices 0 3 t k f
  let result := four g.toFinset vertices 0 3 t k f
  let feasible := !(paths.any fun l => bad g f t k l 1 || bad g f t k l 2)
  result == r.1 && r.2 ≤ (4*f.length+1)*bfsCost vertices.length &&
    feasible == result.isNone && feasible == (test g.toFinset vertices 0 3 t k f).isNone &&
    match result with
    | none => true
    | some (l,d) => paths.contains l && bad g f t k l d

#eval (configs.length,cutoffs.length, configs.length*cutoffs.length)
#eval configs.all fun (g,f) => cutoffs.all fun (t,k) => check g f t k
#eval raw (∅ : Edges U) vertices 0 3 2 s(0,3)
#eval four {s(0,3)} vertices 0 3 3 2 [s(0,3)]
#eval four {s(0,2),s(2,1),s(1,3)} vertices 0 3 4 3 [s(1,2)]
end FourCheck
