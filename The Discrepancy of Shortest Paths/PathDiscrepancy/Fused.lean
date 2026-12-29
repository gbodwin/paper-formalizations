import PathDiscrepancy.Executable

/-! Share the cleaned tail and its accumulated charge, avoiding a
second computation of each suffix when the accounting data is requested. -/
namespace PathDiscrepancy.Search.Word
variable {V : Type*} [DecidableEq V] {d : ℕ}

def tidy : List V → List V × ℕ
  | [] => ([],0)
  | x::xs =>
    let (q,c) := tidy xs
    (if x ∈ q then cut x q else x::q,c+1+2*q.length)

theorem tidy_eq (p : List V) : tidy p = (clean p,cleanWork p) := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp only [tidy,ih,clean,cleanWork]

def fusedPair (a : V → V → Prop) [DecidableRel a] (u : V → V → BitVec d)
    (L : List V) (x y : V) :=
  let (T,bill) := build a u L y L.length
  let (p,c) := step a u y T x
  let (q,charge) := tidy p
  (q,bill+c+charge)

def fused (a : V → V → Prop) [DecidableRel a] (u : V → V → BitVec d) (L : List V) :=
  let outs := L.map fun x => L.map fun y => fusedPair a u L x y
  (outs.flatMap fun t => t.map Prod.fst,(outs.map (fun t => (t.map Prod.snd).sum)).sum)

theorem fused_eq (a : V → V → Prop) [DecidableRel a] (u : V → V → BitVec d) (L : List V) :
    fused a u L = run a u L := by
  simp only [fused,run,fusedPair,pair,tidy_eq]

end PathDiscrepancy.Search.Word
