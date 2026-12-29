import Ram.Engine
namespace Directed.Ram
open Serial Difference Program
variable {N : Type} [Fintype N] [LinearOrder N] (M : N → N → Bool) (D : Arcs N)
    (a b : N)
def boolRows := (squareStore (fun i j => (M i j,0))).1
def hasEdge (B : Store N (Store N Bool)) :=
  let z := atCell false B a b
  let q := test (b,a) D
  (z.1 || q.1, z.2+q.2+4)

theorem has_spec :
    let t := hasEdge D a b (boolRows M)
    (t.1 = true ↔ edge M D a b) ∧
      t.2 ≤ cellFee (Fintype.card N)+(1+4*D.length)+4 := by
  have z := (square_spec (fun i j => (M i j,0)) false (b:=0) (fun _ _ => le_rfl)).2 a b
  have q := test_spec (b,a) D
  simp only [hasEdge,boolRows,z.1,Bool.or_eq_true,q.1,edge,true_and]
  exact Nat.add_le_add_right (Nat.add_le_add z.2 q.2) _

def probe (B : Store N (Store N Bool)) (prev : Store N (Option (List N))) (x : N) :=
  let v := hasEdge D a x B
  let w := get none x prev
  (if v.1 then w.1.map (x :: ·) else none,v.2+w.2+21)

def candidates (prev : Store N (Option (List N))) :=
  let z := hasEdge D a b (boolRows M)
  let t := visit (probe D a (boolRows M) prev) (Ram.ids N)
  ((if a=b ∨ z.1 then [[]] else []) ++ t.1.filterMap id,z.2+t.2+10)

theorem candidate_spec (prev : N → Option (List N)) :
    let t := candidates M D a b (Ram.table (Ram.ids N) prev)
    let r := Fintype.card N
    t.1 = choices (edge M D) Finset.univ b prev a ∧
      t.2 ≤ 12+(r+1)*probeFee r D.length := by
  let r := Fintype.card N
  let s := Ram.table (Ram.ids N) prev
  have p (x : N) : (probe D a (boolRows M) s x).2 ≤ probeFee r D.length-5 := by
    have e := (has_spec M D a x).2
    have q := get_fee none x s
    rw [show s.length = Fintype.card N by simp [s,Ram.table]] at q
    dsimp only [probe,probeFee,r]; omega
  have z := visit_fee (l:=Ram.ids N) (fun i _ => p i)
  have e := has_spec M D a b
  have pos : 5 ≤ probeFee r D.length := by unfold probeFee; omega
  rw [Ram.ids_size,Nat.sub_add_cancel pos] at z
  constructor
  · simp only [candidates,visit_map,List.filterMap_map,Function.comp_def,id_eq,
      probe,get_eq _ _ (Ram.ids_all _),(has_spec ..).1,choices,direct]
    split <;> rfl
  dsimp only [candidates]
  have bnd := e.2
  rw [Nat.succ_mul (Fintype.card N)]
  change (hasEdge D a b (boolRows M)).2 + (visit (probe D a (boolRows M) s) (Ram.ids N)).2 + 10 ≤ _
  unfold r at z
  have lim : (hasEdge D a b (boolRows M)).2 ≤ probeFee (Fintype.card N) D.length := by
    unfold probeFee; omega
  omega
end Directed.Ram
