import Spanning.SampleLoop

namespace Spanning.Price
open Shuffle Memory.CPU Finset
variable {n : ℕ}

theorem emitted (I : Input n) (v : Vertex n) (a : ℕ → ℕ) (b k : ℕ) (t : List ℕ) :
    let q := walk I v a b k t
    q.val.out.length ≤ q.val.queries := by
  induction k generalizing a b t with
  | zero => exact le_rfl
  | succ k ih =>
    cases t with
    | nil => exact le_rfl
    | cons i is =>
      have g := ih (step a b i) (b+1) is
      dsimp only at g
      rw [walk]
      split
      · exact Nat.zero_le _
      · dsimp only [List.length_cons]
        omega

/-- Write each pair at the head of the remaining list.
There is no traversal of the accumulated suffix. -/
def prepend (v : Vertex n) (tail : List (Edge n)) :
    List (Vertex n) → Memory.CPU.Task (List (Edge n))
| [] => ⟨tail,1⟩
| x::xs =>
  let q := prepend v tail xs
  ⟨(v,x)::q.val,q.steps+9⟩

theorem prepend_exact (v : Vertex n) (tail : List (Edge n)) (xs : List (Vertex n)) :
    (prepend v tail xs).val = xs.map (fun x => (v,x)) ++ tail ∧
      (prepend v tail xs).steps = 9*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [prepend,ih.1,ih.2,List.map_cons,List.cons_append,List.length_cons]
    constructor <;> trivial

def collect (I : Input n) (k : ℕ) (t : Vertex n → List ℕ) :
    List (Vertex n) → Memory.CPU.Task (List (Edge n))
| [] => ⟨[],1⟩
| v::vs =>
  let tail := collect I k t vs
  let xs := walk I v id 0 k (t v)
  let q := prepend v tail.val xs.val.out
  ⟨q.val,tail.steps+xs.steps+q.steps+10⟩

theorem collect_ok (I : Input n) (k : ℕ) (t : Vertex n → List ℕ)
    (vs : List (Vertex n)) (nd : vs.Nodup) :
    let q := collect I k t vs
    q.val = emitEdges (fun v => (sample I v k (t v)).out) vs ∧
    q.steps ≤ 13*vs.length + 1 + 33*∑ v ∈ vs.toFinset, (sample I v k (t v)).queries := by
  induction vs with
  | nil => simp [collect,emitEdges]
  | cons v vs ih =>
    obtain ⟨no,d⟩ := List.nodup_cons.mp nd
    have a := ih d
    have e := walk_sample I v k (t v)
    have l := emitted I v id 0 k (t v)
    dsimp only at a e l
    rw [e.1] at l
    rw [List.toFinset_cons,sum_insert (by simpa using no)]
    simp only [collect,(prepend_exact ..).1,(prepend_exact ..).2,e.1,a.1,List.length_cons]
    exact ⟨rfl,by omega⟩

end Spanning.Price
