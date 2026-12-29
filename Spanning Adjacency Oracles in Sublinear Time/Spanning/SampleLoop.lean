import Spanning.RegularEntries

namespace Spanning.Price
open Shuffle Memory.CPU
variable {n : ℕ}

/-- All ranks are read from the finite prefix produced by the lottery.
A step reads the rank, loads two positions and the incidence, writes the
scratch cell, emits one identifier, and restores the overwritten cell.
The remaining charge covers control, offsets and saving local values. -/
def walk (I : Input n) (v : Vertex n) (a : ℕ → ℕ) (b : ℕ) :
    ℕ → List ℕ → Memory.CPU.Task (Report (Vertex n))
| 0,_ => ⟨⟨[],a,0⟩,1⟩
| _+1,[] => ⟨⟨[],a,0⟩,2⟩
| k+1,i::is =>
  let old := a (b+i)
  match I.entry v old with
  | none => ⟨⟨[],a,1⟩,10⟩
  | some x =>
    let q := walk I v (step a b i) (b+1) k is
    ⟨⟨x::q.val.out,Function.update q.val.mem (b+i) old,1+q.val.queries⟩,q.steps+24⟩

theorem walk_ok (I : Input n) (v : Vertex n) (a : ℕ → ℕ) (b k : ℕ) (t : List ℕ) :
    let q := walk I v a b k t
    q.val = Shuffle.read (I.entry v) a b (fun _ => false) (t.take k) ∧
      q.steps ≤ 24*q.val.queries+2 := by
  induction k generalizing a b t with
  | zero => exact ⟨rfl,by dsimp only [walk]; omega⟩
  | succ k ih =>
    cases t with
    | nil => exact ⟨rfl,le_rfl⟩
    | cons i is =>
      have g := ih (step a b i) (b+1) is
      dsimp only at g
      simp only [walk,Shuffle.read,List.take_succ_cons]
      cases h : I.entry v (a (b+i)) with
      | none => exact ⟨rfl,by dsimp only [walk]; omega⟩
      | some x =>
        dsimp only
        refine ⟨?_,by omega⟩
        rw [g.1]
        rfl

theorem walk_sample (I : Input n) (v : Vertex n) (k : ℕ) (t : List ℕ) :
    let q := walk I v id 0 k t
    q.val = sample I v k t ∧ q.steps ≤ 24*(sample I v k t).queries+2 := by
  have h := walk_ok I v id 0 k t
  exact ⟨h.1,h.2.trans_eq (by rw [h.1]; rfl)⟩

end Spanning.Price
