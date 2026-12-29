import Spanning.RegularEntries

namespace Spanning.Price
open Scan Finset Memory.CPU
variable {n : ℕ}

/-- Read positions from 0 up, deferring the assignment to the return
step. Each step counts one entry, index and length updates, control,
a saved position and one assignment to the name array. -/
def brush (I : Input n) (x : Vertex n) (a : Names n) (i : ℕ) :
    ℕ → Memory.CPU.Task (Names n)
| 0 => ⟨a,1⟩
| d+1 =>
  match I.entry x i with
  | none => ⟨a,4⟩
  | some v =>
    let q := brush I x a (i+1) d
    ⟨Function.update q.val v (some x),q.steps+12⟩

theorem brush_ok (I : Input n) (x : Vertex n) (a : Names n) (i : ℕ)
    (xs : List (Vertex n)) (h : ∀ j, I.entry x (i+j) = xs[j]?) :
    let q := brush I x a i xs.length
    q.val = paint x a xs ∧ q.steps = 12*xs.length+1 := by
  induction xs generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    have e : I.entry x i = some v := h 0
    have t := ih (i+1) (by
      intro j
      rw [Nat.add_assoc,add_comm 1,h]
      rfl)
    dsimp only at t
    simp only [List.length_cons,brush,e,t.1,t.2,paint]
    constructor <;> trivial

def centers (I : Input n) (cut : ℕ) (w : Vertex n → ℕ) :
    List (Vertex n) → Memory.CPU.Task (Names n)
| [] => ⟨fun _ => none,4*n+1⟩
| x::xs =>
  let q := centers I cut w xs
  if w x < cut then ⟨q.val,q.steps+8⟩ else
    let t := brush I x q.val 0 (I.degree x)
    ⟨t.val,q.steps+t.steps+10⟩

theorem centers_ok (I : Input n) (cut : ℕ) (w : Vertex n → ℕ) (xs : List (Vertex n)) :
    let q := centers I cut w xs
    let p := paintAll I (range cut) w xs
    q.val = p.1 ∧ q.steps ≤ 4*n+1+11*xs.length+12*p.2 := by
  induction xs with
  | nil => simp [centers,paintAll]
  | cons x xs ih =>
    dsimp only at ih
    have p := brush_ok I x (centers I cut w xs).val 0 (I.neighbors x)
      (fun j => by simp [Input.entry])
    dsimp only at p
    rw [ih.1] at p
    by_cases h : w x < cut
    · simp only [centers,h,ite_true,paintAll,mem_range,not_true_eq_false,ite_false,ih.1,
        List.length_cons]
      constructor <;> first | trivial | omega
    · simp only [centers,h,ite_false,paintAll,mem_range,not_false_eq_true,ite_true,
        List.length_cons,Input.degree,p.1,p.2,ih.1]
      constructor <;> first | trivial | omega

end Spanning.Price
