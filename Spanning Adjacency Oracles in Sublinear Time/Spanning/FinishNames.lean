import Spanning.PaintRow

namespace Spanning.Price
open Scan Finset Memory.CPU Prepare
variable {n : ℕ}

def finishNames (w : Vertex n → ℕ) (cut : ℕ) (a : Names n) :
    List (Vertex n) → Memory.CPU.Task (Vertex n → Vertex n)
| [] => ⟨id,1⟩
| v::vs =>
  let q := finishNames w cut a vs
  let c := if w v < cut then (a v).getD v else v
  ⟨Function.update q.val v c,q.steps+12⟩

theorem finish_steps (w : Vertex n → ℕ) (cut : ℕ) (a : Names n) (xs : List (Vertex n)) :
    let q := finishNames w cut a xs
    q.steps = 12*xs.length+1 ∧ ∀ v ∈ xs, q.val v = (install (range cut) w a v).getD v := by
  induction xs with
  | nil => simp [finishNames]
  | cons x xs ih =>
    dsimp only at ih
    rw [finishNames,List.length_cons]
    refine ⟨?_,?_⟩
    · dsimp only
      rw [ih.1]
      omega
    · intro v h
      by_cases e : v = x
      · subst v
        by_cases p : w x < cut <;> simp [p,Scan.install]
      · dsimp only
        rw [Function.update_of_ne e]
        exact ih.2 v ((List.mem_cons.mp h).resolve_left e)

noncomputable def names (I : Input n) (D C : ℕ) (w : Vertex n → ℕ) :=
  let cut := D-100*C*Nat.clog 2 n
  let a := centers I cut w univ.toList
  let b := finishNames w cut a.val (List.finRange n)
  (⟨b.val,a.steps+b.steps+6⟩ : Memory.CPU.Task (Vertex n → Vertex n))

theorem names_cost (I : Input n) (D C : ℕ) (w : Vertex n → ℕ) :
    let a := names I D C w
    a.val = labels I D C w ∧ a.steps ≤ 27*n+8+12*(paintedRows I D C w).2 := by
  let cut := D-100*C*Nat.clog 2 n
  have t := centers_ok I cut w univ.toList
  dsimp only at t
  have u := finish_steps w cut (centers I cut w univ.toList).val (List.finRange n)
  dsimp only at u
  refine ⟨?_,?_⟩
  · funext v
    exact (u.2 v (List.mem_finRange _)).trans (by rw [t.1]; rfl)
  · rw [length_toList,card_univ,Fintype.card_fin] at t
    rw [List.length_finRange] at u
    simp only [names,paintedRows,Prepare.reject]
    unfold cut at t u
    omega

end Spanning.Price
