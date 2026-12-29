import Directed.EmitPath
namespace Directed.Emit
open Online Fair Maker Height Adaptive Finset
variable {D X V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (L : ℚ) (C : ℕ)

def repeatLog (u : Journal D X) : ℕ → Journal D (List X)
  | 0 => pureOut []
  | k+1 => follow u fun x => follow (repeatLog u k) fun xs => pureOut (x::xs)

theorem repeat_ok {q : D → Prop} {u : Journal D X} {c : Code X} {m : ℕ}
    (e : Faithful q u c m) (k : ℕ) : Faithful q (repeatLog u k) (Maker.copies c k) (k*m) := by
  induction k with
  | zero => exact pure_ok _ _
  | succ k ih =>
    rw [repeatLog,Maker.copies,Nat.succ_mul,Nat.add_comm]
    apply e.bind
    intro x
    simpa only [Nat.add_zero] using! ih.bind (g:=fun xs => pureOut (x::xs))
      (f:=fun xs => .emit (x::xs)) (fun _ => pure_ok _ 0)

def logged : Journal (Frame V L) (Finset V) :=
  let n := Fintype.card V
  follow (repeatLog (pass G (logarithmic n) L) (rounds n*C)) fun xs => pureOut (answer xs)

theorem logged_spec (hn : 0 < Fintype.card V) (hl : 0 < L) :
    Faithful (Good G L) (logged G L C) (algorithm G L C) (steps (Fintype.card V) C) := by
  have e := repeat_ok (pass_spec G (logarithmic _) L (logarithmic_spec hn) hl)
    (rounds (Fintype.card V)*C)
  simpa only [Nat.add_zero] using! e.bind (g:=fun xs => pureOut (answer xs))
    (f:=fun xs => .emit (answer xs)) (fun _ => pure_ok _ 0)

def allowance (n : ℕ) (L : ℚ) (C : ℕ) := steps n C * (n^2 * Poly.size n L)

theorem refinement (hn : 0 < Fintype.card V) (hl : 0 < L) (t : Tape) :
    let n := Fintype.card V
    let z := logged G L C t
    z.2 = (Online.run G L C t).2 ∧
    (∀ d ∈ z.1, Good G L d) ∧
    (z.1.map fun d => d.2.2.length * Poly.size n L).sum ≤ allowance n L C := by
  intro n z
  have e := logged_spec G L C hn hl
  refine ⟨(e.same t).trans ((run_spec G L C).same t).symm,e.valid t,?_⟩
  have bound (l : List (Frame V L)) (h : ∀ d ∈ l, Good G L d) :
      (l.map fun d => d.2.2.length * Poly.size n L).sum ≤ l.length * (n^2 * Poly.size n L) := by
    induction l with
    | nil => simp
    | cons d l ih =>
      obtain ⟨P,_,k,_⟩ := h d (by simp)
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm,k]
      exact Nat.add_le_add (ih (fun y m => h y (List.mem_cons_of_mem _ m)))
        (Nat.mul_le_mul_right _ (card_bound _))
  exact (bound _ (e.valid t)).trans (Nat.mul_le_mul_right _ (e.bound t))
end Directed.Emit
