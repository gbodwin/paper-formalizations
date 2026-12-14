import OnlineReachabilityPreservers.TangleResample

/-! Exact rate of a simultaneous event on any ordered forest of comparisons.
The paths labelling the edges need not be different. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tangle
open Finset Raffle
variable {V I Ω : Type*} [DecidableEq V] [Fintype V] [Fintype Ω] [Nonempty Ω]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)}

abbrev Step (I V : Type*) := I × V × V

def Avoids (x : V) (es : List (Step I V)) :=
  ∀ e ∈ es, x ≠ e.2.1 ∧ x ≠ e.2.2

def Forest : List (Step I V) → Prop
  | [] => True
  | (_,x,y)::es => x ≠ y ∧ Avoids x es ∧ Forest es

def event (c : ∀ i, Ω → Fin (q i)) : List (Step I V) → (V → Ω) → ℕ
  | [],_ => 1
  | (i,x,y)::es,f => if c i (f x) = c i (f y) then event c es f else 0

def factor (q : I → ℕ) (es : List (Step I V)) := (es.map fun e => q e.1).prod

omit [Fintype V] [Fintype Ω] [Nonempty Ω] in
theorem unchanged {es : List (Step I V)} {x : V} (h : Avoids x es)
    (f : V → Ω) (z : Ω) : event c es (Function.update f x z) = event c es f := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i,y,w⟩ := e
    obtain ⟨a,b⟩ := h (i,y,w) List.mem_cons_self
    rw [event,event,Function.update_of_ne a.symm,Function.update_of_ne b.symm,
      ih (fun e h' => h e (List.mem_cons_of_mem _ h'))]

theorem count (ok : Balanced c u) {es : List (Step I V)} (forest : Forest es) :
    factor q es * (∑ f, event c es f) = Fintype.card (V → Ω) := by
  induction es with
  | nil => simp [factor,event]
  | cons e es ih =>
    obtain ⟨i,x,y⟩ := e
    rw [Forest] at forest
    have a := leaf ok i forest.1 (event c es) (unchanged forest.2.1)
    rw [show factor q ((i,x,y)::es) = q i * factor q es from rfl,mul_comm (q i),mul_assoc]
    simp only [event,a,ih forest.2.2]

end OnlineReachabilityPreservers.Tangle
