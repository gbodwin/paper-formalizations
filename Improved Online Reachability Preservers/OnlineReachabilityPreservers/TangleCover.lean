import OnlineReachabilityPreservers.TangleShortcut

/-! A return can be intercepted by a forest of critical comparisons.
One designated incidence on the walk or its closing comparison is enough. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tangle
open Finset Raffle
local notation "Before" => SourceAudit.BeforeIn
variable {V I Ω T : Type*} [DecidableEq V]
  {q : I → ℕ} {c : ∀ i, Ω → Fin (q i)} {rows : I → List V}
  {F : T → List (Step I V)} {j : T → I} {x : T → V} {k : ℕ}

def Cover (rows : I → List V) (k : ℕ) (R : I → I → Prop)
    (F : T → List (Step I V)) (j : T → I) (x : T → V) :=
  ∀ ⦃i a b es⦄, Before rows i a b → Walk rows b a es → Forest es → es.length ≤ k-3 →
    (∀ e ∈ es, R i e.1) ∨ ∃ t, (∀ e ∈ F t, e ∈ es) ∧ Shows (j t) (x t) ((i,a,b)::es)

def Refines (R : I → I → Prop) (c : ∀ i, Ω → Fin (q i)) :=
  ∀ ⦃i l⦄, R i l → ∀ z w, c l z = c l w → c i z = c i w

variable {R : I → I → Prop} {f : V → Ω} {Z : I → Finset V}

theorem along (ok : Refines R c) {i : I} {a b : V} {es : List (Step I V)}
    (w : Walk rows b a es) (hit : ∀ e ∈ es, Match c f e)
    (safe : ∀ e ∈ es, R i e.1) : c i (f b) = c i (f a) := by
  induction w with
  | nil => rfl
  | @cons x y z l es step w ih =>
    have same := ok (safe (l,x,y) List.mem_cons_self) (f x) (f y) (hit (l,x,y) List.mem_cons_self)
    exact same.trans (ih (fun e m => hit e (List.mem_cons_of_mem _ m))
      (fun e m => safe e (List.mem_cons_of_mem _ m)))

theorem intercept (plan : Cover rows k R F j x) (ok : Refines R c)
    (away : ∀ t, x t ∈ Z (j t) → event c (F t) f ≠ 1)
    {i : I} {a b : V} {es : List (Step I V)}
    (ab : Before rows i a b) (w : Walk rows b a es) (simple : Forest es) (len : es.length ≤ k-3)
    (hit : ∀ e ∈ es, Match c f e) (za : a ∈ Z i) (zb : b ∈ Z i)
    (all : ∀ e ∈ es, e.2.1 ∈ Z e.1 ∧ e.2.2 ∈ Z e.1) : c i (f b) = c i (f a) := by
  rcases plan ab w simple len with h | ⟨t,sub,e,m,wit,xy⟩
  · exact along ok w hit h
  have here : e.2.1 ∈ Z e.1 ∧ e.2.2 ∈ Z e.1 := by
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨za,zb⟩
    · exact all e m
  rw [wit] at here
  have z : x t ∈ Z (j t) := by
    rcases xy with h|h
    · exact h ▸ here.1
    · exact h ▸ here.2
  exact (away t z (realize fun e m => hit e (sub e m))).elim

end OnlineReachabilityPreservers.Tangle
