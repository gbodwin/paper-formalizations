import OnlineReachabilityPreservers.FerryAssignment

/-! A matched label reached after a closing edge has exactly one such origin. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator.Ferry
open Finset
variable {α : Type*} {f : Equiv.Perm α} {W : Finset α} {x y z : α}

inductive Owned (f : Equiv.Perm α) (W : Finset α) (w : α) : α → Prop
  | first (h : w ∈ W) : Owned f W w (f w)
  | step {x : α} (h : Owned f W w x) (skip : x ∉ W) (ne : f x ≠ x) : Owned f W w (f x)

theorem Owned.unique (h : Owned f W x z) (g : Owned f W y z) : x = y := by
  induction h with
  | first m =>
    generalize eq : f x = q at g
    cases g with
    | first => exact f.injective eq
    | step _ skip => exact (skip (f.injective eq ▸ m)).elim
  | @step u _ skip _ ih =>
    generalize eq : f u = q at g
    cases g with
    | first m => exact (skip ((f.injective eq).symm ▸ m)).elim
    | step k => exact ih (f.injective eq ▸ k)

theorem Owned.move (h : Owned f W x z) (skip : z ∉ W) : f z ≠ z := by
  cases h with
  | first m => exact fun e => skip ((f.injective e).symm ▸ m)
  | step _ _ ne => exact fun e => ne (f.injective e)

variable {n p : ℕ}
abbrev Label (n p : ℕ) := Fin n ⊕ Fin p
abbrev Point (n p : ℕ) := Fin p × Fin n

def Uses (i : Label n p) (x : Point n p) : Prop :=
  i = .inl x.2 ∨ i = .inr x.1

def Touch (S : Finset (Point n p)) (i : Label n p) : Prop :=
  ∃ x ∈ S, Uses i x

def Along (E : Finset (Point n p)) (i j : Label n p) : Prop :=
  ∃ x ∈ E, Uses i x ∧ Uses j x

def Records (f : Equiv.Perm (Label n p)) (W : Finset (Label n p))
    (w : Label n p) (V : Finset (Fin n)) (I : Finset (Fin p)) :=
  (∀ i ∈ V, Owned f W w (.inl i)) ∧ (∀ i ∈ I, Owned f W w (.inr i))

end OnlineReachabilityPreservers.Comparison.Separator.Ferry
