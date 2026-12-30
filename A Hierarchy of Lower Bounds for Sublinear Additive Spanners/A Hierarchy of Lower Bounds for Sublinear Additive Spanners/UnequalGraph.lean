import Periodic61
import Retained22
import Mathlib.Data.Fintype.Sum
set_option autoImplicit false
open Modular21 Periodic61
open scoped Classical
noncomputable section
namespace Unequal
variable {l t γ : ℕ} {S T V : Type} (F J : Alphabet l)

/-- All actual edges of the alternating skeleton are indexed by
their active half-round, starting site, and one letter. -/
abbrev Site := Fin F.modulus × Fin J.modulus
abbrev Bridge := Fin l × Site F J × (Label F ⊕ Label J)
abbrev Expanded (t : ℕ) (V : Type) :=
  (Bool × Site F J) ⊕ (Fin (2*l-1) × Site F J × V) ⊕ (Bridge F J × Fin (t-1))

def plus (x : Fin F.modulus) (a : Label F) : Fin F.modulus :=
  ⟨(x.val+a.val.val)%F.modulus,Nat.mod_lt _ (by have := x.isLt;omega)⟩

def put (t : ℕ) (i : ℕ) (u : Site F J) (w : V) : Expanded F J t V :=
  if h : 0 < i ∧ i < 2*l then .inr (.inl (⟨i-1,by omega⟩,u,w))
  else .inl (decide (i≠0),u)

/-- The two maps into disjoint child terminals include the common
permutation for each alphabet. -/
structure Ports (F J : Alphabet l) (V : Type) where
  left : Label F ↪ V
  right : Label J ↪ V
  separate : ∀ a b, left a ≠ right b

variable (P : Ports F J V)
def beginAt (t : ℕ) (e : Bridge F J) : Expanded F J t V :=
  match e.2.2 with
  | .inl a => put F J t (2*e.1.val) e.2.1 (P.left a)
  | .inr b => put F J t (2*e.1.val+1) e.2.1 (P.right b)
def endAt (t : ℕ) (e : Bridge F J) : Expanded F J t V :=
  match e.2.2 with
  | .inl a => put F J t (2*e.1.val+1) (plus F e.2.1.1 a,e.2.1.2) (P.left a)
  | .inr b => put F J t (2*e.1.val+1+1) (e.2.1.1,plus J e.2.1.2 b) (P.right b)

def wire (t : ℕ) (e : Bridge F J) (j : ℕ) : Expanded F J t V :=
  if g : j=0 then beginAt F J P t e else
  if h : j<t then .inr (.inr (e,⟨j-1,by omega⟩)) else endAt F J P t e

variable (E : V → V → Prop)
inductive Step (t : ℕ) : Expanded F J t V → Expanded F J t V → Prop where
  | inner {i : ℕ} {x : Site F J} {u v : V} : 0 < i → i < 2*l → E u v →
    Step t (put F J t i x u) (put F J t i x v)
  | piece {e : Bridge F J} {j : ℕ} : j<t →
    Step t (wire F J P t e j) (wire F J P t e (j+1))

def edge (t : ℕ) (x y : Expanded F J t V) := Step F J P E t x y ∨ Step F J P E t y x

theorem travel (e : Bridge F J) (ht : 0<t) :
    Way (edge F J P E t) (beginAt F J P t e) (endAt F J P t e) t := by
  have go (j : ℕ) (h : j≤t) :
      Way (edge F J P E t) (wire F J P t e 0) (wire F J P t e j) j := by
    induction j with
    | zero => exact .nil _
    | succ i ih => exact .join (ih (by omega)) (.arc (.inl (.piece h)))
  simpa [wire,ht.ne'] using go t le_rfl

theorem count [Fintype V] (t : ℕ) : Fintype.card (Expanded F J t V) =
    2*(F.modulus*J.modulus) + ((2*l-1)*(F.modulus*J.modulus*Fintype.card V) +
      l*(F.modulus*J.modulus*(Fintype.card (Label F)+Fintype.card (Label J)))*(t-1)) := by
  simp [Expanded,Site,Bridge,mul_assoc]

theorem lift {x y : V} {i n : ℕ} (u : 0 < i) (v : i<2*l)
    (p : Way (fun x y => E x y ∨ E y x) x y n) (t : ℕ) (a : Site F J) :
    Way (edge F J P E t) (put F J t i a x) (put F J t i a y) n ∧
    Way (edge F J P E t) (put F J t i a y) (put F J t i a x) n := by
  induction p with
  | nil => exact ⟨.nil _,.nil _⟩
  | arc g =>
    rcases g with g|g
    · exact ⟨.arc (.inl (.inner u v g)),.arc (.inr (.inner u v g))⟩
    exact ⟨.arc (.inr (.inner u v g)),.arc (.inl (.inner u v g))⟩
  | join _ _ h g =>
    refine ⟨.join h.1 g.1,?_⟩
    rw [Nat.add_comm]
    exact .join g.2 h.2
end Unequal
end
