import Attainment
import Folklore

/- This file records external statements. No proof of a prior result is
assumed in any downstream argument. -/
namespace BH.Cited
open Sample

/-- Cubing removes fractional powers. The log exponent is existential. -/
def softThird (C k n D : ℕ) := D^3 ≤ C*n*(n.log2+1)^k

def theorem2Statement : Prop :=
  ∃ C k : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (V : Type) [Fintype V], Fintype.card V = n →
    ∀ E : V → V → Prop, ∃ D H, softThird C k n D ∧
      Finset.card H ≤ C*n ∧ Shortcut E H D

/-- Reading the final word in T4 as the surrounding hopset discussion suggests. -/
def theorem4Statement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C k : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∀ (V : Type) [Fintype V], Fintype.card V = n →
    ∀ G : Network V, Nonneg G → Single G →
    ∃ D H, softThird C k n D ∧ Finset.card H ≤ C*n ∧ Approx G H D ε

def theorem4Literal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C k : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∀ (V : Type) [Fintype V], Fintype.card V = n →
    ∀ G : Network V, Nonneg G → Single G →
    ∃ D H, softThird C k n D ∧ Finset.card H ≤ C*n ∧
       Shortcut (fun u v => ∃ c, G u v c) H D

theorem literal_of_two (h : theorem2Statement) : theorem4Literal := by
  obtain ⟨C,k,h⟩ := h
  intro _ _
  exact ⟨C,k,fun n hn V inst card G _ _ => h n hn V card _⟩

def dot (x y : ℤ × ℤ) := x.1*y.1 + x.2*y.2
def lemma8Statement : Prop :=
  ∃ A r₀ : ℕ, ∀ r ≥ r₀, ∃ W : Finset (ℤ × ℤ),
    r^2 ≤ A*W.card^3 ∧ W.card^3 ≤ A*r^2 ∧
    (∀ x ∈ W, 0 < x.1 ∧ 0 < x.2 ∧ dot x x ≤ (r:ℤ)^2) ∧
    ∀ x ∈ W, ∀ y ∈ W, x ≠ y → dot x y < dot x x

end BH.Cited
#print BH.Cited.theorem2Statement
#print BH.Cited.theorem4Statement
#print BH.Cited.theorem4Literal
#print BH.Cited.lemma8Statement
#print axioms BH.Cited.literal_of_two
