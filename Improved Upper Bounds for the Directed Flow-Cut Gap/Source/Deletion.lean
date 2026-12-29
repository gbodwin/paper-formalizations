import Source.Algorithm
import Weak.Shortcuts
noncomputable section
namespace Directed.Source
open Finset Witness
open scoped Classical
variable {I J V : Type} {m : ℕ}

/-- The state is the set of original suffix incidences still eligible for deletion.
    The second coordinate is a position on the base path. -/
abbrev Cells (I : Type) (m : ℕ) := Finset (I × Fin m)
abbrev Link (m : ℕ) := Fin m × Fin m
def credit (b : Fin m → V) (d : J → V → ℝ) (j : J) (e : Link m) :=
  gain (d j) (b e.1) (b e.2)
def allowed (b : Fin m → V) (d : J → V → ℝ) (tag : I → J) (S : Finset (Link m))
    (τ : ℝ) (x : I × Fin m) (e : Link m) : Prop :=
  e ∈ S ∧ (x.2=e.1 ∨ x.2=e.2) ∧ τ ≤ credit b d (tag x.1) e

def stopped (p : I × Fin m → Link m → Prop) (A : Cells I m) :=
  ∀ x ∈ A, ∀ e, ¬ p x e

inductive Deletes (p : I × Fin m → Link m → Prop) : Cells I m → Cells I m → ℕ → Prop
 | done (A) : Deletes p A A 0
 | step {A B k x e} : x ∈ A → p x e → Deletes p (A.erase x) B k → Deletes p A B (k+1)

variable {p : I × Fin m → Link m → Prop} {A B : Cells I m} {k : ℕ}

theorem complete (p : I × Fin m → Link m → Prop) (A : Cells I m) :
    ∃ B k, Deletes p A B k ∧ stopped p B := by
  by_cases z : stopped p A
  · exact ⟨A,0,.done _,z⟩
  unfold stopped at z
  push Not at z
  obtain ⟨x,hx,e,h⟩ := z
  obtain ⟨B,k,f,t⟩ := complete p (A.erase x)
  exact ⟨B,k+1,.step hx h f,t⟩
termination_by A.card
decreasing_by exact card_erase_lt_of_mem hx

theorem transcript (h : Deletes p A B k) :
    B ⊆ A ∧ B.card+k=A.card ∧ (A \ B).card=k ∧
      ∀ x ∈ A \ B, ∃ e, p x e := by
  induction h with
  | done A => simp
  | @step A B k x e hx he _ ih =>
    obtain ⟨s,n,_,f⟩ := ih
    have t := s.trans (erase_subset x A)
    have q := card_erase_add_one hx
    refine ⟨t,by omega,by rw [card_sdiff_of_subset t]; omega,?_⟩
    intro y hy
    by_cases a : y=x
    · subst y; exact ⟨e,he⟩
    exact f y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨a,(mem_sdiff.mp hy).1⟩,(mem_sdiff.mp hy).2⟩)

theorem halted_iff (h : Deletes p A B k) (z : stopped p B) (x : I × Fin m) :
    x ∈ B ↔ x ∈ A ∧ ∀ e, ¬ p x e := by
  refine ⟨fun a => ⟨(transcript h).1 a,z _ a⟩,?_⟩
  rintro ⟨a,f⟩
  by_contra b
  obtain ⟨e,t⟩ := (transcript h).2.2.2 x (mem_sdiff.mpr ⟨a,b⟩)
  exact f e t
end Directed.Source
