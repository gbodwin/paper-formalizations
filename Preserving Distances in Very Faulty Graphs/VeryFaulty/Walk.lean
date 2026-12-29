import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Undirected finite graphs stored with a single orientation per edge, including
a fixed weight for that orientation. Threshold semantics keep disconnected
pairs and zero weights without any special finite sentinel.
-/
namespace VeryFaulty
variable {V : Type}
abbrev Edges (V : Type) := Finset (V × V)
abbrev Cost (V : Type) := V × V → ℕ

inductive Walk (E : Edges V) (w : Cost V) (s : V) : V → ℕ → Prop
  | nil : Walk E w s s 0
  | forward {x y : V} {d : ℕ} : Walk E w s x d → (x,y) ∈ E → Walk E w s y (d + w (x,y))
  | backward {x y : V} {d : ℕ} : Walk E w s y d → (x,y) ∈ E → Walk E w s x (d + w (x,y))

variable {E H : Edges V} {w : Cost V} {s t u : V} {d b : ℕ}

theorem Walk.append (p : Walk E w s u d) (q : Walk E w u t b) :
    Walk E w s t (d + b) := by
  induction q with
  | nil => exact p
  | forward _ h ih => rw [← Nat.add_assoc]; exact ih.forward h
  | backward _ h ih => rw [← Nat.add_assoc]; exact ih.backward h

theorem Walk.reverse (p : Walk E w s t d) : Walk E w t s d := by
  induction p with
  | nil => exact .nil
  | forward _ h ih =>
    rw [Nat.add_comm]
    simpa only [Nat.zero_add] using (Walk.backward .nil h).append ih
  | backward _ h ih =>
    rw [Nat.add_comm]
    simpa only [Nat.zero_add] using (Walk.forward .nil h).append ih

theorem Walk.mono (p : Walk E w s t d) (h : E ⊆ H) : Walk H w s t d := by
  induction p with
  | nil => exact .nil
  | forward _ he ih => exact ih.forward (h he)
  | backward _ he ih => exact ih.backward (h he)

def Within (E : Edges V) (w : Cost V) (s t : V) (b : ℕ) : Prop :=
  ∃ d, Walk E w s t d ∧ d ≤ b

def FT [DecidableEq V] (E H : Edges V) (w : Cost V) (P : Finset (V × V)) (f β : ℕ) : Prop :=
  H ⊆ E ∧ ∀ ⦃F : Edges V⦄, F ⊆ E → F.card ≤ f → ∀ ⦃s t : V⦄, (s,t) ∈ P →
    ∀ ⦃b⦄, Within (E \ F) w s t b → Within (H \ F) w s t (b + β)

/-- Exact extended distance encoded by its set of natural thresholds.
The empty set represents infinity. -/
def distance (E : Edges V) (w : Cost V) (s t : V) : Set ℕ := {b | Within E w s t b}

theorem distance_spec (E : Edges V) (w : Cost V) (s t : V) :
    distance E w s t = ∅ ∨ ∃ d, Walk E w s t d ∧ distance E w s t = {b | d ≤ b} := by
  classical
  by_cases h : ∃ d, Walk E w s t d
  · refine .inr ⟨Nat.find h, Nat.find_spec h, ?_⟩
    ext b
    exact ⟨fun ⟨_, p, hb⟩ => (Nat.find_min' h p).trans hb, fun hb => ⟨_, Nat.find_spec h, hb⟩⟩
  · left
    ext b
    exact ⟨fun ⟨d,p,_⟩ => (h ⟨d,p⟩).elim, fun hx => hx.elim⟩

theorem FT.exact [DecidableEq V] {P F : Edges V} {f : ℕ} (h : FT E H w P f 0) (hf : F ⊆ E) (hc : F.card ≤ f) (hp : (s,t) ∈ P) :
    distance (H \ F) w s t = distance (E \ F) w s t := by
  ext b
  constructor
  · rintro ⟨d,p,hb⟩
    exact ⟨d,p.mono (Finset.sdiff_subset_sdiff h.1 (Finset.Subset.refl _)),hb⟩
  · exact fun hx => h.2 hf hc hp hx

def Feasible (E : Edges V) (w : Cost V) (φ : V → ℕ) : Prop :=
  ∀ ⦃x y⦄, (x,y) ∈ E → φ y ≤ φ x + w (x,y) ∧ φ x ≤ φ y + w (x,y)

theorem potential {φ : V → ℕ} (h : Feasible E w φ) (p : Walk E w s t d) :
    φ t ≤ φ s + d := by
  induction p with
  | nil => exact Nat.le_refl _
  | forward _ he ih => have := (h he).1; omega
  | backward _ he ih => have := (h he).2; omega

end VeryFaulty
