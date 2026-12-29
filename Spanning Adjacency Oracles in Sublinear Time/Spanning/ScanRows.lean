import Spanning.MultiScale

/-! First hit in any neighborhood order, after assigning all centers to
themselves. The completeness condition only requires genuine neighbors. -/
namespace Spanning.Scan
open Finset Color Multi
variable {n l r j : ℕ} {G : Graph (Vertex n)} {m : Mode}

abbrev Rows (n : ℕ) := Vertex n → List (Vertex n)

def Full (G : Graph (Vertex n)) (o : Rows n) :=
  ∀ v x, Link G v x → x ∈ o v

def first (G : Graph (Vertex n)) (o : Rows n) (F : Finset ℕ) (w : Vertex n → ℕ)
    (v : Vertex n) := if w v ∉ F then some v else pick G F w v (o v)

def nameAt (G : Graph (Vertex n)) (o : Rows n) (F : Finset ℕ) (w : Vertex n → ℕ)
    (v : Vertex n) := (first G o F w v).getD v

variable {o : Rows n} {F : Finset ℕ} {w : Vertex n → ℕ} {v : Vertex n}

theorem hit (full : Full G o) (h : assign G F w v ≠ none) : first G o F w v ≠ none := by
  unfold first
  split
  · simp
  · rename_i neg
    intro miss
    apply h
    apply absence
    intro x hx
    rcases (mem_filter.mp hx).2 with rfl|e
    · exact not_not.mp neg
    · exact pick_none miss x (full v x e) e

theorem spokeAt (G : Graph (Vertex n)) (o : Rows n) (F : Finset ℕ) (w : Vertex n → ℕ) :
    Covered G (nameAt G o F w) := by
  intro v
  unfold nameAt
  cases h : first G o F w v with
  | none => exact Or.inl rfl
  | some x =>
    rw [first] at h
    split at h
    · exact .inl (Option.some.inj h)
    · exact .inr (pick_some h).2

theorem selectedAt (h : (first G o F w v).isSome = true) : nameAt G o F w v ∈ chosen F w := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  unfold nameAt
  rw [first] at h ⊢
  split
  · exact (by assumption : w v ∉ F)
  · rename_i a
    rw [ite_eq_right a] at h
    cases e : pick G F w v (o v) with
    | none => rw [e] at h; contradiction
    | some x => exact (pick_some e).1

end Spanning.Scan
