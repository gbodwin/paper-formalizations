import Spanning.Graph

/-! Claims 4.2 and Lemma 5.1, printed pp. 14 and 20. Deterministic
post-clustering query rules for the all-clustered case. -/
namespace Spanning
open Finset
variable {V : Type} {G H : Graph V} {x y z : V} {a b : ℕ}

def Short (G : Graph V) (x y : V) (k : ℕ) := ∃ l ≤ k, Walk G x y l

theorem Short.edge (h : (x,y) ∈ G) : Short G x y 1 := ⟨1,le_rfl,.edge h⟩
theorem Short.refl (G : Graph V) (x : V) (k : ℕ) : Short G x x k :=
  ⟨0,Nat.zero_le _,.nil _⟩

theorem Short.symm (h : Short G x y a) : Short G y x a := by
  obtain ⟨i,le,w⟩ := h
  exact ⟨i,le,.rev w⟩

theorem Short.relax (h : Short G x y a) (le : a ≤ b) : Short G x y b := by
  obtain ⟨i,c,w⟩ := h
  exact ⟨i,le_trans c le,w⟩

theorem Short.join (h : Short G x y a) (g : Short G y z b) : Short G x z (a+b) := by
  obtain ⟨i,c,w⟩ := h
  obtain ⟨j,d,u⟩ := g
  exact ⟨i+j,Nat.add_le_add c d,.join w u⟩

theorem Walk.mono {l : ℕ} (w : Walk G x y l) (s : G ⊆ H) : Walk H x y l := by
  induction w with
  | nil => exact .nil _
  | edge h => exact .edge (s h)
  | rev _ ih => exact .rev ih
  | join _ _ i j => exact .join i j

theorem Short.mono (h : Short G x y a) (s : G ⊆ H) : Short H x y a := by
  obtain ⟨i,c,w⟩ := h
  exact ⟨i,c,w.mono s⟩

def Link (G : Graph V) (x y : V) := (x,y) ∈ G ∨ (y,x) ∈ G

theorem Link.short (h : Link G x y) : Short G x y 1 := by
  rcases h with m|m
  · exact .edge m
  · exact (Short.edge m).symm

structure Stars (G : Graph V) where
  saved : Graph V
  center : V → V
  sub : saved ⊆ G
  spoke : ∀ v, v = center v ∨ Link saved v (center v)

namespace Stars
variable (s : Stars G)

theorem radius (v : V) : Short s.saved v (s.center v) 1 := by
  rcases s.spoke v with h|h
  · exact h ▸ Short.refl _ v 1
  · exact h.short

theorem same (eq : s.center x = s.center y) : Short s.saved x y 2 := by
  have h := s.radius x
  rw [eq] at h
  exact h.join (s.radius y).symm

def Via (x y : V) : Prop := ∃ u, s.center u = s.center y ∧ Link s.saved x u

def Between (x y : V) : Prop :=
  ∃ u v, s.center u = s.center x ∧ s.center v = s.center y ∧ Link s.saved u v

theorem via_path (h : s.Via x y) : Short s.saved x y 3 := by
  obtain ⟨u,eq,e⟩ := h
  exact e.short.join (s.same eq)

theorem between_path (h : s.Between x y) : Short s.saved x y 5 := by
  obtain ⟨u,v,hx,hy,e⟩ := h
  exact ((s.same hx.symm).join e.short).join (s.same hy)

variable [DecidableEq V]

/-- Directed dictionary of sampled vertex-to-cluster witnesses. It is fine
to store only one direction, as in the printed query rule. -/
def query3 (D : Graph V) : Graph V :=
  G.filter fun e => e ∈ s.saved ∨ (s.center e.1 ≠ s.center e.2 ∧
    (e.1,s.center e.2) ∉ D ∧ (e.2,s.center e.1) ∉ D)

theorem claim_4_2 (D : Graph V)
    (sound : ∀ u c, (u,c) ∈ D → ∃ v, s.center v = c ∧ Link s.saved u v) :
    Spanner G (s.query3 D) 3 := by
  have sub : s.saved ⊆ s.query3 D := fun _ he =>
    mem_filter.mpr ⟨s.sub he,.inl he⟩
  apply spanner_of_edges (filter_subset _ _)
  intro e he
  by_cases eq : s.center e.1 = s.center e.2
  · exact ((s.same eq).mono sub).relax (by decide)
  by_cases h : (e.1,s.center e.2) ∈ D
  · exact (s.via_path (sound _ _ h)).mono sub
  by_cases k : (e.2,s.center e.1) ∈ D
  · exact (s.via_path (sound _ _ k)).symm.mono sub
  exact (Short.edge (G := s.query3 D) (x := e.1) (y := e.2)
    (mem_filter.mpr ⟨he,.inr ⟨eq,h,k⟩⟩)).relax (by decide)

/-- The cluster-pair dictionary is checked in both orientations. -/
def query5 (D : Graph V) : Graph V :=
  G.filter fun e => e ∈ s.saved ∨ (s.center e.1 ≠ s.center e.2 ∧
    (s.center e.1,s.center e.2) ∉ D ∧ (s.center e.2,s.center e.1) ∉ D)

theorem lemma_5_1 (D : Graph V)
    (sound : ∀ c d, (c,d) ∈ D →
      ∃ u v, s.center u = c ∧ s.center v = d ∧ Link s.saved u v) :
    Spanner G (s.query5 D) 5 := by
  have sub : s.saved ⊆ s.query5 D := fun _ he =>
    mem_filter.mpr ⟨s.sub he,.inl he⟩
  apply spanner_of_edges (filter_subset _ _)
  intro e he
  by_cases eq : s.center e.1 = s.center e.2
  · exact ((s.same eq).mono sub).relax (by decide)
  by_cases h : (s.center e.1,s.center e.2) ∈ D
  · exact (s.between_path (sound _ _ h)).mono sub
  by_cases k : (s.center e.2,s.center e.1) ∈ D
  · exact (s.between_path (sound _ _ k)).symm.mono sub
  exact (Short.edge (G := s.query5 D) (x := e.1) (y := e.2)
    (mem_filter.mpr ⟨he,.inr ⟨eq,h,k⟩⟩)).relax (by decide)

end Stars
end Spanning
