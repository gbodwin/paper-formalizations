import VeryFaulty.Scope

/-! Unit-length realization of a graph with long links and unit junctions. -/
namespace VeryFaulty.Unit.Corridor
open Finset Sum
variable {V D : Type} {h : ℕ}

structure Links (V D : Type) where
  src : D → V
  dst : D → V
  useD : D → Prop
  turn : V → V → Prop

abbrev Node (V D : Type) (h : ℕ) := V ⊕ D × Fin h

variable (K : Links V D)
def Arc : Node V D h → Node V D h → Prop
  | .inl x,.inl y => K.turn x y
  | .inl x,.inr (d,i) => K.useD d ∧ x = K.src d ∧ i.val = 0
  | .inr (d,i),.inr (e,j) => K.useD d ∧ e = d ∧ j.val = i.val + 1
  | .inr (d,i),.inl y => K.useD d ∧ y = K.dst d ∧ i.val + 1 = h

variable [Fintype V] [Fintype D]
noncomputable def graph (h : ℕ) : Edges (Node V D h) := by
  classical
  exact univ.filter fun (x,y) => Arc K x y

theorem mem {x y : Node V D h} : (x,y) ∈ graph K h ↔ Arc K x y := by simp [graph]

theorem clean (ht : ∀ x y, K.turn x y → ¬ K.turn y x)
    (hd : ∀ d, K.useD d → K.src d ≠ K.dst d) : Clean (graph K h) := by
  rintro (x|⟨d,i⟩) (y|⟨e,j⟩) a b <;> simp only [mem,Arc] at a b
  · exact ht x y a b
  · exact hd e a.1 (a.2.1.symm.trans b.2.1)
  · exact hd d b.1 (b.2.1.symm.trans a.2.1)
  · omega

theorem along (hh : 0 < h) (d : D) (hd : K.useD d) :
    Walk (graph K h) one (inl (K.src d)) (inl (K.dst d)) (h+1) := by
  cases h with
  | zero => omega
  | succ n =>
  let h := n+1
  have path (i : Fin h) :
      Walk (graph K h) one (inl (K.src d)) (inr (d,i)) (i.val+1) := by
    induction i using Fin.induction with
    | zero =>
      exact Walk.forward .nil ((mem K).mpr ⟨hd,rfl,rfl⟩)
    | succ i ih =>
      exact ih.forward ((mem K).mpr ⟨hd,rfl,rfl⟩)
  let t : Fin h := ⟨h-1,by omega⟩
  have eq : t.val+1 = h := by unfold t; simp; omega
  have p := path t
  rw [eq] at p
  exact p.forward ((mem K).mpr ⟨hd,rfl,eq⟩)

def interpolate (p : V → ℕ) : Node V D h → ℕ
  | inl x => p x
  | inr (d,i) => max (p (K.src d) - (i.val+1)) (p (K.dst d) - (h-i.val))

theorem extend (p : V → ℕ)
    (ht : ∀ x y, K.turn x y → p y ≤ p x+1 ∧ p x ≤ p y+1)
    (hd : ∀ d, K.useD d → p (K.dst d) ≤ p (K.src d)+(h+1) ∧
      p (K.src d) ≤ p (K.dst d)+(h+1)) :
    Feasible (graph K h) one (interpolate K p) := by
  rintro (x|⟨d,i⟩) (y|⟨e,j⟩) a <;> simp only [mem,Arc,interpolate,one] at a ⊢
  · exact ht x y a
  · obtain ⟨g,rfl,_⟩ := a; have := hd e g; omega
  · obtain ⟨g,rfl,_⟩ := a; have := hd d g; omega
  · obtain ⟨_,rfl,_⟩ := a; omega

end VeryFaulty.Unit.Corridor
