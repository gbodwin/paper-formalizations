import Weak.Uniform
namespace Directed.LDD
open Finset
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]
    {w : E → ℚ} {r s : ℚ} {n : ℕ} {A : Finset E → Prop}

def chooseCut (A : Finset E → Prop) [DecidablePred A] (b c : E → ℚ) : Finset E :=
  let sets := (univ.filter fun X => A X ∧ ∑ e ∈ X, c e ≤ bill c b).image Maker.arrange
  if h : sets.Nonempty then (sets.min' h).toFinset else ∅

theorem chooseCut_spec [DecidablePred A] {b : E → ℚ} (h : Bound A b) :
    Oracle A b (chooseCut A b) := by
  intro c hc
  obtain ⟨X,p⟩ := h c hc
  let sets := (univ.filter fun X => A X ∧ ∑ e ∈ X, c e ≤ bill c b).image Maker.arrange
  have ne : sets.Nonempty := ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ X,p⟩)⟩
  have z : chooseCut A b c = (sets.min' ne).toFinset := dite_eq_left ne
  obtain ⟨Y,k,t⟩ := mem_image.mp (min'_mem sets ne)
  rw [z,← t,(Maker.arrangement Y).2.1]
  exact (mem_filter.mp k).2

def ceiling (n : ℕ) (w : E → ℚ) (r s : ℚ) (e : E) :=
  16 * w e * factor n r s * levels (n+1) (budget n r s w)

theorem schedule (hw : ∀ i, 0 ≤ w i) (hr : 1 ≤ r) (hs : 0 ≤ s)
    {pick} (o : Oracle A (budget n r s w) pick) :
    Delivers A (ceiling n w r s) (n+1) (series (budget n r s w) (n+1) pick (n+1)) := by
  have z := budgets hw hr hs n
  obtain ⟨l,v,t⟩ := size (fun i => (z i).1) (Nat.succ_pos n) o (fun i => (z i).2.1)
  apply deliver (Nat.succ_pos n) l v
  intro e
  apply (t e).trans
  unfold ceiling
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [(z e).2.2]

def produce (A : Finset E → Prop) [DecidablePred A] (n : ℕ) (w : E → ℚ) (r s : ℚ) :=
  let b := budget n r s w
  series b (n+1) (chooseCut A b) (n+1)

section
variable (G : V → V → Prop) [DecidableRel G] {u : V → ℚ}
local instance vertexOK (X : Finset V) : Decidable (Cuts G u X) := by unfold Cuts; infer_instance

def vertices (u : V → ℚ) (r s : ℚ) :=
  produce (Cuts G u) (Fintype.card V) u r s

theorem vertices_spec (hw : ∀ i, 0 ≤ u i) (hr : 1 ≤ r) (hn : (Fintype.card V:ℚ) ≤ r^3)
    (hs : 0 ≤ s) (hW : ∑ i, u i ≤ s^2) :
    Delivers (Cuts G u) (ceiling (Fintype.card V) u r s) (Fintype.card V+1) (vertices G u r s) :=
  schedule hw hr hs (chooseCut_spec (vertexBudget G hw hr hn hs hW))
end

section
variable (g : Edge.Graph V E)
local instance edgeOK (X : Finset E) : Decidable (Edge.Cuts g w X) := by unfold Edge.Cuts; infer_instance

def edges (w : E → ℚ) (r s : ℚ) :=
  produce (Edge.Cuts g w) (Fintype.card V) w r s

theorem edges_spec (hw : ∀ i, 0 ≤ w i) (hr : 1 ≤ r) (hn : (Fintype.card V:ℚ) ≤ r^3)
    (hs : 0 ≤ s) (hW : ∑ i, w i ≤ s^2) :
    Delivers (Edge.Cuts g w) (ceiling (Fintype.card V) w r s) (Fintype.card V+1) (edges g w r s) :=
  schedule hw hr hs (chooseCut_spec (edgeBudget g hw hr hn hs hW))
end
end Directed.LDD
