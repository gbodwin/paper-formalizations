import Directed.Main
namespace Directed.Rational
open Finset
variable {V E : Type} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
  {G : V → V → Prop} [DecidableRel G] {g : Edge.Graph V E}
  {D : Finset (V × V)} {r s : ℚ}

theorem vertex_exact {c : V → ℚ} (hc : ∀ x, 0 ≤ c x)
    (hr : 1 ≤ r) (hn : (Fintype.card V : ℚ) ≤ r^3)
    {p : (↥(rows G D) → ℚ) × (V → ℚ)} {X : Finset V}
    (hp : p ∈ (run (rows G D) c hc).1) (hx : X ∈ (run (rows G D) c hc).2)
    (hs : 0 ≤ s) (hW : ∑ x, p.2 x ≤ s^2) :
    Guarantee (rows G D) c p X (slack (Fintype.card V)*min r s) ∧
    ∃ routes : Routes G D ↥(rows G D), routes.Routed c p.1 := by
  have h := (run_spec _ _ _).2.2.1 _ hp
  exact ⟨⟨h,vertex_gap hc hr hn hs hW h hx⟩,realize h.1⟩

theorem edge_exact {c : E → ℚ} (hc : ∀ e, 0 ≤ c e)
    (hr : 1 ≤ r) (hn : (Fintype.card V : ℚ) ≤ r^3)
    {p : (↥(Edge.rows g D) → ℚ) × (E → ℚ)} {X : Finset E}
    (hp : p ∈ (run (Edge.rows g D) c hc).1) (hx : X ∈ (run (Edge.rows g D) c hc).2)
    (hs : 0 ≤ s) (hW : ∑ e, p.2 e ≤ s^2) :
    Guarantee (Edge.rows g D) c p X (slack (Fintype.card V)*min r s) ∧
    ∃ routes : Edge.Family g D ↥(Edge.rows g D), routes.Routed c p.1 := by
  have h := (run_spec _ _ _).2.2.1 _ hp
  exact ⟨⟨h,edge_gap hc hr hn hs hW h hx⟩,Edge.realize h.1⟩

end Directed.Rational
