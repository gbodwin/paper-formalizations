import Directed.Reference

namespace Directed.Rational
open Finset
variable {V E : Type} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
  {G : V → V → Prop} [DecidableRel G] {g : Edge.Graph V E}
  {D : Finset (V × V)} {C r s : ℚ} {k : ℕ}

def Guarantee {I : Type} [Fintype I] [DecidableEq I] (R : Finset (Finset I)) (c : I → ℚ)
    (p : (↥R → ℚ) × (I → ℚ)) (X : Finset I) (A : ℚ) :=
  Optimal c p.2 p.1 ∧ Hits R X ∧ (∑ S, p.1 S ≤ ∑ x ∈ X, c x) ∧
  (∑ x ∈ X, c x ≤ (∑ S, p.1 S) * A) ∧
  (∑ x ∈ X, c x = 0 ↔ ∑ S, p.1 S = 0) ∧
  (0 < ∑ S, p.1 S → (∑ x ∈ X, c x) / (∑ S, p.1 S) ≤ A)

theorem vertex (h9 : Nine (budget (Fintype.card V)) C) (hC : 1 ≤ C)
    {c : V → ℚ} (hc : ∀ x, 0 ≤ c x)
    (hr : 1 ≤ r) (hn : (Fintype.card V : ℚ) ≤ r^3)
    {p : (↥(rows G D) → ℚ) × (V → ℚ)} {X : Finset V}
    (hp : p ∈ (run (rows G D) c hc).1) (hx : X ∈ (run (rows G D) c hc).2)
    (hs : 0 ≤ s) (hW : ∑ x, p.2 x ≤ s^2) :
    Guarantee (rows G D) c p X (min (96*C*r) (24*C*s)) ∧
    ∃ r : Routes G D ↥(rows G D), r.Routed c p.1 := by
  have h := (run_spec _ _ _).2.2.1 _ hp
  exact ⟨⟨h, cut_flow h9 hC hc hr hn hs hW h hx⟩,realize h.1⟩

theorem edge (h9 : Nine (budget (Edge.order (Fintype.card V) k)) C) (hC : 1 ≤ C)
    (hk : 2 * Fintype.card V ≤ 2^k) {c : E → ℚ} (hc : ∀ e, 0 ≤ c e)
    (hr : 1 ≤ r) (hn : (Edge.order (Fintype.card V) k : ℚ) ≤ r^3)
    {p : (↥(Edge.rows g D) → ℚ) × (E → ℚ)} {X : Finset E}
    (hp : p ∈ (run (Edge.rows g D) c hc).1) (hx : X ∈ (run (Edge.rows g D) c hc).2)
    (hs : 0 ≤ s) (hW : ∑ e, p.2 e ≤ s^2) :
    Guarantee (Edge.rows g D) c p X (min (384*C*r) (192*C*s)) ∧
    ∃ r : Edge.Family g D ↥(Edge.rows g D), r.Routed c p.1 := by
  have h := (run_spec _ _ _).2.2.1 _ hp
  exact ⟨⟨h, Edge.cut_flow h9 hC hk hc hr hn hs hW h hx⟩,Edge.realize h.1⟩

end Directed.Rational
