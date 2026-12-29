import Directed.Size
import Directed.Applications

namespace Directed
open Finset
variable {K V E : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
    {G : V → V → Prop} [DecidableRel G] {g : Edge.Graph V E}
    {D : Finset (V × V)} {r s : K} {n : ℕ}

theorem port_bound (hr : 1 ≤ r) (hn : (n:K) ≤ r^3) :
    1 ≤ r*((ports n:K)+2) ∧
    (Edge.order n (ports n):K) ≤ (r*((ports n:K)+2))^3 := by
  have hp : (1:K) ≤ (ports n:K)+2 := by linarith [Nat.cast_nonneg (α := K) (ports n)]
  refine ⟨one_le_mul_of_one_le_of_one_le hr hp,?_⟩
  rw [show Edge.order n (ports n) = n*(ports n+2) by unfold Edge.order; ring,mul_pow]
  push_cast
  exact mul_le_mul hn (le_self_pow₀ hp (by decide)) (by positivity) (zero_le_one.trans (one_le_pow₀ hr))

theorem simplified (hr : 1 ≤ r) (hs : 0 ≤ s) :
    min (384*(overhead n:K)*(r*((ports n:K)+2))) (192*(overhead n:K)*s) ≤ slack n*min r s ∧
    min (96*(overhead n:K)*r) (24*(overhead n:K)*s) ≤ slack n*min r s := by
  have h0 := zero_le_one.trans (overhead_one (K := K) n)
  have hr' := zero_le_one.trans hr
  have h : 384*(overhead n:K) ≤ slack n :=
    (le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := K) (ports n)])).trans (absorb n)
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans (slack_one n))]
  constructor
  · apply min_le_min
    · rw [show 384*(overhead n:K)*(r*((ports n:K)+2)) = 384*overhead n*((ports n:K)+2)*r by ring]
      exact mul_le_mul_of_nonneg_right (absorb n) hr'
    · exact mul_le_mul_of_nonneg_right (by linarith) hs
  · exact min_le_min (mul_le_mul_of_nonneg_right (by linarith) hr')
      (mul_le_mul_of_nonneg_right (by linarith) hs)

variable [FloorSemiring K]

theorem vertex_main {c w : V → K} (hc : ∀ x, 0 ≤ c x) (hw : ∀ x, 0 ≤ w x)
    (hr : 1 ≤ r) (hn : (Fintype.card V:K) ≤ r^3) (hs : 0 ≤ s) (hW : ∑ x, w x ≤ s^2)
    {X : Finset V} (hx : X ∈ solve G c w) :
    Cuts G w X ∧ ∑ x ∈ X, c x ≤ bill c w * (slack (Fintype.card V)*min r s) := by
  obtain ⟨hy,hb⟩ := vertex_solver (vertex_nine _) (overhead_one _) hc hw hr hn hs hW hx
  exact ⟨hy,hb.trans (mul_le_mul_of_nonneg_left (simplified hr hs).2
    (sum_nonneg fun x _ => mul_nonneg (hc x) (hw x)))⟩

theorem edge_main {c w : E → K} (hc : ∀ e, 0 ≤ c e) (hw : ∀ e, 0 ≤ w e)
    (hr : 1 ≤ r) (hn : (Fintype.card V:K) ≤ r^3) (hs : 0 ≤ s) (hW : ∑ e, w e ≤ s^2)
    {X : Finset E} (hx : X ∈ Edge.solve g c w) :
    Edge.Cuts g w X ∧ ∑ e ∈ X, c e ≤ bill c w * (slack (Fintype.card V)*min r s) := by
  obtain ⟨h1,h2⟩ := port_bound hr hn
  obtain ⟨hy,hb⟩ := Edge.edge_solver (edge_nine _) (overhead_one _) (ports_spec _) hc hw h1 h2 hs hW hx
  exact ⟨hy,hb.trans (mul_le_mul_of_nonneg_left (simplified hr hs).1
    (sum_nonneg fun e _ => mul_nonneg (hc e) (hw e)))⟩

theorem vertex_gap {c w : V → K} (hc : ∀ x, 0 ≤ c x)
    (hr : 1 ≤ r) (hn : (Fintype.card V:K) ≤ r^3) (hs : 0 ≤ s) (hW : ∑ x, w x ≤ s^2)
    {f : ↥(rows G D) → K} (h : Optimal c w f) {X : Finset V} (hx : X ∈ winners (rows G D) c) :
    Hits (rows G D) X ∧ (∑ S, f S ≤ ∑ x ∈ X, c x) ∧
    (∑ x ∈ X, c x ≤ (∑ S, f S) * (slack (Fintype.card V)*min r s)) ∧
    (∑ x ∈ X, c x = 0 ↔ ∑ S, f S = 0) ∧
    (0 < ∑ S, f S → (∑ x ∈ X, c x) / (∑ S, f S) ≤ slack (Fintype.card V)*min r s) := by
  obtain ⟨a,b,e,d,u⟩ := cut_flow (vertex_nine _) (overhead_one _) hc hr hn hs hW h hx
  have z := (simplified (n := Fintype.card V) hr hs).2
  exact ⟨a,b,e.trans (mul_le_mul_of_nonneg_left z (sum_nonneg fun S _ => h.1.1 S)),d,fun p => (u p).trans z⟩

theorem edge_gap {c w : E → K} (hc : ∀ e, 0 ≤ c e)
    (hr : 1 ≤ r) (hn : (Fintype.card V:K) ≤ r^3) (hs : 0 ≤ s) (hW : ∑ e, w e ≤ s^2)
    {f : ↥(Edge.rows g D) → K} (h : Optimal c w f) {X : Finset E} (hx : X ∈ winners (Edge.rows g D) c) :
    Hits (Edge.rows g D) X ∧ (∑ S, f S ≤ ∑ e ∈ X, c e) ∧
    (∑ e ∈ X, c e ≤ (∑ S, f S) * (slack (Fintype.card V)*min r s)) ∧
    (∑ e ∈ X, c e = 0 ↔ ∑ S, f S = 0) ∧
    (0 < ∑ S, f S → (∑ e ∈ X, c e) / (∑ S, f S) ≤ slack (Fintype.card V)*min r s) := by
  obtain ⟨h1,h2⟩ := port_bound hr hn
  obtain ⟨a,b,e,d,u⟩ := Edge.cut_flow (edge_nine _) (overhead_one _) (ports_spec _) hc h1 h2 hs hW h hx
  have z := (simplified (n := Fintype.card V) hr hs).1
  exact ⟨a,b,e.trans (mul_le_mul_of_nonneg_left z (sum_nonneg fun S _ => h.1.1 S)),d,fun p => (u p).trans z⟩
end Directed
