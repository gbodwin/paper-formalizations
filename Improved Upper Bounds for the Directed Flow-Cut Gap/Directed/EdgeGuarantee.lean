import Directed.EdgeFlow

namespace Directed.Edge
open Finset
variable {V E K : Type} [Fintype V] [Fintype E] [LinearOrder V] [DecidableEq E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {g : Graph V E} {D : Finset (V × V)} {X : Finset E} {c w : E → K}
    {k : ℕ} {C r s : K}

def farPairs (g : Graph V E) (w : E → K) : Finset (V × V) :=
  univ.filter fun p => Far g w p.1 p.2

def solve (g : Graph V E) (c w : E → K) := winners (rows g (farPairs g w)) c

theorem solve_total (g : Graph V E) (c w : E → K) : (solve g c w).Nonempty :=
  winners_iff.mpr (covers_iff.mpr (fun _ h => (mem_filter.mp h).2 :
    ∀ p ∈ farPairs g w, Far g w p.1 p.2)).no_empty

omit [IsStrictOrderedRing K] in
theorem solve_spec : X ∈ solve g c w ↔
    Cuts g w X ∧ ∀ Y, Cuts g w Y → ∑ e ∈ X, c e ≤ ∑ e ∈ Y, c e := by
  have h (Y : Finset E) : Hits (rows g (farPairs g w)) Y ↔ Cuts g w Y := by
    constructor
    · exact fun hh a b hf S hs => hh S
        (mem_rows.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,hf⟩,hs⟩)
    · exact hit_of_cut fun _ he => (mem_filter.mp he).2
  simp only [solve,mem_winners,h]

variable [FloorSemiring K]

theorem edge_solver (h9 : Nine (budget (order (Fintype.card V) k)) C) (hC : 1 ≤ C)
    (hk : 2 * Fintype.card V ≤ 2^k) (hc : ∀ e, 0 ≤ c e) (hw : ∀ e, 0 ≤ w e)
    (hr : 1 ≤ r) (hn : (order (Fintype.card V) k : K) ≤ r^3)
    (hs : 0 ≤ s) (hW : ∑ e, w e ≤ s^2) (hx : X ∈ solve g c w) :
    Cuts g w X ∧ ∑ e ∈ X, c e ≤ bill c w * min (384*C*r) (192*C*s) := by
  obtain ⟨hx',hmin⟩ := solve_spec.mp hx
  refine ⟨hx',?_⟩
  have hb : 0 ≤ bill c w := sum_nonneg fun e _ => mul_nonneg (hc e) (hw e)
  have hC0 := zero_le_one.trans hC
  have hr0 := zero_le_one.trans hr
  rw [mul_min_of_nonneg _ _ hb]
  apply le_min
  · obtain ⟨Y,hy,hy'⟩ := to_vertex g k hk hc hw (by positivity : 0 ≤ 96*C*r)
      (vertex_order h9 hC hr hn _)
    rw [show 4*(96*C*r) = 384*C*r by ring] at hy'
    exact (hmin Y hy).trans hy'
  · by_cases h : 1 ≤ 2*s
    · have h4 : 4 * ∑ e, w e ≤ (2*s)^2 := by nlinarith
      obtain ⟨Y,hy,hy'⟩ := to_vertex g k hk hc hw (by positivity : 0 ≤ 24*C*(2*s))
        (vertex_weight h9 hC h h4)
      rw [show 4*(24*C*(2*s)) = 192*C*s by ring] at hy'
      exact (hmin Y hy).trans hy'
    have ht : ∑ e, w e < 1 := by nlinarith
    have hz : Cuts g w ∅ := by
      intro a b hf S hS
      exact (ht.not_ge ((hf S hS).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun e _ _ => hw e)))).elim
    exact (hmin ∅ hz).trans (by rw [sum_empty]; positivity)

theorem cut_flow (h9 : Nine (budget (order (Fintype.card V) k)) C) (hC : 1 ≤ C)
    (hk : 2 * Fintype.card V ≤ 2^k) (hc : ∀ e, 0 ≤ c e)
    (hr : 1 ≤ r) (hn : (order (Fintype.card V) k : K) ≤ r^3)
    (hs : 0 ≤ s) (hW : ∑ e, w e ≤ s^2)
    {f : ↥(rows g D) → K} (h : Optimal c w f) (hx : X ∈ winners (rows g D) c) :
    Hits (rows g D) X ∧ (∑ S, f S ≤ ∑ e ∈ X, c e) ∧
    (∑ e ∈ X, c e ≤ (∑ S, f S) * min (384*C*r) (192*C*s)) ∧
    (∑ e ∈ X, c e = 0 ↔ ∑ S, f S = 0) ∧
    (0 < ∑ S, f S → (∑ e ∈ X, c e) / (∑ S, f S) ≤ min (384*C*r) (192*C*s)) := by
  obtain ⟨Y,hy⟩ := solve_total g c w
  obtain ⟨hcut,hcost⟩ := edge_solver h9 hC hk hc h.2.1 hr hn hs hW hy
  have ht := hit_of_cut (covers_iff.mp h.2.2.1) hcut
  have hb := ((mem_winners.mp hx).2 Y ht).trans hcost
  rw [← h.2.2.2] at hb
  exact ⟨(mem_winners.mp hx).1,flow_le_cut h.1 (mem_winners.mp hx).1,hb,
    zero_integral hc h hx,fun hp => (div_le_iff₀ hp).mpr (hb.trans_eq (mul_comm _ _))⟩
end Directed.Edge
